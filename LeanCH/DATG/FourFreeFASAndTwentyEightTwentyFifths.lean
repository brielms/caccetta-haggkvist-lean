/-
  LeanCH/DATG/FourFreeFASAndTwentyEightTwentyFifths.lean
  Stage `§5.27` Modular Leaf Module #1 (Module 36) — Sharp `1 / 3` Feedback-Arc
  Ordering for ALL Finite `QFree(4)` Digraphs, Complement `W_B` Conservation &
  Support-`QFree(4)` Circulation Polytope Identities, Low-Rank Skew-Spectral Split,
  and Upgraded Unconditional Goal-15 World Records (`d < (9 + √3)/39 · n` and
  `4 wᵀ A w ≤ (2(3888 + √2864451)/9975)(1 - ‖w‖₂²) < (28/25)(1 - ‖w‖₂²)`):

  - **Part 1 — Sharp `1 / 3` Feedback-Arc Ordering Theorem for All `QFree(4)` Digraphs:**
    `qfree4CollisionU`, `qfree4CollisionW`, `inducedTwoPathCount`,
    `qfree4_twoLayer_threeCharge_collision_cancel`,
    `qfree4_exists_fas_le_third_gaps`,
    `qfree4_subset_exists_fas_le_third_gaps`.
  - **Part 2 — Complement `W_B` Conservation, `2 T_000`, Support-`QFree(4)` Polytope, & Low-Rank Split:**
    `dtmU00Count`, `dtmC000Count`, `dtmT000Count`, `tournamentScoreVar`,
    `eulerian_dtm_exact_complement_conservation`,
    `eulerian_dtm_unmarked_transitive_identity`,
    `support_qfree4_circulation_blowup_identity`,
    `low_rank_skew_spectral_trace_split`.
  - **Part 3 — Upgraded Unconditional Goal-15 World Records (Strictly Beating Module 33):**
    `eulerian_qfree4_orientation_selection_bounds_third`,
    `eulerian_qfree4_averaged_selection_bound_third`,
    `eulerianTwentyEightTwentyFifthsRho`,
    `doublyRegular_qfree4_lt_nine_add_sqrt3_div_39`,
    `unweighted_eulerian_qfree4_arcs_lt_rho_third`,
    `weightedEulerian_qfree4_quad_le_rho_third`,
    `weightedEulerian_qfree4_twentyEight_twentyFifths_bound`,
    `weightedEulerian_qfree4_twentyEight_twentyFifths_strict_and_diag`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.WeightedEulerianNineEighths

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.27A. Sharp `1 / 3` Feedback-Arc Ordering on `QFree(4)`, Complement `W_B`
            Conservation & Polytope Identities, Low-Rank Split, and Goal-15
            `< 28 / 25` & `< (9 + √3) / 39` Unconditional World Records
    ========================================================================== -/

/-! ### Part 1 — Sharp `1 / 3` Feedback-Arc Ordering for All `QFree(4)` Digraphs -/

private def cutBackCost36 {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) : ℕ :=
  ∑ u ∈ Lᶜ, ∑ v ∈ L, if D.adj u v = true then 1 else 0

private def cutCrossGaps36 {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) : ℕ :=
  ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0

/-- Open forward 2-ball `L_v^+ = D_1^+(v) ∪ D_2^+(v)`. -/
private def openTwoOutBall36 {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => D.cumBall 2 v x = true

/-- Open backward 2-ball `L_v^- = D_1^-(v) ∪ D_2^-(v)`. -/
private def openTwoInBall36 {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => D.cumBall 2 x v = true

private lemma mem_openTwoOutBall36 {n : ℕ} {D : OrientedDigraph n} {v x : Fin n} :
    x ∈ openTwoOutBall36 D v ↔ D.adj v x = true ∨ ∃ w, D.adj v w = true ∧ D.adj w x = true := by
  simp only [openTwoOutBall36, Finset.mem_filter, Finset.mem_univ, true_and,
    D.cumBall_two_eq_true_iff]
  constructor
  · rintro (h | ⟨w, hvw, z, hwz, hzx⟩)
    · exact Or.inl h
    · change z = x at hzx; subst hzx; exact Or.inr ⟨w, hvw, hwz⟩
  · rintro (h | ⟨w, hvw, hwx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hvw, x, hwx, rfl⟩

private lemma mem_openTwoInBall36 {n : ℕ} {D : OrientedDigraph n} {v x : Fin n} :
    x ∈ openTwoInBall36 D v ↔ D.adj x v = true ∨ ∃ w, D.adj x w = true ∧ D.adj w v = true := by
  simp only [openTwoInBall36, Finset.mem_filter, Finset.mem_univ, true_and,
    D.cumBall_two_eq_true_iff]
  constructor
  · rintro (h | ⟨w, hxw, z, hwz, hzv⟩)
    · exact Or.inl h
    · change z = v at hzv; subst hzv; exact Or.inr ⟨w, hxw, hwz⟩
  · rintro (h | ⟨w, hxw, hwv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hxw, v, hwv, rfl⟩

private lemma mem_openTwoInBall36_iff_out {n : ℕ} {D : OrientedDigraph n} {v x : Fin n} :
    x ∈ openTwoInBall36 D v ↔ v ∈ openTwoOutBall36 D x := by
  rw [mem_openTwoInBall36, mem_openTwoOutBall36]

private lemma self_notMem_openTwoOutBall36 {n : ℕ} {D : OrientedDigraph n} (v : Fin n) :
    v ∉ openTwoOutBall36 D v := by
  rw [mem_openTwoOutBall36]; rintro (h | ⟨w, hvw, hwv⟩)
  · rw [D.irrefl] at h; cases h
  · rw [D.antisymm v w hvw] at hwv; cases hwv

private lemma self_notMem_openTwoInBall36 {n : ℕ} {D : OrientedDigraph n} (v : Fin n) :
    v ∉ openTwoInBall36 D v := by
  rw [mem_openTwoInBall36_iff_out]; exact self_notMem_openTwoOutBall36 v

private lemma qfree4_not_both_twoOutBall {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe 4) {u v : Fin n}
    (h1 : v ∈ openTwoOutBall36 D u) (h2 : u ∈ openTwoOutBall36 D v) : False := by
  rcases mem_openTwoOutBall36.mp h1 with huv | ⟨w1, huw1, hw1v⟩ <;>
  rcases mem_openTwoOutBall36.mp h2 with hvu | ⟨w2, hvw2, hw2u⟩
  · rw [D.antisymm u v huv] at hvu; cases hvu
  · exact hfree ⟨3, by omega, by omega, u, v, huv, w2, hvw2, u, hw2u, rfl⟩
  · exact hfree ⟨3, by omega, by omega, u, w1, huw1, v, hw1v, u, hvu, rfl⟩
  · exact hfree ⟨4, by omega, by omega, u, w1, huw1, v, hw1v, w2, hvw2, u, hw2u, rfl⟩

/-- Collision set `U_b = D_2^+(b) ∩ D_3^-(b)`. -/
def qfree4CollisionU {n : ℕ} (D : OrientedDigraph n) (b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u =>
    D.adj b u = false ∧ u ∈ openTwoOutBall36 D b ∧
    b ∉ openTwoOutBall36 D u ∧ ∃ x, x ∈ openTwoOutBall36 D u ∧ D.adj x b = true

/-- Dual collision set `W_b = D_3^+(b) ∩ D_2^-(b)`. -/
def qfree4CollisionW {n : ℕ} (D : OrientedDigraph n) (b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w =>
    D.adj w b = false ∧ b ∈ openTwoOutBall36 D w ∧
    w ∉ openTwoOutBall36 D b ∧ ∃ x, x ∈ openTwoOutBall36 D b ∧ D.adj x w = true

/-- Number of induced 2-paths `{(q, u, p) : q → u → p ∧ {p, q} nonadjacent}` in `D`. -/
def inducedTwoPathCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    D.adj t.1 t.2.1 = true ∧ D.adj t.2.1 t.2.2 = true ∧
    D.adj t.1 t.2.2 = false ∧ D.adj t.2.2 t.1 = false).card

private lemma qfree4_dist2_nonadj {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe 4) {u v : Fin n}
    (h : D.adj u v = false ∧ v ∈ openTwoOutBall36 D u) :
    D.adj u v = false ∧ D.adj v u = false := by
  refine ⟨h.1, Bool.eq_false_iff.mpr fun hvu => ?_⟩
  exact qfree4_not_both_twoOutBall hfree h.2 (mem_openTwoOutBall36.mpr (Or.inl hvu))

private lemma qfree4_dist3_nonadj {n : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe 4) {u v : Fin n}
    (h1 : v ∉ openTwoOutBall36 D u) (h2 : ∃ x, x ∈ openTwoOutBall36 D u ∧ D.adj x v = true) :
    D.adj u v = false ∧ D.adj v u = false := by
  have huv : D.adj u v = false := Bool.eq_false_iff.mpr fun h =>
    h1 (mem_openTwoOutBall36.mpr (Or.inl h))
  refine ⟨huv, Bool.eq_false_iff.mpr fun hvu => ?_⟩
  obtain ⟨x, hx, hxv⟩ := h2
  rcases mem_openTwoOutBall36.mp hx with hux | ⟨w, huw, hwx⟩
  · exact hfree ⟨3, by omega, by omega, u, x, hux, v, hxv, u, hvu, rfl⟩
  · exact hfree ⟨4, by omega, by omega, u, w, huw, x, hwx, v, hxv, u, hvu, rfl⟩

private lemma mem_qfree4CollisionU_iff {n : ℕ} {D : OrientedDigraph n} {b u : Fin n} :
    u ∈ qfree4CollisionU D b ↔
      D.adj b u = false ∧ u ∈ openTwoOutBall36 D b ∧
      b ∉ openTwoOutBall36 D u ∧ ∃ x, x ∈ openTwoOutBall36 D u ∧ D.adj x b = true := by
  simp [qfree4CollisionU]

private lemma mem_qfree4CollisionW_iff {n : ℕ} {D : OrientedDigraph n} {b w : Fin n} :
    w ∈ qfree4CollisionW D b ↔
      D.adj w b = false ∧ b ∈ openTwoOutBall36 D w ∧
      w ∉ openTwoOutBall36 D b ∧ ∃ x, x ∈ openTwoOutBall36 D b ∧ D.adj x w = true := by
  simp [qfree4CollisionW]

private lemma mem_qfree4CollisionU_swap {n : ℕ} {D : OrientedDigraph n} {u v : Fin n} :
    u ∈ qfree4CollisionU D v ↔ v ∈ qfree4CollisionW D u := by
  rw [mem_qfree4CollisionU_iff, mem_qfree4CollisionW_iff]

/-- **Sharp Two-Layer 3-Charge + Sum-of-Squares Collision-Cancellation Inequality (`V54` Thm 3.1):**
    For EVERY finite `QFree(4)` oriented digraph `D` on `n` vertices, the `2n` two-layer cuts
    `F_v = (V \ L_v^+, L_v^+)` and `B_v = (L_v^-, V \ L_v^-)` obey the exact integer charging law:
    `∑_v (nonadj(F_v) + nonadj(B_v)) ≥ 3 ∑_v (back(F_v) + back(B_v)) + ∑_b (u_b - w_b)² + 2 |P_2^{ind}(D)|`. -/
theorem qfree4_twoLayer_threeCharge_collision_cancel {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    (3 * ((∑ v : Fin n, cutBackCost36 D (openTwoOutBall36 D v)ᶜ) +
          (∑ v : Fin n, cutBackCost36 D (openTwoInBall36 D v))) : ℤ) +
      (∑ b : Fin n, ((qfree4CollisionU D b).card - (qfree4CollisionW D b).card : ℤ) ^ 2) +
      2 * (inducedTwoPathCount D : ℤ) ≤
    ((∑ v : Fin n, cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ) +
     (∑ v : Fin n, cutCrossGaps36 D (openTwoInBall36 D v)) : ℤ) := by
  classical
  let NonAdjF : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.2.1 ∈ openTwoOutBall36 D t.1 ∧ t.2.2 ∉ openTwoOutBall36 D t.1 ∧
      D.adj t.2.1 t.2.2 = false ∧ D.adj t.2.2 t.2.1 = false
  let NonAdjB : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.2.1 ∈ openTwoInBall36 D t.1 ∧ t.2.2 ∉ openTwoInBall36 D t.1 ∧
      D.adj t.2.1 t.2.2 = false ∧ D.adj t.2.2 t.2.1 = false
  let EF : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.2.1 ∈ openTwoOutBall36 D t.1 ∧ t.2.2 ∉ openTwoOutBall36 D t.1 ∧
      D.adj t.2.1 t.2.2 = true
  let EB : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.2.1 ∉ openTwoInBall36 D t.1 ∧ t.2.2 ∈ openTwoInBall36 D t.1 ∧
      D.adj t.2.1 t.2.2 = true
  let Eboth : Finset (Fin n × Fin n × Fin n) := EF ∩ EB
  have hNonAdjF_card : NonAdjF.card = ∑ v : Fin n, cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    unfold cutCrossGaps36
    rw [compl_compl]
    conv_rhs => rw [Finset.sum_comm]
    calc ∑ p : Fin n, ∑ q : Fin n,
            (if p ∈ openTwoOutBall36 D v ∧ q ∉ openTwoOutBall36 D v ∧
                D.adj p q = false ∧ D.adj q p = false then 1 else 0)
        = ∑ p : Fin n, if p ∈ openTwoOutBall36 D v then
            ∑ q : Fin n, if q ∈ (openTwoOutBall36 D v)ᶜ then
              if D.adj q p = false ∧ D.adj p q = false then 1 else 0 else 0 else 0 :=
            Finset.sum_congr rfl fun p _ => by
              by_cases hp : p ∈ openTwoOutBall36 D v
              · simp only [hp, true_and, ↓reduceIte]
                refine Finset.sum_congr rfl fun q _ => by
                  by_cases hq : q ∈ openTwoOutBall36 D v <;> simp [hq, and_comm]
              · simp [hp]
      _ = ∑ p ∈ openTwoOutBall36 D v, ∑ q ∈ (openTwoOutBall36 D v)ᶜ,
            if D.adj q p = false ∧ D.adj p q = false then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hNonAdjB_card : NonAdjB.card = ∑ v : Fin n, cutCrossGaps36 D (openTwoInBall36 D v) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    unfold cutCrossGaps36
    calc ∑ p : Fin n, ∑ q : Fin n,
            (if p ∈ openTwoInBall36 D v ∧ q ∉ openTwoInBall36 D v ∧
                D.adj p q = false ∧ D.adj q p = false then 1 else 0)
        = ∑ p : Fin n, if p ∈ openTwoInBall36 D v then
            ∑ q : Fin n, if q ∈ (openTwoInBall36 D v)ᶜ then
              if D.adj p q = false ∧ D.adj q p = false then 1 else 0 else 0 else 0 :=
            Finset.sum_congr rfl fun p _ => by
              by_cases hp : p ∈ openTwoInBall36 D v
              · simp only [hp, true_and, ↓reduceIte]
                refine Finset.sum_congr rfl fun q _ => by
                  by_cases hq : q ∈ openTwoInBall36 D v <;> simp [hq]
              · simp [hp]
      _ = ∑ p ∈ openTwoInBall36 D v, ∑ q ∈ (openTwoInBall36 D v)ᶜ,
            if D.adj p q = false ∧ D.adj q p = false then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hEF_card : EF.card = ∑ v : Fin n, cutBackCost36 D (openTwoOutBall36 D v)ᶜ := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    unfold cutBackCost36
    rw [compl_compl]
    calc ∑ y : Fin n, ∑ z : Fin n,
            (if y ∈ openTwoOutBall36 D v ∧ z ∉ openTwoOutBall36 D v ∧ D.adj y z = true then 1 else 0)
        = ∑ y : Fin n, if y ∈ openTwoOutBall36 D v then
            ∑ z : Fin n, if z ∈ (openTwoOutBall36 D v)ᶜ then
              if D.adj y z = true then 1 else 0 else 0 else 0 :=
            Finset.sum_congr rfl fun y _ => by
              by_cases hy : y ∈ openTwoOutBall36 D v
              · simp only [hy, true_and, ↓reduceIte]
                refine Finset.sum_congr rfl fun z _ => by
                  by_cases hz : z ∈ openTwoOutBall36 D v <;> simp [hz]
              · simp [hy]
      _ = ∑ y ∈ openTwoOutBall36 D v, ∑ z ∈ (openTwoOutBall36 D v)ᶜ, if D.adj y z = true then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hEB_card : EB.card = ∑ v : Fin n, cutBackCost36 D (openTwoInBall36 D v) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    unfold cutBackCost36
    calc ∑ z : Fin n, ∑ y : Fin n,
            (if z ∉ openTwoInBall36 D v ∧ y ∈ openTwoInBall36 D v ∧ D.adj z y = true then 1 else 0)
        = ∑ z : Fin n, if z ∈ (openTwoInBall36 D v)ᶜ then
            ∑ y : Fin n, if y ∈ openTwoInBall36 D v then
              if D.adj z y = true then 1 else 0 else 0 else 0 :=
            Finset.sum_congr rfl fun z _ => by
              by_cases hz : z ∈ openTwoInBall36 D v
              · simp [hz]
              · simp only [hz, not_false_eq_true, true_and, Finset.mem_compl, ↓reduceIte]
                refine Finset.sum_congr rfl fun y _ => by
                  by_cases hy : y ∈ openTwoInBall36 D v <;> simp [hy]
      _ = ∑ z ∈ (openTwoInBall36 D v)ᶜ, ∑ y ∈ openTwoInBall36 D v, if D.adj z y = true then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hEF_props : ∀ t ∈ EF,
      D.adj t.1 t.2.1 = false ∧ t.2.1 ∈ openTwoOutBall36 D t.1 ∧
      t.2.2 ∉ openTwoOutBall36 D t.1 ∧ D.adj t.2.1 t.2.2 = true ∧
      D.adj t.1 t.2.2 = false ∧ D.adj t.2.2 t.1 = false ∧
      t.1 ∉ openTwoOutBall36 D t.2.1 := by
    rintro ⟨v, y, z⟩ ht
    simp only [EF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hy, hz, hyz⟩
    have hvy : D.adj v y = false := Bool.eq_false_iff.mpr fun h =>
      hz (mem_openTwoOutBall36.mpr (Or.inr ⟨y, h, hyz⟩))
    have hvz_na := qfree4_dist3_nonadj hfree hz ⟨y, hy, hyz⟩
    have hv_not : v ∉ openTwoOutBall36 D y := fun hv => qfree4_not_both_twoOutBall hfree hy hv
    exact ⟨hvy, hy, hz, hyz, hvz_na.1, hvz_na.2, hv_not⟩
  have hEB_props : ∀ t ∈ EB,
      D.adj t.2.2 t.1 = false ∧ t.1 ∈ openTwoOutBall36 D t.2.2 ∧
      t.1 ∉ openTwoOutBall36 D t.2.1 ∧ D.adj t.2.1 t.2.2 = true ∧
      D.adj t.2.1 t.1 = false ∧ D.adj t.1 t.2.1 = false ∧
      t.2.1 ∉ openTwoOutBall36 D t.2.2 := by
    rintro ⟨v, z, y⟩ ht
    simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hz, hy, hzy⟩
    rw [mem_openTwoInBall36_iff_out] at hz hy
    have hyv : D.adj y v = false := Bool.eq_false_iff.mpr fun h =>
      hz (mem_openTwoOutBall36.mpr (Or.inr ⟨y, hzy, h⟩))
    have hzv_na : D.adj z v = false ∧ D.adj v z = false := by
      refine ⟨Bool.eq_false_iff.mpr fun h => hz (mem_openTwoOutBall36.mpr (Or.inl h)),
        Bool.eq_false_iff.mpr fun hvz => ?_⟩
      rcases mem_openTwoOutBall36.mp hy with h1 | ⟨w, hyw, hwv⟩
      · rw [hyv] at h1; cases h1
      · exact hfree ⟨4, by omega, by omega, v, z, hvz, y, hzy, w, hyw, v, hwv, rfl⟩
    have hz_not : z ∉ openTwoOutBall36 D y := fun hz' =>
      qfree4_not_both_twoOutBall hfree (mem_openTwoOutBall36.mpr (Or.inl hzy)) hz'
    exact ⟨hyv, hy, hz, hzy, hzv_na.1, hzv_na.2, hz_not⟩
  -- Step 1: Primary 3-charge sets in `NonAdjF` and `NonAdjB`.
  let fC1' : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.2, t.1, t.2.1)
  let fC2' : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.1, t.2.2, t.1)
  let fC3  : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.1, t.2.2, t.1)
  let C1' := EB.image fC1'
  let C2' := EB.image fC2'
  let C3  := EF.image fC3
  let fC1  : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.1, t.1, t.2.2)
  let fC2  : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.2, t.2.1, t.1)
  let fC3' : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.2, t.2.1, t.1)
  let C1  := EF.image fC1
  let C2  := EF.image fC2
  let C3' := EB.image fC3'
  have hinj_C1' : Function.Injective fC1' := fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by
    simp only [fC1', Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hinj_C2' : Function.Injective fC2' := fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by
    simp only [fC2', Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hinj_C3 : Function.Injective fC3 := fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by
    simp only [fC3, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hinj_C1 : Function.Injective fC1 := fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by
    simp only [fC1, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hinj_C2 : Function.Injective fC2 := fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by
    simp only [fC2, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hinj_C3' : Function.Injective fC3' := fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by
    simp only [fC3', Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hC1'_sub : C1' ⊆ NonAdjF := Finset.image_subset_iff.mpr fun t ht => by
    obtain ⟨_, hy, _, _, hzv, hvz, hz_not⟩ := hEB_props t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hz_not, hvz, hzv⟩
  have hC2'_sub : C2' ⊆ NonAdjF := Finset.image_subset_iff.mpr fun t ht => by
    obtain ⟨hyv, hy, hz, hzy, _, _, _⟩ := hEB_props t ht
    have hvy := (qfree4_dist2_nonadj hfree ⟨hyv, hy⟩).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_openTwoOutBall36.mpr (Or.inl hzy), hz, hyv, hvy⟩
  have hC3_sub : C3 ⊆ NonAdjF := Finset.image_subset_iff.mpr fun t ht => by
    obtain ⟨_, _, _, hyz, hvz, hzv, hv_not⟩ := hEF_props t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_openTwoOutBall36.mpr (Or.inl hyz), hv_not, hzv, hvz⟩
  have hC1_sub : C1 ⊆ NonAdjB := Finset.image_subset_iff.mpr fun t ht => by
    obtain ⟨_, hy, _, hyz, hvz, hzv, _⟩ := hEF_props t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_openTwoInBall36_iff_out.mpr hy, ?_, hvz, hzv⟩
    rw [mem_openTwoInBall36_iff_out]
    exact fun hzy => qfree4_not_both_twoOutBall hfree (mem_openTwoOutBall36.mpr (Or.inl hyz)) hzy
  have hC2_sub : C2 ⊆ NonAdjB := Finset.image_subset_iff.mpr fun t ht => by
    obtain ⟨hvy, hy, hz, hyz, _, _, _⟩ := hEF_props t ht
    have hyv := (qfree4_dist2_nonadj hfree ⟨hvy, hy⟩).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_openTwoInBall36_iff_out.mpr (mem_openTwoOutBall36.mpr (Or.inl hyz)),
      by rwa [mem_openTwoInBall36_iff_out], hyv, hvy⟩
  have hC3'_sub : C3' ⊆ NonAdjB := Finset.image_subset_iff.mpr fun t ht => by
    obtain ⟨_, hy, _, hzy, hzv, hvz, _⟩ := hEB_props t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_openTwoInBall36_iff_out.mpr (mem_openTwoOutBall36.mpr (Or.inl hzy)),
      ?_, hzv, hvz⟩
    rw [mem_openTwoInBall36_iff_out]
    exact fun hvy => qfree4_not_both_twoOutBall hfree hy hvy
  have hC1'_disj : Disjoint C1' (C2' ∪ C3) := Finset.disjoint_left.mpr fun x hx1 hx23 => by
    obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hx1
    have hfalse : D.adj t1.2.2 t1.1 = false := (hEB_props t1 ht1).1
    rcases Finset.mem_union.mp hx23 with hx2 | hx3
    · obtain ⟨t2, ht2, heq⟩ := Finset.mem_image.mp hx2
      have htrue : D.adj t2.2.1 t2.2.2 = true := (hEB_props t2 ht2).2.2.2.1
      have h1 : t2.2.1 = t1.2.2 := congrArg Prod.fst heq
      have h2 : t2.2.2 = t1.1 := congrArg (fun p => p.2.1) heq
      rw [h1, h2, hfalse] at htrue; cases htrue
    · obtain ⟨t3, ht3, heq⟩ := Finset.mem_image.mp hx3
      have htrue : D.adj t3.2.1 t3.2.2 = true := (hEF_props t3 ht3).2.2.2.1
      have h1 : t3.2.1 = t1.2.2 := congrArg Prod.fst heq
      have h2 : t3.2.2 = t1.1 := congrArg (fun p => p.2.1) heq
      rw [h1, h2, hfalse] at htrue; cases htrue
  have hC2'_inter_C3 : C2' ∩ C3 = Eboth.image fC2' := by
    ext x; simp only [C2', C3, Eboth, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨t1, ht1, rfl⟩, ⟨t2, ht2, heq⟩⟩
      have hEq : t2 = t1 := hinj_C2' heq
      subst hEq; exact ⟨t2, ⟨ht2, ht1⟩, rfl⟩
    · rintro ⟨t, ⟨htF, htB⟩, rfl⟩
      exact ⟨⟨t, htB, rfl⟩, ⟨t, htF, rfl⟩⟩
  have hC1_disj : Disjoint C1 (C2 ∪ C3') := Finset.disjoint_left.mpr fun x hx1 hx23 => by
    obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hx1
    have hfalse : D.adj t1.1 t1.2.1 = false := (hEF_props t1 ht1).1
    rcases Finset.mem_union.mp hx23 with hx2 | hx3
    · obtain ⟨t2, ht2, heq⟩ := Finset.mem_image.mp hx2
      have htrue : D.adj t2.2.1 t2.2.2 = true := (hEF_props t2 ht2).2.2.2.1
      have h1 : t2.2.2 = t1.2.1 := congrArg Prod.fst heq
      have h2 : t2.2.1 = t1.1 := congrArg (fun p => p.2.1) heq
      rw [h1, h2, hfalse] at htrue; cases htrue
    · obtain ⟨t3, ht3, heq⟩ := Finset.mem_image.mp hx3
      have htrue : D.adj t3.2.1 t3.2.2 = true := (hEB_props t3 ht3).2.2.2.1
      have h1 : t3.2.2 = t1.2.1 := congrArg Prod.fst heq
      have h2 : t3.2.1 = t1.1 := congrArg (fun p => p.2.1) heq
      rw [h1, h2, hfalse] at htrue; cases htrue
  have hC2_inter_C3' : C2 ∩ C3' = Eboth.image fC2 := by
    ext x; simp only [C2, C3', Eboth, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨t1, ht1, rfl⟩, ⟨t2, ht2, heq⟩⟩
      have hEq : t2 = t1 := hinj_C2 heq
      subst hEq; exact ⟨t2, ⟨ht1, ht2⟩, rfl⟩
    · rintro ⟨t, ⟨htF, htB⟩, rfl⟩
      exact ⟨⟨t, htF, rfl⟩, ⟨t, htB, rfl⟩⟩
  have hPrimF_card : (C1' ∪ (C2' ∪ C3)).card + Eboth.card = 2 * EB.card + EF.card := by
    rw [Finset.card_union_of_disjoint hC1'_disj]
    have h23 := Finset.card_union_add_card_inter C2' C3
    rw [hC2'_inter_C3, Finset.card_image_of_injective _ hinj_C2',
      Finset.card_image_of_injective _ hinj_C2',
      Finset.card_image_of_injective _ hinj_C3] at h23
    rw [Finset.card_image_of_injective _ hinj_C1']
    omega
  have hPrimB_card : (C1 ∪ (C2 ∪ C3')).card + Eboth.card = 2 * EF.card + EB.card := by
    rw [Finset.card_union_of_disjoint hC1_disj]
    have h23 := Finset.card_union_add_card_inter C2 C3'
    rw [hC2_inter_C3', Finset.card_image_of_injective _ hinj_C2,
      Finset.card_image_of_injective _ hinj_C2,
      Finset.card_image_of_injective _ hinj_C3'] at h23
    rw [Finset.card_image_of_injective _ hinj_C1]
    omega
  -- Step 2: Secondary `(U_b, W_b)` collision-cancellation sets `UF, UB, WF, WB`.
  let UB : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.1 ∈ qfree4CollisionU D t.2.1 ∧ t.2.2 ∈ qfree4CollisionU D t.2.1 ∧
      t.2.2 ∉ openTwoInBall36 D t.1
  let UF : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.1 ∈ qfree4CollisionU D t.2.2 ∧ t.2.1 ∈ qfree4CollisionU D t.2.2 ∧
      t.2.1 ∈ openTwoOutBall36 D t.1
  let WF : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.1 ∈ qfree4CollisionW D t.2.1 ∧ t.2.2 ∈ qfree4CollisionW D t.2.1 ∧
      t.2.2 ∉ openTwoOutBall36 D t.1
  let WB : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.1 ∈ qfree4CollisionW D t.2.2 ∧ t.2.1 ∈ qfree4CollisionW D t.2.2 ∧
      t.2.1 ∈ openTwoInBall36 D t.1
  have hUB_sub : UB ⊆ NonAdjB := fun ⟨u1, b, u2⟩ ht => by
    simp only [UB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hu1, hu2, hnot⟩ := ht
    have hb_in : b ∈ openTwoInBall36 D u1 :=
      mem_openTwoInBall36_iff_out.mpr (mem_qfree4CollisionU_iff.mp hu1).2.1
    have hna := qfree4_dist2_nonadj hfree
      ⟨(mem_qfree4CollisionU_iff.mp hu2).1, (mem_qfree4CollisionU_iff.mp hu2).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_in, hnot, hna.1, hna.2⟩
  have hUF_sub : UF ⊆ NonAdjF := fun ⟨u1, u2, b⟩ ht => by
    simp only [UF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hu1, hu2, hin⟩ := ht
    have hb_not : b ∉ openTwoOutBall36 D u1 := (mem_qfree4CollisionU_iff.mp hu1).2.2.1
    have hna := qfree4_dist2_nonadj hfree
      ⟨(mem_qfree4CollisionU_iff.mp hu2).1, (mem_qfree4CollisionU_iff.mp hu2).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hb_not, hna.2, hna.1⟩
  have hWF_sub : WF ⊆ NonAdjF := fun ⟨w1, b, w2⟩ ht => by
    simp only [WF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hw1, hw2, hnot⟩ := ht
    have hb_in : b ∈ openTwoOutBall36 D w1 := (mem_qfree4CollisionW_iff.mp hw1).2.1
    have hna := qfree4_dist2_nonadj hfree
      ⟨(mem_qfree4CollisionW_iff.mp hw2).1, (mem_qfree4CollisionW_iff.mp hw2).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_in, hnot, hna.2, hna.1⟩
  have hWB_sub : WB ⊆ NonAdjB := fun ⟨w1, w2, b⟩ ht => by
    simp only [WB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hw1, hw2, hin⟩ := ht
    have hb_not : b ∉ openTwoInBall36 D w1 := by
      rw [mem_openTwoInBall36_iff_out]; exact (mem_qfree4CollisionW_iff.mp hw1).2.2.1
    have hna := qfree4_dist2_nonadj hfree
      ⟨(mem_qfree4CollisionW_iff.mp hw2).1, (mem_qfree4CollisionW_iff.mp hw2).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hb_not, hna.1, hna.2⟩
  have hU_card : UB.card + UF.card = ∑ b : Fin n, (qfree4CollisionU D b).card ^ 2 := by
    let P := Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
      t.2.1 ∈ qfree4CollisionU D t.1 ∧ t.2.2 ∈ qfree4CollisionU D t.1
    let P1 := P.filter fun t => t.2.2 ∉ openTwoInBall36 D t.2.1
    let P2 := P.filter fun t => t.2.2 ∈ openTwoInBall36 D t.2.1
    have hP_card : P.card = ∑ b : Fin n, (qfree4CollisionU D b).card ^ 2 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type, sq]
      calc ∑ x : Fin n, ∑ y : Fin n,
              (if x ∈ qfree4CollisionU D b ∧ y ∈ qfree4CollisionU D b then 1 else 0)
          = ∑ x : Fin n, if x ∈ qfree4CollisionU D b then
              ∑ y : Fin n, (if y ∈ qfree4CollisionU D b then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ qfree4CollisionU D b <;> simp [hx]
        _ = (qfree4CollisionU D b).card * (qfree4CollisionU D b).card := by
              simp_rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul]
    have hsplit : P1.card + P2.card = P.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hP1 : UB.card = P1.card := Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2))
      (fun t ht => by
        simp only [UB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
      (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun t ht => by
        simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(t.2.1, t.1, t.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1.1, ht.1.2, ht.2⟩, rfl⟩)
    have hP2 : UF.card = P2.card := Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1))
      (fun t ht => by
        simp only [UF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [P2, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨ht.2.1, ht.1⟩, mem_openTwoInBall36_iff_out.mpr ht.2.2⟩)
      (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun t ht => by
        simp only [P2, P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(t.2.2, t.2.1, t.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1.2, ht.1.1, mem_openTwoInBall36_iff_out.mp ht.2⟩, rfl⟩)
    omega
  have hW_card : WF.card + WB.card = ∑ b : Fin n, (qfree4CollisionW D b).card ^ 2 := by
    let P := Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
      t.2.1 ∈ qfree4CollisionW D t.1 ∧ t.2.2 ∈ qfree4CollisionW D t.1
    let P1 := P.filter fun t => t.2.2 ∉ openTwoOutBall36 D t.2.1
    let P2 := P.filter fun t => t.2.2 ∈ openTwoOutBall36 D t.2.1
    have hP_card : P.card = ∑ b : Fin n, (qfree4CollisionW D b).card ^ 2 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type, sq]
      calc ∑ x : Fin n, ∑ y : Fin n,
              (if x ∈ qfree4CollisionW D b ∧ y ∈ qfree4CollisionW D b then 1 else 0)
          = ∑ x : Fin n, if x ∈ qfree4CollisionW D b then
              ∑ y : Fin n, (if y ∈ qfree4CollisionW D b then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ qfree4CollisionW D b <;> simp [hx]
        _ = (qfree4CollisionW D b).card * (qfree4CollisionW D b).card := by
              simp_rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul]
    have hsplit : P1.card + P2.card = P.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hP1 : WF.card = P1.card := Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2))
      (fun t ht => by
        simp only [WF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
      (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun t ht => by
        simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(t.2.1, t.1, t.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1.1, ht.1.2, ht.2⟩, rfl⟩)
    have hP2 : WB.card = P2.card := Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1))
      (fun t ht => by
        simp only [WB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [P2, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨ht.2.1, ht.1⟩, mem_openTwoInBall36_iff_out.mp ht.2.2⟩)
      (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun t ht => by
        simp only [P2, P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(t.2.2, t.2.1, t.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1.2, ht.1.1, mem_openTwoInBall36_iff_out.mpr ht.2⟩, rfl⟩)
    omega
  have hUF_disj_prim : Disjoint UF (C1' ∪ (C2' ∪ C3)) := Finset.disjoint_left.mpr fun ⟨u, p, q⟩ hUF hP => by
    simp only [UF, Finset.mem_filter, Finset.mem_univ, true_and] at hUF
    rcases Finset.mem_union.mp hP with h1 | h23
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1
      have hqu_true : D.adj q u = true := by
        have := (hEB_props t ht).2.2.2.1
        have h1' : t.2.1 = q := congrArg (fun x => x.2.2) heq
        have h2' : t.2.2 = u := congrArg Prod.fst heq
        rwa [h1', h2'] at this
      have hqu_false : D.adj q u = false := (mem_qfree4CollisionU_iff.mp hUF.1).1
      rw [hqu_false] at hqu_true; cases hqu_true
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h2
        have hpq_in : q ∈ openTwoOutBall36 D p := by
          have := (hEB_props t ht).2.1
          have h1' : t.2.2 = p := congrArg (fun x => x.2.1) heq
          have h2' : t.1 = q := congrArg (fun x => x.2.2) heq
          rwa [h1', h2'] at this
        exact (mem_qfree4CollisionU_iff.mp hUF.2.1).2.2.1 hpq_in
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h3
        have hqp_not : p ∉ openTwoOutBall36 D q := by
          have := (hEF_props t ht).2.2.1
          have h1' : t.1 = q := congrArg (fun x => x.2.2) heq
          have h2' : t.2.2 = p := congrArg (fun x => x.2.1) heq
          rwa [h1', h2'] at this
        exact hqp_not (mem_qfree4CollisionU_iff.mp hUF.2.1).2.1
  have hWF_disj_prim : Disjoint WF (C1' ∪ (C2' ∪ C3)) := Finset.disjoint_left.mpr fun ⟨u, p, q⟩ hWF hP => by
    simp only [WF, Finset.mem_filter, Finset.mem_univ, true_and] at hWF
    rcases Finset.mem_union.mp hP with h1 | h23
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1
      have hqp_not : p ∉ openTwoOutBall36 D q := by
        have := (hEB_props t ht).2.2.1
        have h1' : t.2.1 = q := congrArg (fun x => x.2.2) heq
        have h2' : t.1 = p := congrArg (fun x => x.2.1) heq
        rwa [h1', h2'] at this
      exact hqp_not (mem_qfree4CollisionW_iff.mp hWF.2.1).2.1
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h2
        have hup_true : D.adj u p = true := by
          have := (hEB_props t ht).2.2.2.1
          have h1' : t.2.1 = u := congrArg Prod.fst heq
          have h2' : t.2.2 = p := congrArg (fun x => x.2.1) heq
          rwa [h1', h2'] at this
        have hup_false : D.adj u p = false := (mem_qfree4CollisionW_iff.mp hWF.1).1
        rw [hup_false] at hup_true; cases hup_true
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h3
        have hup_true : D.adj u p = true := by
          have := (hEF_props t ht).2.2.2.1
          have h1' : t.2.1 = u := congrArg Prod.fst heq
          have h2' : t.2.2 = p := congrArg (fun x => x.2.1) heq
          rwa [h1', h2'] at this
        have hup_false : D.adj u p = false := (mem_qfree4CollisionW_iff.mp hWF.1).1
        rw [hup_false] at hup_true; cases hup_true
  have hUB_disj_prim : Disjoint UB (C1 ∪ (C2 ∪ C3')) := Finset.disjoint_left.mpr fun ⟨u, p, q⟩ hUB hP => by
    simp only [UB, Finset.mem_filter, Finset.mem_univ, true_and] at hUB
    rcases Finset.mem_union.mp hP with h1 | h23
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1
      have hpq_not : q ∉ openTwoOutBall36 D p := by
        have := (hEF_props t ht).2.2.1
        have h1' : t.1 = p := congrArg (fun x => x.2.1) heq
        have h2' : t.2.2 = q := congrArg (fun x => x.2.2) heq
        rwa [h1', h2'] at this
      exact hpq_not (mem_qfree4CollisionU_iff.mp hUB.2.1).2.1
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h2
        have hpu_true : D.adj p u = true := by
          have := (hEF_props t ht).2.2.2.1
          have h1' : t.2.1 = p := congrArg (fun x => x.2.1) heq
          have h2' : t.2.2 = u := congrArg Prod.fst heq
          rwa [h1', h2'] at this
        have hpu_false : D.adj p u = false := (mem_qfree4CollisionU_iff.mp hUB.1).1
        rw [hpu_false] at hpu_true; cases hpu_true
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h3
        have hpu_true : D.adj p u = true := by
          have := (hEB_props t ht).2.2.2.1
          have h1' : t.2.1 = p := congrArg (fun x => x.2.1) heq
          have h2' : t.2.2 = u := congrArg Prod.fst heq
          rwa [h1', h2'] at this
        have hpu_false : D.adj p u = false := (mem_qfree4CollisionU_iff.mp hUB.1).1
        rw [hpu_false] at hpu_true; cases hpu_true
  have hWB_disj_prim : Disjoint WB (C1 ∪ (C2 ∪ C3')) := Finset.disjoint_left.mpr fun ⟨u, p, q⟩ hWB hP => by
    simp only [WB, Finset.mem_filter, Finset.mem_univ, true_and] at hWB
    rcases Finset.mem_union.mp hP with h1 | h23
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1
      have huq_true : D.adj u q = true := by
        have := (hEF_props t ht).2.2.2.1
        have h1' : t.2.1 = u := congrArg Prod.fst heq
        have h2' : t.2.2 = q := congrArg (fun x => x.2.2) heq
        rwa [h1', h2'] at this
      have huq_false : D.adj u q = false := (mem_qfree4CollisionW_iff.mp hWB.1).1
      rw [huq_false] at huq_true; cases huq_true
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h2
        have hqp_in : p ∈ openTwoOutBall36 D q := by
          have := (hEF_props t ht).2.1
          have h1' : t.1 = q := congrArg (fun x => x.2.2) heq
          have h2' : t.2.1 = p := congrArg (fun x => x.2.1) heq
          rwa [h1', h2'] at this
        exact (mem_qfree4CollisionW_iff.mp hWB.2.1).2.2.1 hqp_in
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h3
        have hpq_not : q ∉ openTwoOutBall36 D p := by
          have := (hEB_props t ht).2.2.1
          have h1' : t.2.1 = p := congrArg (fun x => x.2.1) heq
          have h2' : t.1 = q := congrArg (fun x => x.2.2) heq
          rwa [h1', h2'] at this
        exact hpq_not (mem_qfree4CollisionW_iff.mp hWB.2.1).2.1
  -- Step 3: Exact overlap bound `|UF ∩ WF|, |UB ∩ WB| ≤ MissingUW.card = ∑ u_b w_b - |Eboth|`.
  let MissingUW : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.2.1 ∈ qfree4CollisionU D t.1 ∧ t.2.2 ∈ qfree4CollisionW D t.1 ∧
      D.adj t.2.1 t.2.2 = false
  have hEboth_add_Missing : Eboth.card + MissingUW.card =
      ∑ b : Fin n, (qfree4CollisionU D b).card * (qfree4CollisionW D b).card := by
    let AllUW : Finset (Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun t => t.2.1 ∈ qfree4CollisionU D t.1 ∧ t.2.2 ∈ qfree4CollisionW D t.1
    have hEboth_eq : Eboth = AllUW.filter fun t => D.adj t.2.1 t.2.2 = true := by
      ext ⟨b, u, w⟩
      simp only [Eboth, EF, EB, AllUW, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hu_out, hw_not, huw⟩, ⟨hu_not, hw_in, _⟩⟩
        rw [mem_openTwoInBall36_iff_out] at hu_not hw_in
        have hbu : D.adj b u = false := Bool.eq_false_iff.mpr fun h =>
          hw_not (mem_openTwoOutBall36.mpr (Or.inr ⟨u, h, huw⟩))
        have hwb : D.adj w b = false := Bool.eq_false_iff.mpr fun h =>
          hu_not (mem_openTwoOutBall36.mpr (Or.inr ⟨w, huw, h⟩))
        have hex_u : ∃ x, x ∈ openTwoOutBall36 D u ∧ D.adj x b = true := by
          rcases mem_openTwoOutBall36.mp hw_in with h1 | ⟨z, hwz, hzb⟩
          · rw [hwb] at h1; cases h1
          · exact ⟨z, mem_openTwoOutBall36.mpr (Or.inr ⟨w, huw, hwz⟩), hzb⟩
        exact ⟨⟨mem_qfree4CollisionU_iff.mpr ⟨hbu, hu_out, hu_not, hex_u⟩,
          mem_qfree4CollisionW_iff.mpr ⟨hwb, hw_in, hw_not, u, hu_out, huw⟩⟩, huw⟩
      · rintro ⟨⟨hu, hw⟩, huw⟩
        have hu' := mem_qfree4CollisionU_iff.mp hu
        have hw' := mem_qfree4CollisionW_iff.mp hw
        exact ⟨⟨hu'.2.1, hw'.2.2.1, huw⟩,
          ⟨mt mem_openTwoInBall36_iff_out.mp hu'.2.2.1, mem_openTwoInBall36_iff_out.mpr hw'.2.1, huw⟩⟩
    have hMiss_eq : MissingUW = AllUW.filter fun t => ¬(D.adj t.2.1 t.2.2 = true) := by
      ext t; simp only [MissingUW, AllUW, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true]; tauto
    have hAll_card : AllUW.card = ∑ b : Fin n, (qfree4CollisionU D b).card * (qfree4CollisionW D b).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ u : Fin n, ∑ w : Fin n,
              (if u ∈ qfree4CollisionU D b ∧ w ∈ qfree4CollisionW D b then 1 else 0)
          = ∑ u : Fin n, if u ∈ qfree4CollisionU D b then
              ∑ w : Fin n, (if w ∈ qfree4CollisionW D b then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun u _ => by by_cases hu : u ∈ qfree4CollisionU D b <;> simp [hu]
        _ = (qfree4CollisionU D b).card * (qfree4CollisionW D b).card := by
              simp_rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul]
    rw [hEboth_eq, hMiss_eq, ← hAll_card,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hUFWF_le : (UF ∩ WF).card ≤ MissingUW.card := by
    refine Finset.card_le_card fun ⟨u, p, q⟩ h => ?_
    obtain ⟨hUF, hWF⟩ := Finset.mem_inter.mp h
    have hna : D.adj p q = false := (Finset.mem_filter.mp (hUF_sub hUF)).2.2.2.1
    simp only [UF, WF, Finset.mem_filter, Finset.mem_univ, true_and] at hUF hWF
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_qfree4CollisionU_swap.mpr hWF.1, mem_qfree4CollisionU_swap.mp hUF.1, hna⟩
  have hUBWB_le : (UB ∩ WB).card ≤ MissingUW.card := by
    have hinj : Function.Injective (fun t : Fin n × Fin n × Fin n => (t.1, t.2.2, t.2.1)) :=
      fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    rw [← Finset.card_image_of_injective (UB ∩ WB) hinj]
    refine Finset.card_le_card (Finset.image_subset_iff.mpr fun ⟨u, p, q⟩ h => ?_)
    obtain ⟨hUB, hWB⟩ := Finset.mem_inter.mp h
    have hna : D.adj q p = false := (Finset.mem_filter.mp (hUB_sub hUB)).2.2.2.2
    simp only [UB, WB, Finset.mem_filter, Finset.mem_univ, true_and] at hUB hWB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_qfree4CollisionU_swap.mpr hWB.1, mem_qfree4CollisionU_swap.mp hUB.1, hna⟩
  -- Step 4: Bonus disjoint induced 2-paths `P2F ⊆ NonAdjF` and `P2B ⊆ NonAdjB`.
  let P2F : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      D.adj t.2.2 t.1 = true ∧ D.adj t.1 t.2.1 = true ∧
      D.adj t.2.1 t.2.2 = false ∧ D.adj t.2.2 t.2.1 = false
  let P2B : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      D.adj t.2.1 t.1 = true ∧ D.adj t.1 t.2.2 = true ∧
      D.adj t.2.1 t.2.2 = false ∧ D.adj t.2.2 t.2.1 = false
  have hP2F_card : P2F.card = inducedTwoPathCount D :=
    Finset.card_bij (fun t _ => (t.2.2, t.1, t.2.1))
      (fun ⟨u, p, q⟩ ht => by
        simp only [P2F, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.1, ht.2.1, ht.2.2.2, ht.2.2.1⟩)
      (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun ⟨q, u, p⟩ ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(u, p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2.1, ht.2.2.2, ht.2.2.1⟩, rfl⟩)
  have hP2B_card : P2B.card = inducedTwoPathCount D :=
    Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2))
      (fun ⟨u, q, p⟩ ht => by
        simp only [P2B, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩)
      (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun ⟨q, u, p⟩ ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(u, q, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩, rfl⟩)
  have hP2F_sub : P2F ⊆ NonAdjF := fun ⟨u, p, q⟩ ht => by
    simp only [P2F, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_openTwoOutBall36.mpr (Or.inl ht.2.1), ?_,
      ht.2.2.1, ht.2.2.2⟩
    exact fun hq => qfree4_not_both_twoOutBall hfree hq (mem_openTwoOutBall36.mpr (Or.inl ht.1))
  have hP2B_sub : P2B ⊆ NonAdjB := fun ⟨u, q, p⟩ ht => by
    simp only [P2B, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_openTwoInBall36_iff_out.mpr (mem_openTwoOutBall36.mpr (Or.inl ht.1)), ?_,
      ht.2.2.1, ht.2.2.2⟩
    rw [mem_openTwoInBall36_iff_out]
    exact fun hp => qfree4_not_both_twoOutBall hfree (mem_openTwoOutBall36.mpr (Or.inl ht.2.1)) hp
  have hP2F_disj : Disjoint P2F ((C1' ∪ (C2' ∪ C3)) ∪ (UF ∪ WF)) :=
    Finset.disjoint_left.mpr fun ⟨u, p, q⟩ h2 hU => by
      simp only [P2F, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases Finset.mem_union.mp hU with hP | hSW
      · rcases Finset.mem_union.mp hP with h1 | h23
        · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1
          have hfalse : D.adj u p = false := by
            have := (hEB_props t ht).1
            have h1' : t.2.2 = u := congrArg Prod.fst heq
            have h2' : t.1 = p := congrArg (fun x => x.2.1) heq
            rwa [h1', h2'] at this
          rw [hfalse] at h2; cases h2.2.1
        · rcases Finset.mem_union.mp h23 with hC2' | hC3
          · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hC2'
            have hfalse : D.adj q u = false := by
              have := (hEB_props t ht).2.2.2.2.2.1
              have h1' : t.1 = q := congrArg (fun x => x.2.2) heq
              have h2' : t.2.1 = u := congrArg Prod.fst heq
              rwa [h1', h2'] at this
            rw [hfalse] at h2; cases h2.1
          · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hC3
            have hfalse : D.adj q u = false := by
              have := (hEF_props t ht).1
              have h1' : t.1 = q := congrArg (fun x => x.2.2) heq
              have h2' : t.2.1 = u := congrArg Prod.fst heq
              rwa [h1', h2'] at this
            rw [hfalse] at h2; cases h2.1
      · rcases Finset.mem_union.mp hSW with hUF | hWF
        · simp only [UF, Finset.mem_filter, Finset.mem_univ, true_and] at hUF
          have hfalse : D.adj q u = false := (mem_qfree4CollisionU_iff.mp hUF.1).1
          rw [hfalse] at h2; cases h2.1
        · simp only [WF, Finset.mem_filter, Finset.mem_univ, true_and] at hWF
          have hfalse : D.adj u p = false := (mem_qfree4CollisionW_iff.mp hWF.1).1
          rw [hfalse] at h2; cases h2.2.1
  have hP2B_disj : Disjoint P2B ((C1 ∪ (C2 ∪ C3')) ∪ (UB ∪ WB)) :=
    Finset.disjoint_left.mpr fun ⟨u, q, p⟩ h2 hU => by
      simp only [P2B, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases Finset.mem_union.mp hU with hP | hSW
      · rcases Finset.mem_union.mp hP with h1 | h23
        · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h1
          have hfalse : D.adj q u = false := by
            have := (hEF_props t ht).1
            have h1' : t.1 = q := congrArg (fun x => x.2.1) heq
            have h2' : t.2.1 = u := congrArg Prod.fst heq
            rwa [h1', h2'] at this
          rw [hfalse] at h2; cases h2.1
        · rcases Finset.mem_union.mp h23 with hC2 | hC3'
          · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hC2
            have hfalse : D.adj u p = false := by
              have := (hEF_props t ht).2.2.2.2.2.1
              have h1' : t.2.2 = u := congrArg Prod.fst heq
              have h2' : t.1 = p := congrArg (fun x => x.2.2) heq
              rwa [h1', h2'] at this
            rw [hfalse] at h2; cases h2.2.1
          · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hC3'
            have hfalse : D.adj u p = false := by
              have := (hEB_props t ht).1
              have h1' : t.2.2 = u := congrArg Prod.fst heq
              have h2' : t.1 = p := congrArg (fun x => x.2.2) heq
              rwa [h1', h2'] at this
            rw [hfalse] at h2; cases h2.2.1
      · rcases Finset.mem_union.mp hSW with hUB | hWB
        · simp only [UB, Finset.mem_filter, Finset.mem_univ, true_and] at hUB
          have hfalse : D.adj q u = false := (mem_qfree4CollisionU_iff.mp hUB.1).1
          rw [hfalse] at h2; cases h2.1
        · simp only [WB, Finset.mem_filter, Finset.mem_univ, true_and] at hWB
          have hfalse : D.adj u p = false := (mem_qfree4CollisionW_iff.mp hWB.1).1
          rw [hfalse] at h2; cases h2.2.1
  -- Assemble all four disjoint layers in `NonAdjF` and `NonAdjB`!
  have hF_total : (C1' ∪ (C2' ∪ C3)).card + (UF ∪ WF).card + P2F.card ≤ NonAdjF.card := by
    have hdisj1 : Disjoint (C1' ∪ (C2' ∪ C3)) (UF ∪ WF) :=
      Finset.disjoint_union_right.mpr ⟨hUF_disj_prim.symm, hWF_disj_prim.symm⟩
    have hsub : ((C1' ∪ (C2' ∪ C3)) ∪ (UF ∪ WF)) ∪ P2F ⊆ NonAdjF :=
      Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset hC1'_sub (Finset.union_subset hC2'_sub hC3_sub))
          (Finset.union_subset hUF_sub hWF_sub))
        hP2F_sub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hP2F_disj.symm,
      Finset.card_union_of_disjoint hdisj1] at hcard
    exact hcard
  have hB_total : (C1 ∪ (C2 ∪ C3')).card + (UB ∪ WB).card + P2B.card ≤ NonAdjB.card := by
    have hdisj1 : Disjoint (C1 ∪ (C2 ∪ C3')) (UB ∪ WB) :=
      Finset.disjoint_union_right.mpr ⟨hUB_disj_prim.symm, hWB_disj_prim.symm⟩
    have hsub : ((C1 ∪ (C2 ∪ C3')) ∪ (UB ∪ WB)) ∪ P2B ⊆ NonAdjB :=
      Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset hC1_sub (Finset.union_subset hC2_sub hC3'_sub))
          (Finset.union_subset hUB_sub hWB_sub))
        hP2B_sub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hP2B_disj.symm,
      Finset.card_union_of_disjoint hdisj1] at hcard
    exact hcard
  have hUFWF_union := Finset.card_union_add_card_inter UF WF
  have hUBWB_union := Finset.card_union_add_card_inter UB WB
  -- Cast to `ℤ` and cancel `MissingUW` identically into `∑_b (u_b - w_b)²`!
  have hsq : ∑ b : Fin n, ((qfree4CollisionU D b).card - (qfree4CollisionW D b).card : ℤ) ^ 2 =
      ((∑ b : Fin n, (qfree4CollisionU D b).card ^ 2 : ℕ) : ℤ) +
      ((∑ b : Fin n, (qfree4CollisionW D b).card ^ 2 : ℕ) : ℤ) -
      2 * ((∑ b : Fin n, (qfree4CollisionU D b).card * (qfree4CollisionW D b).card : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [← hNonAdjF_card, ← hNonAdjB_card, ← hEF_card, ← hEB_card, hsq]
  have hnat_ineq : 3 * (EF.card + EB.card) +
      (∑ b : Fin n, (qfree4CollisionU D b).card ^ 2) +
      (∑ b : Fin n, (qfree4CollisionW D b).card ^ 2) +
      2 * inducedTwoPathCount D ≤
      NonAdjF.card + NonAdjB.card +
      2 * (∑ b : Fin n, (qfree4CollisionU D b).card * (qfree4CollisionW D b).card) := by
    omega
  have hZ := (Nat.cast_le (α := ℤ)).mpr hnat_ineq
  push_cast at hZ ⊢
  linarith

/-- Helper: pasting linear orders across a bipartition `(L, Lᶜ)` with sharp factor `3`. -/
private lemma paste_linear_order_cut_third {n : ℕ} (D : OrientedDigraph n)
    (L : Finset (Fin n))
    (hL_ord : let eL : Fin L.card ≃ L := L.equivFin.symm
              ∃ posL : Equiv.Perm (Fin L.card),
                3 * backwardArcCount (inducedDigraph D fun i => (eL i).1) posL ≤
                  nonadjPairCount (inducedDigraph D fun i => (eL i).1) Finset.univ)
    (hR_ord : let R : Finset (Fin n) := Lᶜ
              let eR : Fin R.card ≃ R := R.equivFin.symm
              ∃ posR : Equiv.Perm (Fin R.card),
                3 * backwardArcCount (inducedDigraph D fun i => (eR i).1) posR ≤
                  nonadjPairCount (inducedDigraph D fun i => (eR i).1) Finset.univ)
    (hcut : 3 * cutBackCost36 D L ≤ cutCrossGaps36 D L) :
    ∃ pos : Equiv.Perm (Fin n), 3 * backwardArcCount D pos ≤ nonadjPairCount D Finset.univ := by
  classical
  let R : Finset (Fin n) := Lᶜ
  let eL : Fin L.card ≃ L := L.equivFin.symm
  let eR : Fin R.card ≃ R := R.equivFin.symm
  obtain ⟨posL, hL⟩ := hL_ord
  obtain ⟨posR, hR⟩ := hR_ord
  have hcard_sum : L.card + R.card = n := by
    dsimp [R]; rw [Finset.card_add_card_compl, Fintype.card_fin]
  let eSplit : Fin n ≃ L ⊕ R :=
    { toFun := fun x => if hx : x ∈ L then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun x => by by_cases hx : x ∈ L <;> simp [hx]
      right_inv := fun s => by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · simp [Finset.mem_compl.mp hx] }
  let eFin : Fin L.card ⊕ Fin R.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hcard_sum)
  let pos : Equiv.Perm (Fin n) :=
    eSplit.trans ((eL.symm.trans posL).sumCongr (eR.symm.trans posR)) |>.trans eFin
  have hpos_L : ∀ (x : Fin n) (hx : x ∈ L),
      (pos x).val = (posL (eL.symm ⟨x, hx⟩)).val := fun x hx => by
    simp [pos, eSplit, eFin, hx]
  have hpos_R : ∀ (x : Fin n) (hx : x ∈ R),
      (pos x).val = L.card + (posR (eR.symm ⟨x, hx⟩)).val := fun x hx => by
    have hnot : x ∉ L := Finset.mem_compl.mp hx
    simp [pos, eSplit, eFin, hnot]
  have hsplit : ∀ f : Fin n → Fin n → ℕ,
      (∑ u : Fin n, ∑ v : Fin n, f u v) =
        (∑ u ∈ L, ∑ v ∈ L, f u v) + (∑ u ∈ L, ∑ v ∈ R, f u v) +
        (∑ u ∈ R, ∑ v ∈ L, f u v) + (∑ u ∈ R, ∑ v ∈ R, f u v) := fun f => by
    have h1 : ∀ u, ∑ v : Fin n, f u v = (∑ v ∈ L, f u v) + ∑ v ∈ R, f u v := fun u =>
      (Finset.sum_add_sum_compl L (f u)).symm
    simp_rw [h1, Finset.sum_add_distrib]
    have h2 := (Finset.sum_add_sum_compl L (fun u => ∑ v ∈ L, f u v)).symm
    have h3 := (Finset.sum_add_sum_compl L (fun u => ∑ v ∈ R, f u v)).symm
    dsimp only [R] at *
    omega
  have hback : backwardArcCount D pos =
      backwardArcCount (inducedDigraph D fun i => (eL i).1) posL +
      backwardArcCount (inducedDigraph D fun i => (eR i).1) posR +
      cutBackCost36 D L := by
    unfold backwardArcCount
    rw [hsplit]
    have hLR : ∑ u ∈ L, ∑ v ∈ R, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
        have hnot : ¬(pos v).val < (pos u).val := by
          rw [hpos_L u hu, hpos_R v hv]
          have := (posL (eL.symm ⟨u, hu⟩)).isLt; omega
        simp [hnot]
    have hRL : ∑ u ∈ R, ∑ v ∈ L, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
        cutBackCost36 D L :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
        have hlt : (pos v).val < (pos u).val := by
          rw [hpos_L v hv, hpos_R u hu]
          have := (posL (eL.symm ⟨v, hv⟩)).isLt; omega
        simp [hlt]
    have hLL : ∑ u ∈ L, ∑ v ∈ L, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
        ∑ i : Fin L.card, ∑ j : Fin L.card,
          if (inducedDigraph D fun k => (eL k).1).adj i j = true ∧ (posL j).val < (posL i).val then 1 else 0 := by
      calc ∑ u ∈ L, ∑ v ∈ L, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0)
          = ∑ u : L, ∑ v : L, (if D.adj u.1 v.1 = true ∧ (pos v.1).val < (pos u.1).val then 1 else 0) := by
              rw [← Finset.sum_coe_sort L]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort L _).symm
        _ = ∑ i : Fin L.card, ∑ j : Fin L.card,
              (if D.adj (eL i).1 (eL j).1 = true ∧ (pos (eL j).1).val < (pos (eL i).1).val then 1 else 0) := by
              rw [← Equiv.sum_comp eL]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eL _).symm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hpos_L (eL i).1 (eL i).2, hpos_L (eL j).1 (eL j).2,
                Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
    have hRR : ∑ u ∈ R, ∑ v ∈ R, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
        ∑ i : Fin R.card, ∑ j : Fin R.card,
          if (inducedDigraph D fun k => (eR k).1).adj i j = true ∧ (posR j).val < (posR i).val then 1 else 0 := by
      calc ∑ u ∈ R, ∑ v ∈ R, (if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0)
          = ∑ u : R, ∑ v : R, (if D.adj u.1 v.1 = true ∧ (pos v.1).val < (pos u.1).val then 1 else 0) := by
              rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort R _).symm
        _ = ∑ i : Fin R.card, ∑ j : Fin R.card,
              (if D.adj (eR i).1 (eR j).1 = true ∧ (pos (eR j).1).val < (pos (eR i).1).val then 1 else 0) := by
              rw [← Equiv.sum_comp eR]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eR _).symm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hpos_R (eR i).1 (eR i).2, hpos_R (eR j).1 (eR j).2,
                Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              simp only [add_lt_add_iff_left]; rfl
    rw [hLR, hRL, hLL, hRR]; omega
  have hgap : nonadjPairCount D Finset.univ =
      nonadjPairCount (inducedDigraph D fun i => (eL i).1) Finset.univ +
      nonadjPairCount (inducedDigraph D fun i => (eR i).1) Finset.univ +
      cutCrossGaps36 D L := by
    have h2 : 2 * nonadjPairCount D Finset.univ =
        2 * nonadjPairCount (inducedDigraph D fun i => (eL i).1) Finset.univ +
        2 * nonadjPairCount (inducedDigraph D fun i => (eR i).1) Finset.univ +
        2 * cutCrossGaps36 D L := by
      rw [two_mul_nonadjPairCount, two_mul_nonadjPairCount, two_mul_nonadjPairCount]
      unfold orderedNonadjCount cutCrossGaps36
      rw [hsplit]
      have hLL : (∑ u ∈ L, ∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ i : Fin L.card, ∑ j : Fin L.card,
            if i ≠ j ∧ (inducedDigraph D fun k => (eL k).1).adj i j = false ∧
              (inducedDigraph D fun k => (eL k).1).adj j i = false then 1 else 0 := by
        calc _ = ∑ u : L, ∑ v : L, if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0 := by
                rw [← Finset.sum_coe_sort L]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort L _).symm
          _ = ∑ i : Fin L.card, ∑ j : Fin L.card,
                if (eL i).1 ≠ (eL j).1 ∧ D.adj (eL i).1 (eL j).1 = false ∧ D.adj (eL j).1 (eL i).1 = false then 1 else 0 := by
                rw [← Equiv.sum_comp eL]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eL _).symm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                dsimp only [inducedDigraph]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : (eL i).1 ≠ (eL j).1 := fun h => hij (eL.injective (Subtype.ext h))
                  simp [hij, hne]
      have hRR : (∑ u ∈ R, ∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ i : Fin R.card, ∑ j : Fin R.card,
            if i ≠ j ∧ (inducedDigraph D fun k => (eR k).1).adj i j = false ∧
              (inducedDigraph D fun k => (eR k).1).adj j i = false then 1 else 0 := by
        calc _ = ∑ u : R, ∑ v : R, if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0 := by
                rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort R _).symm
          _ = ∑ i : Fin R.card, ∑ j : Fin R.card,
                if (eR i).1 ≠ (eR j).1 ∧ D.adj (eR i).1 (eR j).1 = false ∧ D.adj (eR j).1 (eR i).1 = false then 1 else 0 := by
                rw [← Equiv.sum_comp eR]; exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp eR _).symm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                dsimp only [inducedDigraph]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : (eR i).1 ≠ (eR j).1 := fun h => hij (eR.injective (Subtype.ext h))
                  simp [hij, hne]
      have hLR : (∑ u ∈ L, ∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0 :=
        Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
          have hne : u ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
          simp [hne]
      have hRL : (∑ u ∈ R, ∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
          ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ u := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
        by_cases h1 : D.adj u v = false <;> by_cases h2 : D.adj v u = false <;> simp [hne, h1, h2]
      rw [hLL, hRR, hLR, hRL]; omega
    omega
  refine ⟨pos, ?_⟩
  dsimp only [eL, eR, R] at hback hgap
  omega

/-- **Sharp `1 / 3` Feedback-Arc Ordering Theorem for All `QFree(4)` Digraphs (`V54` Thm 3.1):**
    Every finite `4`-cycle-free oriented digraph `D` admits a linear ordering `pos : Perm (Fin n)`
    with at most one-third as many backward arcs as nonadjacent pairs:
    `3 * backwardArcCount D pos ≤ nonadjPairCount D Finset.univ`
    (unconditionally beating Liang–Xu 2012's `1 / 2`). -/
theorem qfree4_exists_fas_le_third_gaps :
    ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∃ pos : Equiv.Perm (Fin n), 3 * backwardArcCount D pos ≤ nonadjPairCount D Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hfree
    by_cases hn : n ≤ 1
    · refine ⟨Equiv.refl (Fin n), ?_⟩
      have h0 : backwardArcCount D (Equiv.refl (Fin n)) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
          have : u = v := Fin.ext (by omega)
          subst this; simp [D.irrefl]
      omega
    · have hn2 : 2 ≤ n := by omega
      by_cases hsc : ∀ u v : Fin n, ∃ k : ℕ, D.hasWalk k u v
      · have hpos_out : ∀ v : Fin n, (openTwoOutBall36 D v).Nonempty := fun v => by
          let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hvw_ne : v ≠ w := by
            intro h; have hval := congrArg Fin.val h; dsimp [w] at hval
            by_cases hv : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hv] at hval; omega
            · have hvn : v.val + 1 = n := by omega
              rw [hvn, Nat.mod_self] at hval; omega
          obtain ⟨k, hwalk⟩ := hsc v w
          cases k with
          | zero => exact absurd hwalk hvw_ne
          | succ k' =>
              obtain ⟨x, hvx, _⟩ := hwalk
              exact ⟨x, mem_openTwoOutBall36.mpr (Or.inl hvx)⟩
        have hpos_in : ∀ v : Fin n, (openTwoInBall36 D v).Nonempty := fun v => by
          let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hvw_ne : w ≠ v := by
            intro h; have hval := congrArg Fin.val h; dsimp [w] at hval
            by_cases hv : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hv] at hval; omega
            · have hvn : v.val + 1 = n := by omega
              rw [hvn, Nat.mod_self] at hval; omega
          obtain ⟨k, hwalk⟩ := hsc w v
          have hlast : ∀ (m : ℕ) (a b : Fin n), a ≠ b → D.hasWalk m a b → ∃ x, D.adj x b = true := by
            intro m
            induction m with
            | zero => intro a b hne h; exact absurd h hne
            | succ m ihm =>
                intro a b _ ⟨c, hac, hcb⟩
                by_cases hcb_eq : c = b
                · subst hcb_eq; exact ⟨a, hac⟩
                · exact ihm c b hcb_eq hcb
          obtain ⟨x, hxv⟩ := hlast k w v hvw_ne hwalk
          exact ⟨x, mem_openTwoInBall36.mpr (Or.inl hxv)⟩
        have hchg := qfree4_twoLayer_threeCharge_collision_cancel D hfree
        have hsq_nn : (0 : ℤ) ≤ ∑ b : Fin n,
            ((qfree4CollisionU D b).card - (qfree4CollisionW D b).card : ℤ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hp2_nn : (0 : ℤ) ≤ 2 * (inducedTwoPathCount D : ℤ) := by positivity
        have hsum_nat : 3 * ((∑ v : Fin n, cutBackCost36 D (openTwoOutBall36 D v)ᶜ) +
              (∑ v : Fin n, cutBackCost36 D (openTwoInBall36 D v))) ≤
            (∑ v : Fin n, cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ) +
            (∑ v : Fin n, cutCrossGaps36 D (openTwoInBall36 D v)) := by
          have hZ : (3 * ((∑ v : Fin n, cutBackCost36 D (openTwoOutBall36 D v)ᶜ) +
              (∑ v : Fin n, cutBackCost36 D (openTwoInBall36 D v))) : ℤ) ≤
              ((∑ v : Fin n, cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ) +
               (∑ v : Fin n, cutCrossGaps36 D (openTwoInBall36 D v)) : ℤ) := by linarith
          exact_mod_cast hZ
        have hsum : ∑ v : Fin n, (3 * cutBackCost36 D (openTwoOutBall36 D v)ᶜ +
              3 * cutBackCost36 D (openTwoInBall36 D v)) ≤
            ∑ v : Fin n, (cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ +
              cutCrossGaps36 D (openTwoInBall36 D v)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; omega
        have hex : ∃ v : Fin n,
            3 * cutBackCost36 D (openTwoOutBall36 D v)ᶜ ≤ cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ ∨
            3 * cutBackCost36 D (openTwoInBall36 D v) ≤ cutCrossGaps36 D (openTwoInBall36 D v) := by
          by_contra hall; push Not at hall
          have hlt : ∑ v : Fin n, (cutCrossGaps36 D (openTwoOutBall36 D v)ᶜ +
                cutCrossGaps36 D (openTwoInBall36 D v)) <
              ∑ v : Fin n, (3 * cutBackCost36 D (openTwoOutBall36 D v)ᶜ +
                3 * cutBackCost36 D (openTwoInBall36 D v)) :=
            Finset.sum_lt_sum (fun v _ => by have := hall v; omega)
              ⟨⟨0, by omega⟩, Finset.mem_univ _, by have := hall ⟨0, by omega⟩; omega⟩
          omega
        obtain ⟨v, hgood | hgood⟩ := hex
        · let L := (openTwoOutBall36 D v)ᶜ
          have hL_ne : L.Nonempty := ⟨v, Finset.mem_compl.mpr (self_notMem_openTwoOutBall36 v)⟩
          have hR_ne : Lᶜ.Nonempty := by rw [compl_compl]; exact hpos_out v
          have hL_lt : L.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hR_ne
            simp only [Fintype.card_fin] at *; omega
          have hR_lt : Lᶜ.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hL_ne
            simp only [Fintype.card_fin] at *; omega
          exact paste_linear_order_cut_third D L
            (ih L.card hL_lt (inducedDigraph D fun i => (L.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            (ih Lᶜ.card hR_lt (inducedDigraph D fun i => (Lᶜ.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            hgood
        · let L := openTwoInBall36 D v
          have hL_ne : L.Nonempty := hpos_in v
          have hR_ne : Lᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr (self_notMem_openTwoInBall36 v)⟩
          have hL_lt : L.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hR_ne
            simp only [Fintype.card_fin] at *; omega
          have hR_lt : Lᶜ.card < n := by
            have := Finset.card_add_card_compl L
            have := Finset.Nonempty.card_pos hL_ne
            simp only [Fintype.card_fin] at *; omega
          exact paste_linear_order_cut_third D L
            (ih L.card hL_lt (inducedDigraph D fun i => (L.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            (ih Lᶜ.card hR_lt (inducedDigraph D fun i => (Lᶜ.equivFin.symm i).1)
              (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
            hgood
      · push Not at hsc
        obtain ⟨u0, v0, hno⟩ := hsc
        classical
        let R : Finset (Fin n) := Finset.univ.filter fun w => ∃ k : ℕ, D.hasWalk k u0 w
        let L : Finset (Fin n) := Rᶜ
        have hu0 : u0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
        have hv0 : v0 ∈ L := Finset.mem_compl.mpr fun hm =>
          let ⟨k, hk⟩ := (Finset.mem_filter.mp hm).2
          hno k hk
        have hL_lt : L.card < n := by
          have := Finset.card_add_card_compl L
          have hR_pos : 0 < Lᶜ.card := by rw [compl_compl]; exact Finset.Nonempty.card_pos ⟨u0, hu0⟩
          simp only [Fintype.card_fin] at *; omega
        have hR_lt : Lᶜ.card < n := by
          have := Finset.card_add_card_compl L
          have hL_pos : 0 < L.card := Finset.Nonempty.card_pos ⟨v0, hv0⟩
          simp only [Fintype.card_fin] at *; omega
        have hcost0 : cutBackCost36 D L = 0 := by
          unfold cutBackCost36
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
          have hxR : x ∈ R := by simpa [L] using hx
          have hyNotR : y ∉ R := Finset.mem_compl.mp hy
          obtain ⟨k, hwalk⟩ := (Finset.mem_filter.mp hxR).2
          have hfalse : D.adj x y = false := Bool.eq_false_iff.mpr fun hxy =>
            hyNotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, D.hasWalk_trans hwalk ⟨y, hxy, rfl⟩⟩)
          simp [hfalse]
        exact paste_linear_order_cut_third D L
          (ih L.card hL_lt (inducedDigraph D fun i => (L.equivFin.symm i).1)
            (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
          (ih Lᶜ.card hR_lt (inducedDigraph D fun i => (Lᶜ.equivFin.symm i).1)
            (inducedDigraph_not_hasDirectedCycleLe D _ hfree))
          (by omega)

/-- Subset reverse-ranked form of the sharp `1 / 3` feedback-arc ordering on `QFree(4)`. -/
theorem qfree4_subset_exists_fas_le_third_gaps {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (X : Finset (Fin n)) :
    ∃ ord : Fin X.card ≃ X,
      3 * (∑ i : Fin X.card, ∑ j : Fin X.card,
            if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0) ≤
        nonadjPairCount D X := by
  let eX : Fin X.card ≃ X := X.equivFin.symm
  let DX : OrientedDigraph X.card := inducedDigraph D fun i => (eX i).1
  obtain ⟨pos, hpos⟩ := qfree4_exists_fas_le_third_gaps DX
    (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
  let revPerm : Equiv.Perm (Fin X.card) :=
    { toFun := fun i => ⟨X.card - 1 - i.val, by omega⟩
      invFun := fun i => ⟨X.card - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  let ord : Fin X.card ≃ X := (revPerm.trans pos.symm).trans eX
  refine ⟨ord, ?_⟩
  have hback_eq :
      (∑ i : Fin X.card, ∑ j : Fin X.card,
        if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0) =
      backwardArcCount DX pos := by
    unfold backwardArcCount
    let σ : Equiv.Perm (Fin X.card) := revPerm.trans pos.symm
    calc ∑ i : Fin X.card, ∑ j : Fin X.card,
            (if i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true then 1 else 0)
        = ∑ a : Fin X.card, ∑ b : Fin X.card,
            (if (σ.symm a).val < (σ.symm b).val ∧ D.adj (eX a).1 (eX b).1 = true then 1 else 0) := by
              rw [← Equiv.sum_comp σ.symm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Equiv.sum_comp σ.symm]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [ord, Equiv.trans_apply, σ, Equiv.apply_symm_apply]
      _ = ∑ a : Fin X.card, ∑ b : Fin X.card,
            (if DX.adj a b = true ∧ (pos b).val < (pos a).val then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                have hlt : (σ.symm a).val < (σ.symm b).val ↔ (pos b).val < (pos a).val := by
                  simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, revPerm,
                    Equiv.coe_fn_symm_mk]
                  have ha := (pos a).isLt; have hb := (pos b).isLt; omega
                by_cases h1 : D.adj (eX a).1 (eX b).1 = true <;> by_cases h2 : (pos b).val < (pos a).val <;>
                  simp [DX, inducedDigraph, hlt, h1, h2]
  have hgap_eq : nonadjPairCount DX Finset.univ = nonadjPairCount D X := by
    have h2 : 2 * nonadjPairCount DX Finset.univ = 2 * nonadjPairCount D X := by
      rw [two_mul_nonadjPairCount, two_mul_nonadjPairCount]
      unfold orderedNonadjCount
      calc ∑ i : Fin X.card, ∑ j : Fin X.card,
              (if i ≠ j ∧ DX.adj i j = false ∧ DX.adj j i = false then 1 else 0)
          = ∑ i : Fin X.card, ∑ j : Fin X.card,
              (if (eX i).1 ≠ (eX j).1 ∧ D.adj (eX i).1 (eX j).1 = false ∧ D.adj (eX j).1 (eX i).1 = false then 1 else 0) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  dsimp only [DX, inducedDigraph]
                  by_cases hij : i = j
                  · subst hij; simp
                  · have hne : (eX i).1 ≠ (eX j).1 := fun h => hij (eX.injective (Subtype.ext h))
                    simp [hij, hne]
        _ = ∑ u : X, ∑ v : X,
              (if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0) := by
                rw [Equiv.sum_comp eX (fun u : X => ∑ j : Fin X.card,
                  if u.1 ≠ (eX j).1 ∧ D.adj u.1 (eX j).1 = false ∧ D.adj (eX j).1 u.1 = false then 1 else 0)]
                exact Finset.sum_congr rfl fun u _ =>
                  Equiv.sum_comp eX (fun v : X =>
                    if u.1 ≠ v.1 ∧ D.adj u.1 v.1 = false ∧ D.adj v.1 u.1 = false then 1 else 0)
        _ = ∑ u ∈ X, ∑ v ∈ X,
              (if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) := by
                rw [Finset.sum_coe_sort X (fun u => ∑ v : X,
                  if u ≠ v.1 ∧ D.adj u v.1 = false ∧ D.adj v.1 u = false then 1 else 0)]
                exact Finset.sum_congr rfl fun u _ =>
                  Finset.sum_coe_sort X (fun v =>
                    if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0)
    omega
  omega

/-! ### Part 2 — Complement `W_B` Conservation `(D.1)`, `2 T_000` `(1.2)`,
    Support-`QFree(4)` Polytope `(1.5)`, & Low-Rank Skew-Spectral Split `(1.6)` -/

/-- Count `U_{00} = T_{001}` of transitive triples `(u → v → w, u → w)` in `T` whose hypotenuse
    `u → w` is marked (`D`) while both legs `u → v, v → w` are unmarked (`T \ D`). -/
def dtmU00Count {n : ℕ} (T D : OrientedDigraph n) : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    D.adj t.1 t.2.2 = true ∧ T.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true ∧
    D.adj t.1 t.2.1 = false ∧ D.adj t.2.1 t.2.2 = false).card

/-- Count `C_{000}` of unordered directed 3-cycles of `T` having zero marked arcs in `D`
    (uniquely anchored at the minimum vertex `t.1`). -/
def dtmC000Count {n : ℕ} (T D : OrientedDigraph n) : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    t.1.val < t.2.1.val ∧ t.1.val < t.2.2.val ∧
    T.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true ∧ T.adj t.2.2 t.1 = true ∧
    D.adj t.1 t.2.1 = false ∧ D.adj t.2.1 t.2.2 = false ∧ D.adj t.2.2 t.1 = false).card

/-- Count `T_{000}` of transitive triples `(u → v → w, u → w)` of `T` having zero marked arcs. -/
def dtmT000Count {n : ℕ} (T D : OrientedDigraph n) : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    T.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true ∧ T.adj t.1 t.2.2 = true ∧
    D.adj t.1 t.2.1 = false ∧ D.adj t.2.1 t.2.2 = false ∧ D.adj t.1 t.2.2 = false).card

/-- Tournament score variance `W_T = ∑_v (t_v - (n - 1) / 2)²`. -/
noncomputable def tournamentScoreVar {n : ℕ} (T : OrientedDigraph n) : ℝ :=
  ∑ v : Fin n, ((T.outDeg v : ℝ) - ((n : ℝ) - 1) / 2) ^ 2

private lemma transHypCount_eq_sum36 {n : ℕ} (T : OrientedDigraph n) (u x : Fin n) :
    transHypCount T u x = ∑ y : Fin n, if T.adj u y = true ∧ T.adj y x = true then 1 else 0 := by
  unfold transHypCount
  have hEq : T.outNbrs u ∩ T.inNbrs x = Finset.univ.filter fun y => T.adj u y = true ∧ T.adj y x = true := by
    ext y; simp [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs]
  rw [hEq, Finset.card_filter]

private lemma cyc3Count_eq_sum36 {n : ℕ} (T : OrientedDigraph n) (u x : Fin n) :
    cyc3Count T u x = ∑ y : Fin n, if T.adj x y = true ∧ T.adj y u = true then 1 else 0 := by
  unfold cyc3Count
  have hEq : T.inNbrs u ∩ T.outNbrs x = Finset.univ.filter fun y => T.adj x y = true ∧ T.adj y u = true := by
    ext y; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, and_comm]
  rw [hEq, Finset.card_filter]

private lemma arcCount_eq_sum_outDeg36 {n : ℕ} (D : OrientedDigraph n) :
    arcCount D = ∑ v : Fin n, D.outDeg v := by
  rw [arcCount_eq_sum_ite]
  exact Finset.sum_congr rfl fun v _ => by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    rw [Finset.card_filter]

private lemma transTriCount36_eq {n : ℕ} (D : OrientedDigraph n) :
    2 * outNbrNonadjSum D +
      2 * (∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
            if D.adj u y = true ∧ D.adj y x = true ∧ D.adj u x = true then 1 else 0) =
      ∑ v : Fin n, D.outDeg v * (D.outDeg v - 1) := by
  have hper : ∀ v : Fin n,
      2 * nonadjPairCount D (D.outNbrs v) +
        2 * (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj y x = true then 1 else 0) =
      D.outDeg v * (D.outDeg v - 1) := fun v => by
    rw [two_mul_nonadjPairCount]
    unfold orderedNonadjCount
    have hsw : (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj y x = true then 1 else 0) =
        (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj x y = true then 1 else 0) := Finset.sum_comm
    have hpart : ∀ y ∈ D.outNbrs v, ∀ x ∈ D.outNbrs v,
        (if y ≠ x ∧ D.adj y x = false ∧ D.adj x y = false then 1 else 0) +
        (if D.adj y x = true then 1 else 0) +
        (if D.adj x y = true then 1 else 0) = if y ≠ x then 1 else 0 := fun y _ x _ => by
      by_cases hyx : y = x
      · subst hyx; simp [D.irrefl]
      · cases h1 : D.adj y x
        · cases h2 : D.adj x y <;> simp [hyx]
        · have h2 := D.antisymm y x h1; simp [hyx, h2]
    have hsum : (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v,
          if y ≠ x ∧ D.adj y x = false ∧ D.adj x y = false then 1 else 0) +
        (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj y x = true then 1 else 0) +
        (∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if D.adj x y = true then 1 else 0) =
        ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, if y ≠ x then 1 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => hpart y hy x hx
    have hneq : ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if y ≠ x then 1 else 0) =
        D.outDeg v * (D.outDeg v - 1) := by
      calc ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if y ≠ x then 1 else 0)
          = ∑ y ∈ D.outNbrs v, ((D.outNbrs v).erase y).card :=
              Finset.sum_congr rfl fun y _ => by
                rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_erase, ne_comm, and_comm]
        _ = ∑ _y ∈ D.outNbrs v, (D.outDeg v - 1) :=
              Finset.sum_congr rfl fun y hy => Finset.card_erase_of_mem hy
        _ = D.outDeg v * (D.outDeg v - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    omega
  have htri : ∑ v : Fin n, ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if D.adj y x = true then 1 else 0) =
      ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
        if D.adj u y = true ∧ D.adj y x = true ∧ D.adj u x = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    calc ∑ y ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v, (if D.adj y x = true then 1 else 0)
        = ∑ y ∈ D.outNbrs v, ∑ x : Fin n, (if D.adj v x = true then if D.adj y x = true then 1 else 0 else 0) :=
            Finset.sum_congr rfl fun y _ =>
              Finset.sum_filter (p := fun x => D.adj v x = true)
                (f := fun x => if D.adj y x = true then 1 else 0)
      _ = ∑ y ∈ D.outNbrs v, ∑ x : Fin n, (if D.adj y x = true ∧ D.adj v x = true then 1 else 0) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
              by_cases h1 : D.adj v x = true <;> by_cases h2 : D.adj y x = true <;> simp [h1, h2]
      _ = ∑ y : Fin n, (if D.adj v y = true then
            ∑ x : Fin n, (if D.adj y x = true ∧ D.adj v x = true then 1 else 0) else 0) := by
            rw [← Finset.sum_filter]; rfl
      _ = ∑ y : Fin n, ∑ x : Fin n,
            (if D.adj v y = true ∧ D.adj y x = true ∧ D.adj v x = true then 1 else 0) :=
            Finset.sum_congr rfl fun y _ => by by_cases hy : D.adj v y = true <;> simp [hy]
  have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hper v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htri] at htot
  exact htot

/-- **Exact Complement Conservation Law `(D.1)` (`V54` Thm 2.1(2)):**
    For every Eulerian directed-triangle-marking `(T, D)` on `n` vertices,
    `D + nd + 2 M + 2 U_{00} + 2 C_{000} + W_T = n (n² - 1) / 12`. -/
theorem eulerian_dtm_exact_complement_conservation {n : ℕ}
    (T D : OrientedDigraph n) (hM : IsTriangleFreeMarking T D) (hEul : D.IsEulerian) :
    (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) + (arcCount D : ℝ) +
      2 * (outNbrNonadjSum D : ℝ) + 2 * (dtmU00Count T D : ℝ) +
      2 * (dtmC000Count T D : ℝ) + tournamentScoreVar T =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp [arcCount, outNbrNonadjSum, dtmU00Count, dtmC000Count, tournamentScoreVar]
  -- Exact decomposition `Hset = (S1 ∪ S2) ⊔ U00set`.
  let S1 : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => D.adj t.1 t.2.2 = true ∧ D.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true
  let S2 : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => D.adj t.1 t.2.2 = true ∧ D.adj t.2.1 t.2.2 = true ∧ T.adj t.1 t.2.1 = true
  let Hset : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => D.adj t.1 t.2.2 = true ∧ T.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true
  let U00set : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      D.adj t.1 t.2.2 = true ∧ T.adj t.1 t.2.1 = true ∧ T.adj t.2.1 t.2.2 = true ∧
      D.adj t.1 t.2.1 = false ∧ D.adj t.2.1 t.2.2 = false
  have hH_split : Hset = (S1 ∪ S2) ∪ U00set := by
    ext ⟨u, y, x⟩
    simp only [Hset, S1, S2, U00set, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hux, huyT, hyxT⟩
      by_cases h1 : D.adj u y = true
      · exact Or.inl (Or.inl ⟨hux, h1, hyxT⟩)
      · by_cases h2 : D.adj y x = true
        · exact Or.inl (Or.inr ⟨hux, h2, huyT⟩)
        · exact Or.inr ⟨hux, huyT, hyxT, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2⟩
    · rintro ((⟨hux, h1, hyxT⟩ | ⟨hux, h2, huyT⟩) | ⟨hux, huyT, hyxT, _, _⟩)
      · exact ⟨hux, hM.2.1 u y h1, hyxT⟩
      · exact ⟨hux, huyT, hM.2.1 y x h2⟩
      · exact ⟨hux, huyT, hyxT⟩
  have hH_disj : Disjoint (S1 ∪ S2) U00set := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [S1, S2, U00set, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, h1', _⟩ | ⟨_, h2', _⟩
    · rw [h2.2.2.2.1] at h1'; cases h1'
    · rw [h2.2.2.2.2] at h2'; cases h2'
  have hS1_card : 2 * S1.card = ∑ u : Fin n, D.outDeg u * (D.outDeg u - 1) := by
    have h1 : S1.card = ∑ u : Fin n, ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u,
        if T.adj y x = true then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ y : Fin n, ∑ x : Fin n, (if D.adj u x = true ∧ D.adj u y = true ∧ T.adj y x = true then 1 else 0)
          = ∑ y : Fin n, if D.adj u y = true then
              ∑ x : Fin n, (if D.adj u x = true ∧ T.adj y x = true then 1 else 0) else 0 :=
                Finset.sum_congr rfl fun y _ => by by_cases hy : D.adj u y = true <;> simp [hy]
        _ = ∑ y ∈ D.outNbrs u, ∑ x : Fin n, (if D.adj u x = true ∧ T.adj y x = true then 1 else 0) := by
              rw [← Finset.sum_filter]; rfl
        _ = ∑ y ∈ D.outNbrs u, ∑ x : Fin n, if D.adj u x = true then (if T.adj y x = true then 1 else 0) else 0 :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
                by_cases hx : D.adj u x = true <;> simp [hx]
        _ = ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, (if T.adj y x = true then 1 else 0) :=
              Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter]; rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsw : (∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj y x = true then 1 else 0) =
        ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj x y = true then 1 else 0 := Finset.sum_comm
    have hsum : (∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj y x = true then 1 else 0) +
        (∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if T.adj x y = true then 1 else 0) =
        ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, if y ≠ x then 1 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hyx : y = x
      · subst hyx; simp [T.irrefl]
      · rcases hM.1 y x hyx with h | h
        · simp [hyx, h, T.antisymm y x h]
        · simp [hyx, h, T.antisymm x y h]
    have hneq : ∑ y ∈ D.outNbrs u, ∑ x ∈ D.outNbrs u, (if y ≠ x then 1 else 0) =
        D.outDeg u * (D.outDeg u - 1) := by
      calc _ = ∑ y ∈ D.outNbrs u, ((D.outNbrs u).erase y).card :=
              Finset.sum_congr rfl fun y _ => by
                rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_erase, ne_comm, and_comm]
        _ = ∑ _y ∈ D.outNbrs u, (D.outDeg u - 1) :=
              Finset.sum_congr rfl fun y hy => Finset.card_erase_of_mem hy
        _ = D.outDeg u * (D.outDeg u - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    omega
  have hS2_card : 2 * S2.card = ∑ x : Fin n, D.outDeg x * (D.outDeg x - 1) := by
    have h1 : S2.card = ∑ x : Fin n, ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x,
        if T.adj u y = true then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      calc ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
              (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0)
          = ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
              (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : Fin n, ∑ u : Fin n, ∑ y : Fin n,
              (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0) := Finset.sum_comm
        _ = ∑ x : Fin n, ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, (if T.adj u y = true then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by
                calc ∑ u : Fin n, ∑ y : Fin n, (if D.adj u x = true ∧ D.adj y x = true ∧ T.adj u y = true then 1 else 0)
                    = ∑ u : Fin n, if D.adj u x = true then
                        ∑ y : Fin n, (if D.adj y x = true ∧ T.adj u y = true then 1 else 0) else 0 :=
                          Finset.sum_congr rfl fun u _ => by by_cases hu : D.adj u x = true <;> simp [hu]
                  _ = ∑ u ∈ D.inNbrs x, ∑ y : Fin n, (if D.adj y x = true ∧ T.adj u y = true then 1 else 0) := by
                        rw [← Finset.sum_filter]; rfl
                  _ = ∑ u ∈ D.inNbrs x, ∑ y : Fin n, if D.adj y x = true then (if T.adj u y = true then 1 else 0) else 0 :=
                        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by
                          by_cases hy : D.adj y x = true <;> simp [hy]
                  _ = ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, (if T.adj u y = true then 1 else 0) :=
                        Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter]; rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsw : (∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj u y = true then 1 else 0) =
        ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj y u = true then 1 else 0 := Finset.sum_comm
    have hsum : (∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj u y = true then 1 else 0) +
        (∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if T.adj y u = true then 1 else 0) =
        ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, if u ≠ y then 1 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases huy : u = y
      · subst huy; simp [T.irrefl]
      · rcases hM.1 u y huy with h | h
        · simp [huy, h, T.antisymm u y h]
        · simp [huy, h, T.antisymm y u h]
    have hneq : ∑ u ∈ D.inNbrs x, ∑ y ∈ D.inNbrs x, (if u ≠ y then 1 else 0) =
        D.inDeg x * (D.inDeg x - 1) := by
      calc _ = ∑ u ∈ D.inNbrs x, ((D.inNbrs x).erase u).card :=
              Finset.sum_congr rfl fun u _ => by
                rw [← Finset.card_filter]; congr 1; ext y; simp [Finset.mem_erase, ne_comm, and_comm]
        _ = ∑ _u ∈ D.inNbrs x, (D.inDeg x - 1) :=
              Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
        _ = D.inDeg x * (D.inDeg x - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    have he : D.outDeg x = D.inDeg x := hEul x
    rw [← he] at hneq
    omega
  have hInter_card : (S1 ∩ S2).card =
      ∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
        if D.adj u y = true ∧ D.adj y x = true ∧ D.adj u x = true then 1 else 0 := by
    have hfilt : S1 ∩ S2 = Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
        D.adj t.1 t.2.1 = true ∧ D.adj t.2.1 t.2.2 = true ∧ D.adj t.1 t.2.2 = true := by
      ext ⟨u, y, x⟩
      simp only [Finset.mem_inter, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hux, huy, _⟩, ⟨_, hyx, _⟩⟩; exact ⟨huy, hyx, hux⟩
      · rintro ⟨huy, hyx, hux⟩; exact ⟨⟨hux, huy, hM.2.1 y x hyx⟩, ⟨hux, hyx, hM.2.1 u y huy⟩⟩
    rw [hfilt, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
  have hH_card : Hset.card = ∑ u : Fin n, ∑ x : Fin n,
      if D.adj u x = true then transHypCount T u x else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hux : D.adj u x = true
    · simp only [hux, true_and, ↓reduceIte, transHypCount_eq_sum36]
    · simp [hux]
  have hH_eq : 2 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then transHypCount T u x else 0) =
      (∑ v : Fin n, D.outDeg v * (D.outDeg v - 1)) + 2 * outNbrNonadjSum D + 2 * dtmU00Count T D := by
    have hiu := Finset.card_union_add_card_inter S1 S2
    have hsplit_c : Hset.card = (S1 ∪ S2).card + U00set.card := by
      rw [hH_split, Finset.card_union_of_disjoint hH_disj]
    have htri := transTriCount36_eq D
    have hU00 : U00set.card = dtmU00Count T D := rfl
    omega
  -- Exact decomposition `c3Total(T) = 3 * C_{100} + 3 * C_{000}`.
  have hc3_exact : (∑ u : Fin n, ∑ x ∈ T.outNbrs u, cyc3Count T u x) =
      3 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then cyc3Count T u x else 0) +
      3 * dtmC000Count T D := by
    have hL : ∑ u : Fin n, ∑ x : Fin n, (if D.adj u x = true then cyc3Count T u x else 0) =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          if D.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hux : D.adj u x = true
      · simp only [hux, true_and, ↓reduceIte, cyc3Count_eq_sum36]
      · simp [hux]
    have hR : ∑ u : Fin n, ∑ x ∈ T.outNbrs u, cyc3Count T u x =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc ∑ x ∈ T.outNbrs u, cyc3Count T u x
          = ∑ x : Fin n, if T.adj u x = true then cyc3Count T u x else 0 := by rw [← Finset.sum_filter]; rfl
        _ = ∑ x : Fin n, ∑ y : Fin n,
              if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by
                by_cases hTux : T.adj u x = true
                · simp only [hTux, true_and, ↓reduceIte, cyc3Count_eq_sum36]
                · simp [hTux]
    let f : Fin n → Fin n → Fin n → ℕ := fun u x y =>
      if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧ D.adj u x = true then 1 else 0
    let g0 : Fin n → Fin n → Fin n → ℕ := fun u x y =>
      if T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
        D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false then 1 else 0
    have hL' : ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          (if D.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true then 1 else 0) =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        dsimp [f]; by_cases h : D.adj u x = true
        · simp [h, hM.2.1 u x h]
        · simp [h]
    have hrot1 : ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f x y u := by
      calc ∑ u, ∑ x, ∑ y, f u x y = ∑ u, ∑ y, ∑ x, f u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ u, ∑ x, f u x y := Finset.sum_comm
    have hrot2 : ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f y u x := by
      calc ∑ u, ∑ x, ∑ y, f u x y = ∑ x, ∑ u, ∑ y, f u x y := Finset.sum_comm
        _ = ∑ x, ∑ y, ∑ u, f u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h3f : 3 * ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, f u x y =
        ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, (f u x y + f x y u + f y u x) := by
      simp_rw [Finset.sum_add_distrib]; rw [← hrot1, ← hrot2]; omega
    have h3g0 : 3 * dtmC000Count T D = ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, g0 u x y := by
      let m0 : Fin n → Fin n → Fin n → ℕ := fun u x y =>
        if u.val < x.val ∧ u.val < y.val ∧ T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
          D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false then 1 else 0
      have hm0_eq : dtmC000Count T D = ∑ u : Fin n, ∑ x : Fin n, ∑ y : Fin n, m0 u x y := by
        unfold dtmC000Count; rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
      have hr1 : ∑ u, ∑ x, ∑ y, m0 u x y = ∑ u, ∑ x, ∑ y, m0 x y u := by
        calc ∑ u, ∑ x, ∑ y, m0 u x y = ∑ u, ∑ y, ∑ x, m0 u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y, ∑ u, ∑ x, m0 u x y := Finset.sum_comm
      have hr2 : ∑ u, ∑ x, ∑ y, m0 u x y = ∑ u, ∑ x, ∑ y, m0 y u x := by
        calc ∑ u, ∑ x, ∑ y, m0 u x y = ∑ x, ∑ u, ∑ y, m0 u x y := Finset.sum_comm
          _ = ∑ x, ∑ y, ∑ u, m0 u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have h3m : 3 * dtmC000Count T D = ∑ u, ∑ x, ∑ y, (m0 u x y + m0 x y u + m0 y u x) := by
        rw [hm0_eq]; simp_rw [Finset.sum_add_distrib]; rw [← hr1, ← hr2]; omega
      rw [h3m]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hC : T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
          D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false
      · rcases hC with ⟨h1, h2, h3, d1, d2, d3⟩
        have hne1 : u.val ≠ x.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h1; cases h1)
        have hne2 : x.val ≠ y.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h2; cases h2)
        have hne3 : y.val ≠ u.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h3; cases h3)
        have hg : g0 u x y = 1 := by
          dsimp only [g0]; split_ifs with h
          · rfl
          · exact absurd ⟨h1, h2, h3, d1, d2, d3⟩ h
        have h1m : m0 u x y = if u.val < x.val ∧ u.val < y.val then 1 else 0 := by
          dsimp only [m0]; split_ifs <;> first | rfl | exfalso; tauto
        have h2m : m0 x y u = if x.val < y.val ∧ x.val < u.val then 1 else 0 := by
          dsimp only [m0]; split_ifs <;> first | rfl | exfalso; tauto
        have h3m : m0 y u x = if y.val < u.val ∧ y.val < x.val then 1 else 0 := by
          dsimp only [m0]; split_ifs <;> first | rfl | exfalso; tauto
        change m0 u x y + m0 x y u + m0 y u x = g0 u x y
        rw [hg, h1m, h2m, h3m]
        split_ifs <;> omega
      · have hg : g0 u x y = 0 := by
          dsimp only [g0]; simp only [hC, ↓reduceIte]
        have h1m : m0 u x y = 0 := by
          dsimp only [m0]; split_ifs with h
          · exact absurd h.2.2 hC
          · rfl
        have h2m : m0 x y u = 0 := by
          dsimp only [m0]; split_ifs with h
          · exact absurd ⟨h.2.2.2.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩ hC
          · rfl
        have h3m : m0 y u x = 0 := by
          dsimp only [m0]; split_ifs with h
          · exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1⟩ hC
          · rfl
        change m0 u x y + m0 x y u + m0 y u x = g0 u x y
        rw [hg, h1m, h2m, h3m]
    rw [hL, hL', hR, h3f, h3g0]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp [f, g0]
    by_cases hC : T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true
    · rcases hC with ⟨h1, h2, h3⟩
      simp only [h1, h2, h3, true_and, ↓reduceIte]
      by_cases d1 : D.adj u x = true <;> by_cases d2 : D.adj x y = true <;> by_cases d3 : D.adj y u = true
      · exact absurd ⟨d1, d2⟩ (hM.2.2 u x y h1 h2 h3)
      · exact absurd ⟨d1, d2⟩ (hM.2.2 u x y h1 h2 h3)
      · exact absurd ⟨d3, d1⟩ (hM.2.2 y u x h3 h1 h2)
      · simp [d1, d2, d3]
      · exact absurd ⟨d2, d3⟩ (hM.2.2 x y u h2 h3 h1)
      · simp [d1, d2, d3]
      · simp [d1, d2, d3]
      · simp [d1, d2, d3]
    · have hf1 : ¬(T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧ D.adj u x = true) :=
        fun h => hC ⟨h.1, h.2.1, h.2.2.1⟩
      have hf2 : ¬(T.adj x y = true ∧ T.adj y u = true ∧ T.adj u x = true ∧ D.adj x y = true) :=
        fun h => hC ⟨h.2.2.1, h.1, h.2.1⟩
      have hf3 : ¬(T.adj y u = true ∧ T.adj u x = true ∧ T.adj x y = true ∧ D.adj y u = true) :=
        fun h => hC ⟨h.2.1, h.2.2.1, h.1⟩
      have hg : ¬(T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
          D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false) :=
        fun h => hC ⟨h.1, h.2.1, h.2.2.1⟩
      simp [hC, hf1, hf2, hf3, hg]
  -- Combine circulation conservation + Moon's identity!
  let xD : Fin n → Fin n → ℝ := fun u v => if D.adj u v = true then 1 else 0
  have hcons := tournament_circulation_conservation T hM.1 xD
    (fun u v hf => by
      dsimp [xD]; split_ifs with ha
      · rw [hM.2.1 u v ha] at hf; cases hf
      · rfl)
    (fun v => by
      have hL : ∑ u : Fin n, xD u v = (D.inDeg v : ℝ) := by
        simp only [xD, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      have hR : ∑ w : Fin n, xD v w = (D.outDeg v : ℝ) := by
        simp only [xD, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [hL, hR]; exact_mod_cast (hEul v).symm)
  have hcons' : (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (cyc3Count T u x : ℝ) else 0) =
      (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (transHypCount T u x : ℝ) else 0) +
      (arcCount D : ℝ) := by
    have hL : ∑ u : Fin n, ∑ x : Fin n, xD u x * (cyc3Count T u x : ℝ) =
        ∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (cyc3Count T u x : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by dsimp [xD]; split_ifs <;> ring
    have hR1 : ∑ u : Fin n, ∑ x : Fin n, xD u x * (transHypCount T u x : ℝ) =
        ∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (transHypCount T u x : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by dsimp [xD]; split_ifs <;> ring
    have hR2 : ∑ u : Fin n, ∑ x : Fin n, xD u x = (arcCount D : ℝ) := by
      rw [arcCount_eq_sum_ite]; push_cast; rfl
    linarith
  have hmoon := tournament_moon_three_cycle_identity T hM.1
  have hmoonR : 8 * (∑ u : Fin n, ∑ v ∈ T.outNbrs u, (cyc3Count T u v : ℝ)) +
      12 * tournamentScoreVar T = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    have hcast := congrArg (Int.cast (R := ℝ)) hmoon
    push_cast at hcast
    have hW : 3 * ∑ u : Fin n, (2 * (T.outDeg u : ℝ) - ((n : ℝ) - 1)) ^ 2 =
        12 * tournamentScoreVar T := by
      unfold tournamentScoreVar
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    linarith
  have hc3R : (∑ u : Fin n, ∑ x ∈ T.outNbrs u, (cyc3Count T u x : ℝ)) =
      3 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (cyc3Count T u x : ℝ) else 0) +
      3 * (dtmC000Count T D : ℝ) := by
    have h1 := congrArg (Nat.cast (R := ℝ)) hc3_exact
    push_cast at h1; exact h1
  have hHR : 2 * (∑ u : Fin n, ∑ x : Fin n, if D.adj u x = true then (transHypCount T u x : ℝ) else 0) =
      (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (arcCount D : ℝ) +
      2 * (outNbrNonadjSum D : ℝ) + 2 * (dtmU00Count T D : ℝ) := by
    have hcast : ∀ v : Fin n, ((D.outDeg v * (D.outDeg v - 1) : ℕ) : ℝ) =
        (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1) := fun v => by
      by_cases hv : D.outDeg v = 0
      · simp [hv]
      · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D.outDeg v), Nat.cast_one]
    have h1 := congrArg (Nat.cast (R := ℝ)) hH_eq
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl (fun v _ => hcast v)] at h1
    push_cast at h1
    have harc : ∑ v : Fin n, (D.outDeg v : ℝ) = (arcCount D : ℝ) := by
      rw [arcCount_eq_sum_outDeg36]; push_cast; rfl
    have hD_exp : ∑ v : Fin n, (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1) =
        (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (arcCount D : ℝ) := by
      rw [← harc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith
  linarith

/-- **Exact Unmarked Transitive Triple Identity `(1.2)` (`V54` Thm 2.1(3)):**
    For every Eulerian directed-triangle-marking `(T, D)` on `n > 0` vertices with `d = |A|/n`
    and `V_A = ∑_v (d_v - d)²`:
    `2 T_{000} = (n / 4) (4 d - (n - 1)) (4 d - (n - 3)) + 4 V_A + 4 M + 2 U_{00} + W_T`. -/
theorem eulerian_dtm_unmarked_transitive_identity {n : ℕ} (hn : 0 < n)
    (T D : OrientedDigraph n) (hM : IsTriangleFreeMarking T D) (hEul : D.IsEulerian) :
    let d : ℝ := (arcCount D : ℝ) / (n : ℝ)
    let VA : ℝ := ∑ v : Fin n, ((D.outDeg v : ℝ) - d) ^ 2
    2 * (dtmT000Count T D : ℝ) =
      ((n : ℝ) / 4) * (4 * d - ((n : ℝ) - 1)) * (4 * d - ((n : ℝ) - 3)) +
        4 * VA + 4 * (outNbrNonadjSum D : ℝ) + 2 * (dtmU00Count T D : ℝ) +
        tournamentScoreVar T := by
  intro d VA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnd : (n : ℝ) * d = (arcCount D : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have harc_sum : ∑ v : Fin n, (D.outDeg v : ℝ) = (arcCount D : ℝ) := by
    rw [arcCount_eq_sum_outDeg36]; push_cast; rfl
  have hVA_eq : VA = (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (n : ℝ) * d ^ 2 := by
    dsimp [VA]
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∀ v : Fin n, 2 * (D.outDeg v : ℝ) * d = 2 * d * (D.outDeg v : ℝ) from fun _ => by ring,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, harc_sum, ← hnd]
    ring
  -- Inclusion-exclusion on all ordered distinct triples `(x, y, z)` for `6 * (T_{000} + C_{000})`!
  let a : Fin n → Fin n → ℝ := fun u v =>
    if D.adj u v = true ∨ D.adj v u = true then 1 else 0
  have ha_symm : ∀ u v, a u v = a v u := fun u v => by
    dsimp [a]; by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v u = true <;> simp [h1, h2]
  have ha_diag : ∀ u, a u u = 0 := fun u => by simp [a, D.irrefl]
  have ha_row : ∀ u, ∑ v : Fin n, a u v = 2 * (D.outDeg u : ℝ) := fun u => by
    have hpt : ∀ v : Fin n, a u v = (if D.adj u v = true then 1 else 0) + (if D.adj v u = true then 1 else 0) :=
      fun v => by
        dsimp [a]
        by_cases h1 : D.adj u v = true
        · simp [h1, D.antisymm u v h1]
        · by_cases h2 : D.adj v u = true <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : (∑ v : Fin n, if D.adj u v = true then (1 : ℝ) else 0) = (D.outDeg u : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have h2 : (∑ v : Fin n, if D.adj v u = true then (1 : ℝ) else 0) = (D.inDeg u : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [h1, h2]
    have he : (D.outDeg u : ℝ) = (D.inDeg u : ℝ) := by exact_mod_cast hEul u
    linarith
  have hfree3 : ¬D.hasDirectedCycleLe 3 := fun ⟨k, hk1, hk3, u, hu⟩ =>
    triangleFreeMarking_not_hasDirectedCycleLe_four hM ⟨k, hk1, by omega, u, hu⟩
  -- Left side: `∑_{distinct x,y,z} (1 - a x y)(1 - a y z)(1 - a x z) = 6 (T_{000} + C_{000})`.
  let dist3 : Fin n → Fin n → Fin n → Prop := fun x y z => x ≠ y ∧ y ≠ z ∧ x ≠ z
  have hLHS : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        (if dist3 x y z then (1 - a x y) * (1 - a y z) * (1 - a x z) else 0) =
      6 * ((dtmT000Count T D : ℝ) + (dtmC000Count T D : ℝ)) := by
    let pT0 : Fin n → Fin n → Fin n → ℝ := fun u v w =>
      if T.adj u v = true ∧ T.adj v w = true ∧ T.adj u w = true ∧
        D.adj u v = false ∧ D.adj v w = false ∧ D.adj u w = false then 1 else 0
    let pC0 : Fin n → Fin n → Fin n → ℝ := fun u v w =>
      if T.adj u v = true ∧ T.adj v w = true ∧ T.adj w u = true ∧
        D.adj u v = false ∧ D.adj v w = false ∧ D.adj w u = false then 1 else 0
    have hpt : ∀ x y z : Fin n,
        (if dist3 x y z then (1 - a x y) * (1 - a y z) * (1 - a x z) else 0) =
        (pT0 x y z + pT0 x z y + pT0 y x z + pT0 y z x + pT0 z x y + pT0 z y x) +
        (pC0 x y z + pC0 z y x) := fun x y z => by
      by_cases hdist : dist3 x y z
      · simp only [hdist, ↓reduceIte, pT0, pC0]
        rcases hdist with ⟨hxy, hyz, hxz⟩
        have ha_eq0 : ∀ u v : Fin n, a u v = 0 ↔ D.adj u v = false ∧ D.adj v u = false := fun u v => by
          dsimp [a]
          by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v u = true <;> simp [h1, h2]
        have ha_eq1 : ∀ u v : Fin n, a u v ≠ 0 → a u v = 1 := fun u v h => by
          dsimp [a] at h ⊢
          by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v u = true <;> simp [h1, h2] at h ⊢
        by_cases hall0 : a x y = 0 ∧ a y z = 0 ∧ a x z = 0
        · rcases hall0 with ⟨h01, h02, h03⟩
          rw [h01, h02, h03]
          obtain ⟨dxy, dyx⟩ := (ha_eq0 x y).mp h01
          obtain ⟨dyz, dzy⟩ := (ha_eq0 y z).mp h02
          obtain ⟨dxz, dzx⟩ := (ha_eq0 x z).mp h03
          rcases hM.1 x y hxy with t1 | t1 <;>
          rcases hM.1 y z hyz with t2 | t2 <;>
          rcases hM.1 x z hxz with t3 | t3
          all_goals
            have s1 := T.antisymm _ _ t1
            have s2 := T.antisymm _ _ t2
            have s3 := T.antisymm _ _ t3
            simp [t1, t2, t3, s1, s2, s3, dxy, dyx, dyz, dzy, dxz, dzx]
        · have hlhs0 : (1 - a x y) * (1 - a y z) * (1 - a x z) = 0 := by
            by_cases h1 : a x y = 0
            · by_cases h2 : a y z = 0
              · have h3 : a x z = 1 := ha_eq1 x z fun h => hall0 ⟨h1, h2, h⟩
                rw [h3]; ring
              · rw [ha_eq1 y z h2]; ring
            · rw [ha_eq1 x y h1]; ring
          have hsome : D.adj x y = true ∨ D.adj y x = true ∨
              D.adj y z = true ∨ D.adj z y = true ∨
              D.adj x z = true ∨ D.adj z x = true := by
            by_contra hnone; push Not at hnone
            rcases hnone with ⟨f1, f2, f3, f4, f5, f6⟩
            exact hall0 ⟨(ha_eq0 x y).mpr ⟨Bool.eq_false_iff.mpr f1, Bool.eq_false_iff.mpr f2⟩,
              (ha_eq0 y z).mpr ⟨Bool.eq_false_iff.mpr f3, Bool.eq_false_iff.mpr f4⟩,
              (ha_eq0 x z).mpr ⟨Bool.eq_false_iff.mpr f5, Bool.eq_false_iff.mpr f6⟩⟩
          rw [hlhs0]
          rcases hsome with h | h | h | h | h | h <;>
            (have hT' := T.antisymm _ _ (hM.2.1 _ _ h); simp [h, hT'])
      · simp only [hdist, ↓reduceIte, pT0, pC0]
        have hbad : x = y ∨ y = z ∨ x = z := by
          dsimp [dist3] at hdist; tauto
        rcases hbad with rfl | rfl | rfl <;> simp [T.irrefl]
    simp_rw [hpt, Finset.sum_add_distrib]
    have htr1 : ∑ u, ∑ v, ∑ w, pT0 u w v = ∑ u, ∑ v, ∑ w, pT0 u v w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr2 : ∑ u, ∑ v, ∑ w, pT0 v u w = ∑ u, ∑ v, ∑ w, pT0 u v w := Finset.sum_comm
    have htr3 : ∑ u, ∑ v, ∑ w, pT0 v w u = ∑ u, ∑ v, ∑ w, pT0 u v w := by
      calc ∑ u, ∑ v, ∑ w, pT0 v w u = ∑ v, ∑ u, ∑ w, pT0 v w u := Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, pT0 v w u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr4 : ∑ u, ∑ v, ∑ w, pT0 w u v = ∑ u, ∑ v, ∑ w, pT0 u v w := by
      calc ∑ u, ∑ v, ∑ w, pT0 w u v = ∑ u, ∑ w, ∑ v, pT0 w u v :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pT0 w u v := Finset.sum_comm
    have htr5 : ∑ u, ∑ v, ∑ w, pT0 w v u = ∑ u, ∑ v, ∑ w, pT0 u v w := by
      calc ∑ u, ∑ v, ∑ w, pT0 w v u = ∑ u, ∑ w, ∑ v, pT0 w v u :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pT0 w v u := Finset.sum_comm
        _ = ∑ w, ∑ v, ∑ u, pT0 w v u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hcy1 : ∑ u, ∑ v, ∑ w, pC0 w v u = ∑ u, ∑ v, ∑ w, pC0 u v w := by
      calc ∑ u, ∑ v, ∑ w, pC0 w v u = ∑ u, ∑ w, ∑ v, pC0 w v u :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pC0 w v u := Finset.sum_comm
        _ = ∑ w, ∑ v, ∑ u, pC0 w v u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hT0_eq : ∑ u, ∑ v, ∑ w, pT0 u v w = (dtmT000Count T D : ℝ) := by
      unfold dtmT000Count; rw [Finset.card_filter, Fintype.sum_prod_type]
      push_cast; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
    have hC0_eq : ∑ u, ∑ v, ∑ w, pC0 u v w = 3 * (dtmC000Count T D : ℝ) := by
      let m0 : Fin n → Fin n → Fin n → ℝ := fun u x y =>
        if u.val < x.val ∧ u.val < y.val ∧ T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
          D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false then 1 else 0
      have hm0 : (dtmC000Count T D : ℝ) = ∑ u, ∑ x, ∑ y, m0 u x y := by
        unfold dtmC000Count; rw [Finset.card_filter, Fintype.sum_prod_type]
        push_cast; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type]
      have hr1 : ∑ u, ∑ x, ∑ y, m0 u x y = ∑ u, ∑ x, ∑ y, m0 x y u := by
        calc ∑ u, ∑ x, ∑ y, m0 u x y = ∑ u, ∑ y, ∑ x, m0 u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y, ∑ u, ∑ x, m0 u x y := Finset.sum_comm
      have hr2 : ∑ u, ∑ x, ∑ y, m0 u x y = ∑ u, ∑ x, ∑ y, m0 y u x := by
        calc ∑ u, ∑ x, ∑ y, m0 u x y = ∑ x, ∑ u, ∑ y, m0 u x y := Finset.sum_comm
          _ = ∑ x, ∑ y, ∑ u, m0 u x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have h3m : 3 * (dtmC000Count T D : ℝ) = ∑ u, ∑ x, ∑ y, (m0 u x y + m0 x y u + m0 y u x) := by
        rw [hm0]; simp_rw [Finset.sum_add_distrib]; rw [← hr1, ← hr2]; ring
      rw [h3m]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hC : T.adj u x = true ∧ T.adj x y = true ∧ T.adj y u = true ∧
          D.adj u x = false ∧ D.adj x y = false ∧ D.adj y u = false
      · rcases hC with ⟨h1, h2, h3, d1, d2, d3⟩
        have hne1 : u.val ≠ x.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h1; cases h1)
        have hne2 : x.val ≠ y.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h2; cases h2)
        have hne3 : y.val ≠ u.val := Fin.val_ne_of_ne (by rintro rfl; rw [T.irrefl] at h3; cases h3)
        have hg : pC0 u x y = 1 := by
          dsimp only [pC0]; split_ifs with h
          · rfl
          · exact absurd ⟨h1, h2, h3, d1, d2, d3⟩ h
        have h1m : m0 u x y = if u.val < x.val ∧ u.val < y.val then 1 else 0 := by
          dsimp only [m0]; split_ifs <;> first | rfl | exfalso; tauto
        have h2m : m0 x y u = if x.val < y.val ∧ x.val < u.val then 1 else 0 := by
          dsimp only [m0]; split_ifs <;> first | rfl | exfalso; tauto
        have h3m : m0 y u x = if y.val < u.val ∧ y.val < x.val then 1 else 0 := by
          dsimp only [m0]; split_ifs <;> first | rfl | exfalso; tauto
        rw [hg, h1m, h2m, h3m]
        split_ifs <;> first | omega | norm_num
      · have hg : pC0 u x y = 0 := by
          dsimp only [pC0]; simp only [hC, ↓reduceIte]
        have h1m : m0 u x y = 0 := by
          dsimp only [m0]; split_ifs with h
          · exact absurd h.2.2 hC
          · rfl
        have h2m : m0 x y u = 0 := by
          dsimp only [m0]; split_ifs with h
          · exact absurd ⟨h.2.2.2.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩ hC
          · rfl
        have h3m : m0 y u x = 0 := by
          dsimp only [m0]; split_ifs with h
          · exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1⟩ hC
          · rfl
        rw [hg, h1m, h2m, h3m]; norm_num
    rw [htr1, htr2, htr3, htr4, htr5, hcy1, hT0_eq, hC0_eq]; ring
  -- Expand `(1 - a x y)(1 - a y z)(1 - a x z)` on `dist3 x y z` into four exact sums!
  have hS0 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if dist3 x y z then (1 : ℝ) else 0) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hnat : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if dist3 x y z then 1 else 0) =
        n * (n - 1) * (n - 2) := by
      calc ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if dist3 x y z then 1 else 0)
          = ∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, ∑ z ∈ (Finset.univ.erase x).erase y, (1 : ℕ) :=
            Finset.sum_congr rfl fun x _ => by
              calc ∑ y : Fin n, ∑ z : Fin n, (if dist3 x y z then 1 else 0)
                  = ∑ y : Fin n, if y ∈ Finset.univ.erase x then
                      ∑ z : Fin n, if z ∈ (Finset.univ.erase x).erase y then 1 else 0 else 0 :=
                        Finset.sum_congr rfl fun y _ => by
                          by_cases hy : y = x
                          · subst hy; simp [dist3]
                          · have hmem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩
                            simp only [hmem, ↓reduceIte]
                            refine Finset.sum_congr rfl fun z _ => ?_
                            have hiff : dist3 x y z ↔ z ∈ (Finset.univ.erase x).erase y := by
                              simp only [dist3, Finset.mem_erase, Finset.mem_univ, and_true]
                              exact ⟨fun ⟨_, hyz, hxz⟩ => ⟨hyz.symm, hxz.symm⟩,
                                fun ⟨hzy, hzx⟩ => ⟨Ne.symm hy, hzy.symm, hzx.symm⟩⟩
                            simp only [hiff]
                _ = _ := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                      refine Finset.sum_congr rfl fun y _ => ?_
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ _x : Fin n, (n - 1) * (n - 2) := Finset.sum_congr rfl fun x _ => by
              calc ∑ y ∈ Finset.univ.erase x, ∑ _z ∈ (Finset.univ.erase x).erase y, (1 : ℕ)
                  = ∑ y ∈ Finset.univ.erase x, ((Finset.univ.erase x).erase y).card :=
                      Finset.sum_congr rfl fun _ _ => by simp
                _ = ∑ _y ∈ Finset.univ.erase x, (n - 2) :=
                      Finset.sum_congr rfl fun y hy => by
                        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
                          Finset.card_fin]; omega
                _ = (n - 1) * (n - 2) := by
                      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
                        Finset.card_fin]
        _ = n * (n - 1) * (n - 2) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_assoc]
    by_cases hn1 : n = 1
    · subst hn1; simp [dist3]
    · have hn2 : 2 ≤ n := by omega
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn2, Nat.cast_one, Nat.cast_ofNat] at hcast
      exact hcast
  have hS1 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if dist3 x y z then a x y else 0) =
      2 * (arcCount D : ℝ) * ((n : ℝ) - 2) := by
    have h1 : ∀ x y : Fin n, ∑ z : Fin n, (if dist3 x y z then a x y else 0) =
        a x y * ((n : ℝ) - 2) := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp [dist3, ha_diag]
      · have hfilt : ∑ z : Fin n, (if dist3 x y z then a x y else 0) =
            ∑ _z ∈ (Finset.univ.erase x).erase y, a x y := by
          calc _ = ∑ z : Fin n, if z ∈ (Finset.univ.erase x).erase y then a x y else 0 :=
                Finset.sum_congr rfl fun z _ => by
                  by_cases hz1 : z = y <;> by_cases hz2 : z = x <;>
                    simp [dist3, hxy, Ne.symm hxy, hz1, hz2, Ne.symm]
            _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hn2 : 2 ≤ n := by
          have : ({x, y} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hxy, Finset.card_fin] at this; exact this
        rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
    simp_rw [h1, ← Finset.sum_mul, ha_row, ← Finset.mul_sum, harc_sum]
  have hS2 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if dist3 x y z then a x y * a y z else 0) =
      4 * (∑ y : Fin n, (D.outDeg y : ℝ) ^ 2) - 2 * (arcCount D : ℝ) := by
    have hpt : ∀ x y z : Fin n,
        (if dist3 x y z then a x y * a y z else 0) =
        a x y * a y z - (if x = z then (a x y) ^ 2 else 0) := fun x y z => by
      by_cases hxz : x = z
      · subst hxz; simp [dist3, ha_symm y x, sq]
      · by_cases hxy : x = y
        · subst hxy; simp [dist3, ha_diag, hxz]
        · by_cases hyz : y = z
          · subst hyz; simp [dist3, ha_diag, hxz]
          · simp [dist3, hxy, hyz, hxz]
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hA : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, a x y * a y z =
        4 * ∑ y : Fin n, (D.outDeg y : ℝ) ^ 2 := by
      rw [Finset.sum_comm]
      calc ∑ y : Fin n, ∑ x : Fin n, ∑ z : Fin n, a x y * a y z
          = ∑ y : Fin n, (∑ x : Fin n, a y x) * (∑ z : Fin n, a y z) :=
              Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
                rw [ha_symm x y, ← Finset.mul_sum]
        _ = ∑ y : Fin n, (2 * (D.outDeg y : ℝ)) * (2 * (D.outDeg y : ℝ)) :=
              Finset.sum_congr rfl fun y _ => by rw [ha_row y]
        _ = 4 * ∑ y : Fin n, (D.outDeg y : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have hB : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if x = z then (a x y) ^ 2 else 0) =
        2 * (arcCount D : ℝ) := by
      have ha_sq : ∀ x y, (a x y) ^ 2 = a x y := fun x y => by
        dsimp [a]; split_ifs <;> ring
      simp_rw [ha_sq]
      calc ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if x = z then a x y else 0)
          = ∑ x : Fin n, ∑ y : Fin n, a x y :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = 2 * (arcCount D : ℝ) := by simp_rw [ha_row, ← Finset.mul_sum, harc_sum]
    linarith
  have hS3 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        (if dist3 x y z then a x y * a y z * a x z else 0) =
      3 * ((∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (arcCount D : ℝ)) - 6 * (outNbrNonadjSum D : ℝ) := by
    let pT1 : Fin n → Fin n → Fin n → ℝ := fun u v w =>
      if D.adj u v = true ∧ D.adj v w = true ∧ D.adj u w = true then 1 else 0
    have hpt : ∀ x y z : Fin n,
        (if dist3 x y z then a x y * a y z * a x z else 0) =
        pT1 x y z + pT1 x z y + pT1 y x z + pT1 y z x + pT1 z x y + pT1 z y x := fun x y z => by
      by_cases hdist : dist3 x y z
      · simp only [hdist, ↓reduceIte, pT1]
        rcases hdist with ⟨hxy, hyz, hxz⟩
        have ha_eq1 : ∀ u v : Fin n, a u v = 1 ↔ D.adj u v = true ∨ D.adj v u = true := fun u v => by
          dsimp [a]
          by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v u = true <;> simp [h1, h2]
        have ha_eq0 : ∀ u v : Fin n, a u v ≠ 1 → a u v = 0 ∧ D.adj u v = false ∧ D.adj v u = false :=
          fun u v h => by
            dsimp [a] at h ⊢
            by_cases h1 : D.adj u v = true <;> by_cases h2 : D.adj v u = true <;> simp [h1, h2] at h ⊢
        by_cases hall1 : a x y = 1 ∧ a y z = 1 ∧ a x z = 1
        · rcases hall1 with ⟨h1, h2, h3⟩
          rw [h1, h2, h3]
          rcases (ha_eq1 x y).mp h1 with e1 | e1 <;>
          rcases (ha_eq1 y z).mp h2 with e2 | e2 <;>
          rcases (ha_eq1 x z).mp h3 with e3 | e3
          all_goals
            have s1 := D.antisymm _ _ e1
            have s2 := D.antisymm _ _ e2
            have s3 := D.antisymm _ _ e3
            first
            | (exfalso; exact hfree3 ⟨3, by omega, by omega, x, y, e1, z, e2, x, e3, rfl⟩)
            | (exfalso; exact hfree3 ⟨3, by omega, by omega, x, z, e3, y, e2, x, e1, rfl⟩)
            | simp [e1, e2, e3, s1, s2, s3]
        · by_cases h1 : a x y = 1
          · by_cases h2 : a y z = 1
            · obtain ⟨hz, f1, f2⟩ := ha_eq0 x z fun h3 => hall1 ⟨h1, h2, h3⟩
              simp [hz, f1, f2]
            · obtain ⟨hz, f1, f2⟩ := ha_eq0 y z h2
              simp [hz, f1, f2]
          · obtain ⟨hz, f1, f2⟩ := ha_eq0 x y h1
            simp [hz, f1, f2]
      · simp only [hdist, ↓reduceIte, pT1]
        have hbad : x = y ∨ y = z ∨ x = z := by dsimp [dist3] at hdist; tauto
        rcases hbad with rfl | rfl | rfl <;> simp [D.irrefl]
    simp_rw [hpt, Finset.sum_add_distrib]
    have htr1 : ∑ u, ∑ v, ∑ w, pT1 u w v = ∑ u, ∑ v, ∑ w, pT1 u v w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr2 : ∑ u, ∑ v, ∑ w, pT1 v u w = ∑ u, ∑ v, ∑ w, pT1 u v w := Finset.sum_comm
    have htr3 : ∑ u, ∑ v, ∑ w, pT1 v w u = ∑ u, ∑ v, ∑ w, pT1 u v w := by
      calc ∑ u, ∑ v, ∑ w, pT1 v w u = ∑ v, ∑ u, ∑ w, pT1 v w u := Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, pT1 v w u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr4 : ∑ u, ∑ v, ∑ w, pT1 w u v = ∑ u, ∑ v, ∑ w, pT1 u v w := by
      calc ∑ u, ∑ v, ∑ w, pT1 w u v = ∑ u, ∑ w, ∑ v, pT1 w u v :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pT1 w u v := Finset.sum_comm
    have htr5 : ∑ u, ∑ v, ∑ w, pT1 w v u = ∑ u, ∑ v, ∑ w, pT1 u v w := by
      calc ∑ u, ∑ v, ∑ w, pT1 w v u = ∑ u, ∑ w, ∑ v, pT1 w v u :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, pT1 w v u := Finset.sum_comm
        _ = ∑ w, ∑ v, ∑ u, pT1 w v u := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htri := transTriCount36_eq D
    have htriR : 2 * (outNbrNonadjSum D : ℝ) + 2 * (∑ u, ∑ v, ∑ w, pT1 u v w) =
        (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (arcCount D : ℝ) := by
      have hcast : ∀ v : Fin n, ((D.outDeg v * (D.outDeg v - 1) : ℕ) : ℝ) =
          (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1) := fun v => by
        by_cases hv : D.outDeg v = 0
        · simp [hv]
        · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D.outDeg v), Nat.cast_one]
      have h1 := congrArg (Nat.cast (R := ℝ)) htri
      rw [Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl (fun v _ => hcast v)] at h1
      push_cast at h1
      have hD_exp : ∑ v : Fin n, (D.outDeg v : ℝ) * ((D.outDeg v : ℝ) - 1) =
          (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - (arcCount D : ℝ) := by
        rw [← harc_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      have hp1 : (∑ u : Fin n, ∑ y : Fin n, ∑ x : Fin n,
          if D.adj u y = true ∧ D.adj y x = true ∧ D.adj u x = true then (1 : ℝ) else 0) =
          ∑ u, ∑ v, ∑ w, pT1 u v w := rfl
      linarith
    rw [htr1, htr2, htr3, htr4, htr5]; linarith
  -- Symmetry of the 3 linear and 3 quadratic terms in `(1 - a x y)(1 - a y z)(1 - a x z)`.
  have hExp : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        (if dist3 x y z then (1 - a x y) * (1 - a y z) * (1 - a x z) else 0) =
      (∑ x, ∑ y, ∑ z, if dist3 x y z then (1 : ℝ) else 0) -
      3 * (∑ x, ∑ y, ∑ z, if dist3 x y z then a x y else 0) +
      3 * (∑ x, ∑ y, ∑ z, if dist3 x y z then a x y * a y z else 0) -
      (∑ x, ∑ y, ∑ z, if dist3 x y z then a x y * a y z * a x z else 0) := by
    have hpt : ∀ x y z : Fin n,
        (if dist3 x y z then (1 - a x y) * (1 - a y z) * (1 - a x z) else 0) =
        (if dist3 x y z then (1 : ℝ) else 0) -
        (if dist3 x y z then a x y else 0) -
        (if dist3 x y z then a y z else 0) -
        (if dist3 x y z then a x z else 0) +
        (if dist3 x y z then a x y * a y z else 0) +
        (if dist3 x y z then a y z * a x z else 0) +
        (if dist3 x y z then a x y * a x z else 0) -
        (if dist3 x y z then a x y * a y z * a x z else 0) := fun x y z => by
      split_ifs <;> ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hl2 : ∑ x, ∑ y, ∑ z, (if dist3 x y z then a y z else 0) =
        ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x y else 0) := by
      calc ∑ x, ∑ y, ∑ z, (if dist3 x y z then a y z else 0)
          = ∑ y, ∑ x, ∑ z, (if dist3 x y z then a y z else 0) := Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ x, (if dist3 x y z then a y z else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ x, (if dist3 y z x then a y z else 0) :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun x _ => by
                  have : dist3 x y z ↔ dist3 y z x := by
                    simp only [dist3]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3.symm, h1.symm⟩,
                      fun ⟨h1, h2, h3⟩ => ⟨h3.symm, h1, h2.symm⟩⟩
                  simp [this]
    have hl3 : ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x z else 0) =
        ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x y else 0) := by
      calc ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x z else 0)
          = ∑ x, ∑ z, ∑ y, (if dist3 x y z then a x z else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x, ∑ z, ∑ y, (if dist3 x z y then a x z else 0) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun y _ => by
                  have : dist3 x y z ↔ dist3 x z y := by
                    simp only [dist3]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩,
                      fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩⟩
                  simp [this]
    have hq2 : ∑ x, ∑ y, ∑ z, (if dist3 x y z then a y z * a x z else 0) =
        ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x y * a y z else 0) := by
      calc ∑ x, ∑ y, ∑ z, (if dist3 x y z then a y z * a x z else 0)
          = ∑ y, ∑ x, ∑ z, (if dist3 x y z then a y z * a x z else 0) := Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ x, (if dist3 x y z then a y z * a x z else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ x, (if dist3 y z x then a y z * a z x else 0) :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun x _ => by
                  have : dist3 x y z ↔ dist3 y z x := by
                    simp only [dist3]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3.symm, h1.symm⟩,
                      fun ⟨h1, h2, h3⟩ => ⟨h3.symm, h1, h2.symm⟩⟩
                  simp [this, ha_symm x z]
    have hq3 : ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x y * a x z else 0) =
        ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x y * a y z else 0) := by
      calc ∑ x, ∑ y, ∑ z, (if dist3 x y z then a x y * a x z else 0)
          = ∑ y, ∑ x, ∑ z, (if dist3 x y z then a x y * a x z else 0) := Finset.sum_comm
        _ = ∑ y, ∑ x, ∑ z, (if dist3 y x z then a y x * a x z else 0) :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun z _ => by
                  have : dist3 x y z ↔ dist3 y x z := by
                    simp only [dist3]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩,
                      fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
                  simp [this, ha_symm x y]
    rw [hl2, hl3, hq2, hq3]; ring
  have hD1 := eulerian_dtm_exact_complement_conservation T D hM hEul
  rw [hLHS, hS0, hS1, hS2, hS3] at hExp
  have hDsq : ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2 = VA + (n : ℝ) * d ^ 2 := by linarith [hVA_eq]
  rw [hDsq, ← hnd] at hExp hD1
  linarith

/-- **Support-`QFree(4)` Circulation Polytope Blowup Identity (`V54` Thm 5.1):**
    Given ANY finite template `R ∈ QFree(4)` on `K` vertices, any rational circulation
    `W : Fin K → Fin K → ℚ` supported on `R` with `0 ≤ W i j ≤ 1`, and any modulus
    `Q = 4 * a + 1` clearing all denominators of `W` (`Q * W i j ∈ ℕ`), replacing each
    vertex of `R` by `circulantBlock Q a` and each arc `(i, j)` of `R` by a
    `(Q * W i j)`-regular circulant bipartite join produces an unweighted Eulerian
    `QFree(4)` digraph `D_Q` on `N = K * Q` vertices obeying the exact identity
    `4 |A(D_Q)| - N(N - 1) = Q² (4 ∑ W_{ij} - K(K - 1))`. -/
theorem support_qfree4_circulation_blowup_identity {K a : ℕ}
    (R : OrientedDigraph K) (hR : ¬R.hasDirectedCycleLe 4)
    (W : Fin K → Fin K → ℚ)
    (_hW_nn : ∀ i j, 0 ≤ W i j) (hW_le : ∀ i j, W i j ≤ 1)
    (hW_supp : ∀ i j, R.adj i j = false → W i j = 0)
    (hW_circ : ∀ i, ∑ j : Fin K, W i j = ∑ j : Fin K, W j i)
    (p : Fin K → Fin K → ℕ)
    (hp_eq : ∀ i j, (p i j : ℚ) = ((4 * a + 1 : ℕ) : ℚ) * W i j) :
    let Q : ℕ := 4 * a + 1
    let N : ℕ := K * Q
    ∃ D : OrientedDigraph N,
      ¬D.hasDirectedCycleLe 4 ∧ D.IsEulerian ∧
      4 * (arcCount D : ℚ) - (N : ℚ) * ((N : ℚ) - 1) =
        (Q : ℚ) ^ 2 * (4 * (∑ i : Fin K, ∑ j : Fin K, W i j) - (K : ℚ) * ((K : ℚ) - 1)) := by
  intro Q N
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have hQa : 4 * a < Q := by dsimp [Q]; omega
  have hp_le : ∀ i j, p i j ≤ Q := fun i j => by
    have h1 : (p i j : ℚ) ≤ (Q : ℚ) := by
      rw [hp_eq i j]
      have := mul_le_mul_of_nonneg_left (hW_le i j) (Nat.cast_nonneg (α := ℚ) Q)
      dsimp [Q] at this ⊢; simpa using this
    exact_mod_cast h1
  have hp_supp : ∀ i j, R.adj i j = false → p i j = 0 := fun i j hf => by
    have h1 : (p i j : ℚ) = 0 := by rw [hp_eq i j, hW_supp i j hf, mul_zero]
    exact_mod_cast h1
  have hp_circ : ∀ i, ∑ j : Fin K, p i j = ∑ j : Fin K, p j i := fun i => by
    have h1 : ((∑ j : Fin K, p i j : ℕ) : ℚ) = ((∑ j : Fin K, p j i : ℕ) : ℚ) := by
      push_cast; simp_rw [hp_eq, ← Finset.mul_sum, hW_circ i]
    exact_mod_cast h1
  let e : Fin N ≃ Fin K × Fin Q := finProdFinEquiv.symm
  let cStep : Fin Q → Fin Q → ℕ := fun x y => (y.val + Q - x.val) % Q
  have hcStep_self : ∀ x : Fin Q, cStep x x = 0 := fun x => by
    dsimp [cStep]; rw [show x.val + Q - x.val = Q by omega, Nat.mod_self]
  have hcStep_symm : ∀ x y : Fin Q, x ≠ y → cStep x y + cStep y x = Q := fun x y hne => by
    have hne' : x.val ≠ y.val := Fin.val_ne_of_ne hne
    have hx := x.isLt; have hy := y.isLt
    dsimp [cStep]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rw [show y.val + Q - x.val = (y.val - x.val) + Q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega),
        show x.val + Q - y.val = (x.val - y.val) + Q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hcStep_card_out : ∀ (x : Fin Q) (m : ℕ), m ≤ Q →
      (Finset.univ.filter fun y : Fin Q => cStep x y < m).card = m := fun x m hm => by
    have hbij : (Finset.univ.filter fun y : Fin Q => cStep x y < m).card = (Finset.univ : Finset (Fin m)).card :=
      Finset.card_bij (fun y hy => ⟨cStep x y, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun y1 hy1 y2 hy2 heq => by
          have hs : cStep x y1 = cStep x y2 := congrArg Fin.val heq
          have hy1lt := y1.isLt; have hy2lt := y2.isLt; have hxlt := x.isLt
          dsimp [cStep] at hs
          have h1 : (x.val + ((y1.val + Q - x.val) % Q)) % Q = y1.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show x.val + (y1.val + Q - x.val) = y1.val + Q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hy1lt]
          have h2 : (x.val + ((y2.val + Q - x.val) % Q)) % Q = y2.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show x.val + (y2.val + Q - x.val) = y2.val + Q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hy2lt]
          exact Fin.ext (h1.symm.trans (by rw [hs]; exact h2)))
        (fun k _ => by
          let y : Fin Q := ⟨(x.val + k.val) % Q, Nat.mod_lt _ hQ_pos⟩
          have hcy : cStep x y = k.val := by
            dsimp [cStep, y]
            have hx := x.isLt
            have hk : k.val < Q := lt_of_lt_of_le k.isLt hm
            by_cases hlt : x.val + k.val < Q
            · rw [Nat.mod_eq_of_lt hlt, show x.val + k.val + Q - x.val = k.val + Q by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have hinner : (x.val + k.val - Q) % Q = x.val + k.val - Q := Nat.mod_eq_of_lt (by omega)
              rw [show x.val + k.val = (x.val + k.val - Q) + Q by omega, Nat.add_mod_right,
                hinner, show x.val + k.val - Q + Q - x.val = k.val by omega,
                Nat.mod_eq_of_lt hk]
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcy]; exact k.isLt⟩,
            Fin.ext (by dsimp; exact hcy)⟩)
    rw [hbij, Finset.card_fin]
  have hcStep_card_in : ∀ (y : Fin Q) (m : ℕ), m ≤ Q →
      (Finset.univ.filter fun x : Fin Q => cStep x y < m).card = m := fun y m hm => by
    have hbij : (Finset.univ.filter fun x : Fin Q => cStep x y < m).card = (Finset.univ : Finset (Fin m)).card :=
      Finset.card_bij (fun x hx => ⟨cStep x y, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x1 hx1 x2 hx2 heq => by
          have hs : cStep x1 y = cStep x2 y := congrArg Fin.val heq
          by_cases h1 : x1 = y
          · subst h1; rw [hcStep_self] at hs
            by_cases h2 : x2 = x1
            · exact h2.symm
            · have := hcStep_symm x2 x1 h2
              have hlt : cStep x1 x2 < Q := Nat.mod_lt _ hQ_pos; omega
          · by_cases h2 : x2 = y
            · subst h2; rw [hcStep_self] at hs
              have := hcStep_symm x1 x2 h1
              have hlt : cStep x2 x1 < Q := Nat.mod_lt _ hQ_pos; omega
            · have hs1 := hcStep_symm x1 y h1
              have hs2 := hcStep_symm x2 y h2
              have hrev : cStep y x1 = cStep y x2 := by omega
              have hx1lt := x1.isLt; have hx2lt := x2.isLt; have hylt := y.isLt
              dsimp [cStep] at hrev
              have h1' : (y.val + ((x1.val + Q - y.val) % Q)) % Q = x1.val := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show y.val + (x1.val + Q - y.val) = x1.val + Q by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hx1lt]
              have h2' : (y.val + ((x2.val + Q - y.val) % Q)) % Q = x2.val := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show y.val + (x2.val + Q - y.val) = x2.val + Q by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hx2lt]
              exact Fin.ext (h1'.symm.trans (by rw [hrev]; exact h2')))
        (fun k _ => by
          let x : Fin Q := ⟨(y.val + Q - k.val) % Q, Nat.mod_lt _ hQ_pos⟩
          have hcx : cStep x y = k.val := by
            dsimp [cStep, x]
            have hy := y.isLt
            have hk : k.val < Q := lt_of_lt_of_le k.isLt hm
            by_cases hle : k.val ≤ y.val
            · have hinner : (y.val - k.val) % Q = y.val - k.val := Nat.mod_eq_of_lt (by omega)
              rw [show y.val + Q - k.val = (y.val - k.val) + Q by omega, Nat.add_mod_right,
                hinner, show y.val + Q - (y.val - k.val) = k.val + Q by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have hinner : (y.val + Q - k.val) % Q = y.val + Q - k.val := Nat.mod_eq_of_lt (by omega)
              rw [hinner, show y.val + Q - (y.val + Q - k.val) = k.val by omega,
                Nat.mod_eq_of_lt hk]
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcx]; exact k.isLt⟩,
            Fin.ext (by dsimp; exact hcx)⟩)
    rw [hbij, Finset.card_fin]
  let D : OrientedDigraph N :=
    { adj := fun u v =>
        if (e u).1 = (e v).1 then
          decide (1 ≤ cStep (e u).2 (e v).2 ∧ cStep (e u).2 (e v).2 ≤ a)
        else
          decide (R.adj (e u).1 (e v).1 = true ∧ cStep (e u).2 (e v).2 < p (e u).1 (e v).1)
      irrefl := fun u => by simp [hcStep_self]
      antisymm := fun u v huv => by
        by_cases heq : (e u).1 = (e v).1
        · simp only [heq, ↓reduceIte, decide_eq_true_eq] at huv
          simp only [heq.symm, ↓reduceIte, decide_eq_false_iff_not]
          have hne : (e u).2 ≠ (e v).2 := by
            rintro h; rw [h, hcStep_self] at huv; omega
          have hsum := hcStep_symm (e u).2 (e v).2 hne
          omega
        · have hne' : (e v).1 ≠ (e u).1 := Ne.symm heq
          simp only [heq, ↓reduceIte, decide_eq_true_eq] at huv
          simp only [hne', ↓reduceIte, decide_eq_false_iff_not]
          intro hrev; rw [R.antisymm _ _ huv.1] at hrev; cases hrev.1 }
  have hD_free : ¬D.hasDirectedCycleLe 4 := by
    have hdich : ∀ (t : ℕ) (u v : Fin N), D.hasWalk t u v →
        ((e u).1 = (e v).1 ∧
          ∃ r : ℕ, t ≤ r ∧ r ≤ t * a ∧ (e v).2.val = ((e u).2.val + r) % Q) ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧ R.hasWalk r (e u).1 (e v).1) := by
      intro t
      induction t with
      | zero =>
          intro u v h; change u = v at h; subst h
          exact Or.inl ⟨rfl, 0, le_rfl, by simp, (Nat.mod_eq_of_lt (e u).2.isLt).symm⟩
      | succ t ih =>
          intro u v ⟨w, huw, hwv⟩
          have ih' := ih w v hwv
          by_cases heq : (e u).1 = (e w).1
          · have hst : 1 ≤ cStep (e u).2 (e w).2 ∧ cStep (e u).2 (e w).2 ≤ a := by
              simpa [D, heq] using huw
            have hw_eq : (e w).2.val = ((e u).2.val + cStep (e u).2 (e w).2) % Q := by
              dsimp [cStep]
              have h1 := (e u).2.isLt; have h2 := (e w).2.isLt
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show (e u).2.val + ((e w).2.val + Q - (e u).2.val) = (e w).2.val + Q by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt h2]
            rcases ih' with ⟨heq2, r, hr1, hr2, hv_eq⟩ | ⟨r, hr1, hr2, hwalk⟩
            · refine Or.inl ⟨heq.trans heq2, cStep (e u).2 (e w).2 + r, by omega, by nlinarith, ?_⟩
              rw [hv_eq, hw_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            · exact Or.inr ⟨r, hr1, by omega, heq ▸ hwalk⟩
          · have hRuw : R.adj (e u).1 (e w).1 = true := by
              have h' : R.adj (e u).1 (e w).1 = true ∧ cStep (e u).2 (e w).2 < p (e u).1 (e w).1 := by
                simpa [D, heq] using huw
              exact h'.1
            rcases ih' with ⟨heq2, _⟩ | ⟨r, hr1, hr2, hwalk⟩
            · exact Or.inr ⟨1, le_rfl, by omega, (e v).1, heq2 ▸ hRuw, rfl⟩
            · exact Or.inr ⟨r + 1, by omega, by omega, (e w).1, hRuw, hwalk⟩
    rintro ⟨t, ht1, ht4, u, hu⟩
    rcases hdich t u u hu with ⟨_, r, hr1, hr2, hmod⟩ | ⟨r, hr1, hr2, hwalk⟩
    · have hrb : r < Q := by nlinarith
      have hx := (e u).2.isLt
      by_cases hlt : (e u).2.val + r < Q
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [show (e u).2.val + r = ((e u).2.val + r - Q) + Q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exact hR ⟨r, hr1, by omega, (e u).1, hwalk⟩
  have hD_out : ∀ u : Fin N, D.outDeg u = a + ∑ j : Fin K, p (e u).1 j := fun u => by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    rw [Finset.card_filter, ← Equiv.sum_comp e.symm (fun v => if D.adj u v = true then 1 else 0)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ j : Fin K,
        (∑ y : Fin Q, if D.adj u (e.symm (j, y)) = true then 1 else 0) =
        (if j = (e u).1 then a else p (e u).1 j) := fun j => by
      by_cases hj : j = (e u).1
      · subst hj
        simp only [D, Equiv.apply_symm_apply, ↓reduceIte, decide_eq_true_eq]
        have h1 : (∑ y : Fin Q, if 1 ≤ cStep (e u).2 y ∧ cStep (e u).2 y ≤ a then 1 else 0) +
            (∑ y : Fin Q, if cStep (e u).2 y = 0 then 1 else 0) =
            ∑ y : Fin Q, if cStep (e u).2 y < a + 1 then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by
            by_cases h0 : cStep (e u).2 y = 0 <;> by_cases hle : cStep (e u).2 y ≤ a <;>
              simp [h0, hle]
        have hc0 : (∑ y : Fin Q, if cStep (e u).2 y = 0 then 1 else 0) = 1 := by
          have : (∑ y : Fin Q, if cStep (e u).2 y = 0 then 1 else 0) =
              (Finset.univ.filter fun y : Fin Q => cStep (e u).2 y < 1).card := by
            rw [Finset.card_filter]; exact Finset.sum_congr rfl fun y _ => by simp
          rw [this, hcStep_card_out _ 1 (by omega)]
        have hca : (∑ y : Fin Q, if cStep (e u).2 y < a + 1 then 1 else 0) = a + 1 := by
          rw [← Finset.card_filter]; exact hcStep_card_out _ (a + 1) (by omega)
        omega
      · have hne : (e u).1 ≠ j := Ne.symm hj
        simp only [D, Equiv.apply_symm_apply, hj, hne, ↓reduceIte, decide_eq_true_eq]
        by_cases hRij : R.adj (e u).1 j = true
        · simp only [hRij, true_and, ← Finset.card_filter]
          exact hcStep_card_out (e u).2 (p (e u).1 j) (hp_le _ _)
        · have hf : R.adj (e u).1 j = false := Bool.eq_false_iff.mpr hRij
          simp [hRij, hp_supp _ _ hf]
    simp_rw [hsplit]
    have hdiag0 : p (e u).1 (e u).1 = 0 := hp_supp _ _ (R.irrefl _)
    have hpt : ∀ j : Fin K, (if j = (e u).1 then a else p (e u).1 j) =
        (if j = (e u).1 then a else 0) + p (e u).1 j := fun j => by
      by_cases hj : j = (e u).1
      · subst hj; simp [hdiag0]
      · simp [hj]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (e u).1]
    simp
  have hD_in : ∀ v : Fin N, D.inDeg v = a + ∑ i : Fin K, p i (e v).1 := fun v => by
    unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
    rw [Finset.card_filter, ← Equiv.sum_comp e.symm (fun u => if D.adj u v = true then 1 else 0)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ i : Fin K,
        (∑ x : Fin Q, if D.adj (e.symm (i, x)) v = true then 1 else 0) =
        (if i = (e v).1 then a else p i (e v).1) := fun i => by
      by_cases hi : i = (e v).1
      · subst hi
        simp only [D, Equiv.apply_symm_apply, ↓reduceIte, decide_eq_true_eq]
        have h1 : (∑ x : Fin Q, if 1 ≤ cStep x (e v).2 ∧ cStep x (e v).2 ≤ a then 1 else 0) +
            (∑ x : Fin Q, if cStep x (e v).2 = 0 then 1 else 0) =
            ∑ x : Fin Q, if cStep x (e v).2 < a + 1 then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases h0 : cStep x (e v).2 = 0 <;> by_cases hle : cStep x (e v).2 ≤ a <;>
              simp [h0, hle]
        have hc0 : (∑ x : Fin Q, if cStep x (e v).2 = 0 then 1 else 0) = 1 := by
          have : (∑ x : Fin Q, if cStep x (e v).2 = 0 then 1 else 0) =
              (Finset.univ.filter fun x : Fin Q => cStep x (e v).2 < 1).card := by
            rw [Finset.card_filter]; exact Finset.sum_congr rfl fun x _ => by simp
          rw [this, hcStep_card_in _ 1 (by omega)]
        have hca : (∑ x : Fin Q, if cStep x (e v).2 < a + 1 then 1 else 0) = a + 1 := by
          rw [← Finset.card_filter]; exact hcStep_card_in _ (a + 1) (by omega)
        omega
      · simp only [D, Equiv.apply_symm_apply, hi, ↓reduceIte, decide_eq_true_eq]
        by_cases hRij : R.adj i (e v).1 = true
        · simp only [hRij, true_and, ← Finset.card_filter]
          exact hcStep_card_in (e v).2 (p i (e v).1) (hp_le _ _)
        · have hf : R.adj i (e v).1 = false := Bool.eq_false_iff.mpr hRij
          simp [hRij, hp_supp _ _ hf]
    simp_rw [hsplit]
    have hdiag0 : p (e v).1 (e v).1 = 0 := hp_supp _ _ (R.irrefl _)
    have hpt : ∀ i : Fin K, (if i = (e v).1 then a else p i (e v).1) =
        (if i = (e v).1 then a else 0) + p i (e v).1 := fun i => by
      by_cases hi : i = (e v).1
      · subst hi; simp [hdiag0]
      · simp [hi]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (e v).1]
    simp
  have hD_eul : D.IsEulerian := fun u => by
    change D.outDeg u = D.inDeg u
    rw [hD_out u, hD_in u, hp_circ (e u).1]
  have hD_arcs : arcCount D = K * Q * a + Q * ∑ i : Fin K, ∑ j : Fin K, p i j := by
    rw [arcCount_eq_sum_outDeg36]
    simp_rw [hD_out]
    rw [← Equiv.sum_comp e.symm (fun u => a + ∑ j : Fin K, p (e u).1 j), Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨D, hD_free, hD_eul, ?_⟩
  have harcQ : (arcCount D : ℚ) = (K : ℚ) * (Q : ℚ) * (a : ℚ) +
      (Q : ℚ) ^ 2 * ∑ i : Fin K, ∑ j : Fin K, W i j := by
    rw [hD_arcs]; push_cast
    simp_rw [hp_eq, ← Finset.mul_sum]; ring
  have hQa_eq : 4 * (a : ℚ) = (Q : ℚ) - 1 := by
    have : (Q : ℚ) = 4 * (a : ℚ) + 1 := by dsimp [Q]; push_cast; ring
    linarith
  have hN_eq : (N : ℚ) = (K : ℚ) * (Q : ℚ) := by dsimp [N]; push_cast; ring
  rw [harcQ, hN_eq]
  have : 4 * ((K : ℚ) * (Q : ℚ) * (a : ℚ)) = (K : ℚ) * (Q : ℚ) * ((Q : ℚ) - 1) := by
    linear_combination (K : ℚ) * (Q : ℚ) * hQa_eq
  linarith

/-- **Low-Rank Skew-Spectral Trace Split (`V54` Thm 5.2, `(1.6)`):**
    Let `(T, D)` be an Eulerian directed-triangle-marking on `n` vertices, `S_T = T - Tᵀ`
    (`i • S_T` Hermitian on `ℂ` with real spectrum `λ_r`), and `θ > 0`. Splitting `S_T = S_hi + S_lo`
    orthogonally at `|λ_r| > θ n` vs. `|λ_r| ≤ θ n`:
    1. `|{r : |λ_r| > θ n}| * (θ n)² < n(n - 1)` (so strictly fewer than `1 / θ²` high modes,
       i.e. `< 1 / (2 θ²)` conjugate pairs),
    2. `-tr(S_T A²) = ∑_v d_v²` identically, and
    3. `-(tr(S_hi A²)).re ≥ ∑_v d_v² - θ · n · |A|`. -/
theorem low_rank_skew_spectral_trace_split {n : ℕ}
    (T D : OrientedDigraph n) (hM : IsTriangleFreeMarking T D) (hEul : D.IsEulerian)
    (θ : ℝ) (hθ : 0 < θ) :
    let ST : Matrix (Fin n) (Fin n) ℝ := T.adjMat - T.adjMat.transpose
    let H : Matrix (Fin n) (Fin n) ℂ := Complex.I • ST.map Complex.ofReal
    have hH : H.IsHermitian := by
      ext i j
      simp only [H, ST, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_I, Complex.ofReal_sub, map_sub, Complex.conj_ofReal]
      ring
    let U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let ev : Fin n → ℝ := hH.eigenvalues
    let hiMask : Fin n → ℂ := fun r => if θ * (n : ℝ) < |ev r| then ((ev r : ℝ) : ℂ) else 0
    let S_hi : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • (U * Matrix.diagonal hiMask * star U)
    let AC : Matrix (Fin n) (Fin n) ℂ := D.adjMat.map Complex.ofReal
    ((Finset.univ.filter fun r : Fin n => θ * (n : ℝ) < |ev r|).card : ℝ) * (θ * (n : ℝ)) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) - 1) ∧
    -(ST * (D.adjMat * D.adjMat)).trace = ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2 ∧
    (∑ v : Fin n, (D.outDeg v : ℝ) ^ 2) - θ * (n : ℝ) * (arcCount D : ℝ) ≤
      -((S_hi * (AC * AC)).trace).re := by
  intro ST H hH U ev hiMask S_hi AC
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun r => ((ev r : ℝ) : ℂ)) * star U := by
    have hs := hH.spectral_theorem
    simpa [U, ev, Function.comp_def, Unitary.conjStarAlgAut_apply] using hs
  have hST_C : ST.map Complex.ofReal = (-Complex.I) • H := by
    dsimp [H]; rw [smul_smul]; simp
  let loMask : Fin n → ℂ := fun r => if θ * (n : ℝ) < |ev r| then 0 else ((ev r : ℝ) : ℂ)
  let S_lo : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • (U * Matrix.diagonal loMask * star U)
  have hST_split : ST.map Complex.ofReal = S_hi + S_lo := by
    rw [hST_C, hspec]
    dsimp [S_hi, S_lo]
    rw [← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    have hdiag : (fun r : Fin n => ((ev r : ℝ) : ℂ)) = fun r => hiMask r + loMask r :=
      funext fun r => by dsimp [hiMask, loMask]; split_ifs <;> simp
    rw [hdiag]
  -- Part 1: Frobenius energy `∑_r (ev r)^2 = n(n - 1)` bounds the count of `|ev r| > θ n`.
  have hev_sq_sum : ∑ r : Fin n, (ev r) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have hH2 : (H * H).trace = ∑ r : Fin n, (((ev r) ^ 2 : ℝ) : ℂ) := by
      have h1 : H * H = U * Matrix.diagonal (fun r => (((ev r) ^ 2 : ℝ) : ℂ)) * star U := by
        rw [hspec]
        calc (U * Matrix.diagonal (fun r => (ev r : ℂ)) * star U) *
              (U * Matrix.diagonal (fun r => (ev r : ℂ)) * star U)
            = U * Matrix.diagonal (fun r => (ev r : ℂ)) * (star U * U) *
              Matrix.diagonal (fun r => (ev r : ℂ)) * star U := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun r => (ev r : ℂ)) * Matrix.diagonal (fun r => (ev r : ℂ))) * star U := by
                rw [hstar_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun r => (((ev r) ^ 2 : ℝ) : ℂ)) * star U := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext r; push_cast; ring
      rw [h1, Matrix.trace_mul_cycle, hstar_mul_U, Matrix.one_mul, Matrix.trace_diagonal]
    have hH2_ST : (H * H).trace = (((∑ i : Fin n, ∑ j : Fin n, (ST i j) ^ 2) : ℝ) : ℂ) := by
      have hST_skew : ∀ i j, ST j i = -ST i j := fun i j => by simp [ST]
      dsimp [H]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
        Matrix.trace_neg, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_pow, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hST_skew j i]; push_cast; ring
    have hST_frob : ∑ i : Fin n, ∑ j : Fin n, (ST i j) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      have hpt : ∀ i j : Fin n, (ST i j) ^ 2 = if i = j then 0 else 1 := fun i j => by
        dsimp [ST]
        by_cases hij : i = j
        · subst hij; simp [T.adjMat_diag]
        · rcases hM.1 i j hij with h | h
          · simp [hij, OrientedDigraph.adjMat, h, T.antisymm i j h]
          · simp [hij, OrientedDigraph.adjMat, h, T.antisymm j i h]
      simp_rw [hpt]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 := fun i => by
        have : ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) =
            (∑ _j : Fin n, (1 : ℝ)) - (∑ j : Fin n, if i = j then (1 : ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq]
        simp
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hEqC : (∑ r : Fin n, (((ev r) ^ 2 : ℝ) : ℂ)) = (((n : ℝ) * ((n : ℝ) - 1) : ℝ) : ℂ) := by
      rw [← hH2, hH2_ST, hST_frob]
    rw [← Complex.ofReal_sum] at hEqC
    exact Complex.ofReal_injective hEqC
  have hPart1 : ((Finset.univ.filter fun r : Fin n => θ * (n : ℝ) < |ev r|).card : ℝ) * (θ * (n : ℝ)) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) - 1) := by
    calc ((Finset.univ.filter fun r : Fin n => θ * (n : ℝ) < |ev r|).card : ℝ) * (θ * (n : ℝ)) ^ 2
        = ∑ _r ∈ Finset.univ.filter (fun r : Fin n => θ * (n : ℝ) < |ev r|), (θ * (n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin n => θ * (n : ℝ) < |ev r|), (ev r) ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hlt : θ * (n : ℝ) < |ev r| := (Finset.mem_filter.mp hr).2
            have hnn : 0 ≤ θ * (n : ℝ) := mul_nonneg hθ.le (Nat.cast_nonneg n)
            have hsq : (θ * (n : ℝ)) ^ 2 ≤ |ev r| ^ 2 := by nlinarith
            rwa [sq_abs] at hsq
      _ ≤ ∑ r : Fin n, (ev r) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _
      _ = (n : ℝ) * ((n : ℝ) - 1) := hev_sq_sum
  -- Part 2: Exact identity `-tr(S_T A²) = ∑_v d_v²`.
  have hPart2 : -(ST * (D.adjMat * D.adjMat)).trace = ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2 := by
    have htr : (ST * (D.adjMat * D.adjMat)).trace =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ST i j * D.adjMat j k * D.adjMat k i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [htr, ← Finset.sum_neg_distrib]
    have hpt : ∀ i j k : Fin n, -(ST i j * D.adjMat j k * D.adjMat k i) =
        D.adjMat j k * D.adjMat k i := fun i j k => by
      by_cases h1 : D.adj j k = true
      · by_cases h2 : D.adj k i = true
        · have hTji : T.adj j i = true := by
            have h2b := (triangleFreeMarking_iff_twoBall_subset T D hM.1 hM.2.1).mp hM
            exact h2b j i ((D.cumBall_two_eq_true_iff j i).mpr (Or.inr ⟨k, h1, i, h2, rfl⟩))
          have hTij : T.adj i j = false := T.antisymm j i hTji
          simp [ST, OrientedDigraph.adjMat, h1, h2, hTji, hTij]
        · simp [OrientedDigraph.adjMat, Bool.eq_false_iff.mpr h2]
      · simp [OrientedDigraph.adjMat, Bool.eq_false_iff.mpr h1]
    calc ∑ i : Fin n, -(∑ j : Fin n, ∑ k : Fin n, ST i j * D.adjMat j k * D.adjMat k i)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.adjMat j k * D.adjMat k i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => hpt i j k
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, D.adjMat j k * D.adjMat k i := by
            rw [Finset.sum_comm]
            calc ∑ j, ∑ i, ∑ k, D.adjMat j k * D.adjMat k i
                = ∑ j, ∑ k, ∑ i, D.adjMat j k * D.adjMat k i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ k, ∑ j, ∑ i, D.adjMat j k * D.adjMat k i := Finset.sum_comm
      _ = ∑ k : Fin n, (D.inDeg k : ℝ) * (D.outDeg k : ℝ) := Finset.sum_congr rfl fun k _ => by
            have hIn : ∑ j : Fin n, D.adjMat j k = (D.inDeg k : ℝ) := by
              simp only [OrientedDigraph.adjMat, Matrix.of_apply, ← Finset.sum_filter,
                Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
            have hOut : ∑ i : Fin n, D.adjMat k i = (D.outDeg k : ℝ) := by
              simp only [OrientedDigraph.adjMat, Matrix.of_apply, ← Finset.sum_filter,
                Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
            simp_rw [← Finset.mul_sum, hOut, ← Finset.sum_mul, hIn]
      _ = ∑ k : Fin n, (D.outDeg k : ℝ) ^ 2 := Finset.sum_congr rfl fun k _ => by
            have he : (D.inDeg k : ℝ) = (D.outDeg k : ℝ) := by exact_mod_cast (hEul k).symm
            rw [he, sq]
  -- Part 3: Unitary-eigenbasis Cauchy–Schwarz bound `‖tr(S_lo A²)‖ ≤ θ n · |A|`.
  let B : Matrix (Fin n) (Fin n) ℂ := star U * AC * U
  have hB_frob : ∑ r : Fin n, ∑ s : Fin n, ‖B r s‖ ^ 2 = (arcCount D : ℝ) := by
    have htrB : (star B * B).trace = (star AC * AC).trace := by
      have hstarB : star B = star U * star AC * U := by
        dsimp [B]; simp only [star_mul, star_star, Matrix.mul_assoc]
      calc (star B * B).trace
          = ((star U * star AC * U) * (star U * AC * U)).trace := by rw [hstarB]
        _ = (star U * star AC * (U * star U) * AC * U).trace := by simp only [Matrix.mul_assoc]
        _ = (star U * (star AC * AC) * U).trace := by rw [hU_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * star U * (star AC * AC)).trace := by rw [Matrix.trace_mul_cycle]
        _ = (star AC * AC).trace := by rw [hU_mul_star, Matrix.one_mul]
    have hL : (star B * B).trace = (((∑ r : Fin n, ∑ s : Fin n, ‖B r s‖ ^ 2) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
        Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hR : (star AC * AC).trace = ((arcCount D : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
        AC, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
      rw [Finset.sum_comm, arcCount_eq_sum_ite]
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
    rw [hL, hR] at htrB
    exact Complex.ofReal_injective htrB
  have hSlo_tr : (S_lo * (AC * AC)).trace = (-Complex.I) * ∑ r : Fin n, ∑ s : Fin n, loMask r * B r s * B s r := by
    have hBB : B * B = star U * (AC * AC) * U := by
      dsimp [B]
      calc (star U * AC * U) * (star U * AC * U)
          = star U * AC * (U * star U) * AC * U := by simp only [Matrix.mul_assoc]
        _ = star U * (AC * AC) * U := by rw [hU_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    dsimp [S_lo]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc (U * Matrix.diagonal loMask * star U * (AC * AC)).trace
        = (U * (Matrix.diagonal loMask * (star U * (AC * AC)))).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal loMask * (star U * (AC * AC)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal loMask * (star U * (AC * AC) * U)).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal loMask * (B * B)).trace := by rw [hBB]
      _ = ∑ r : Fin n, ∑ s : Fin n, loMask r * B r s * B s r := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
              ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have hSlo_norm : ‖(S_lo * (AC * AC)).trace‖ ≤ θ * (n : ℝ) * (arcCount D : ℝ) := by
    rw [hSlo_tr, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖∑ r : Fin n, ∑ s : Fin n, loMask r * B r s * B s r‖
        ≤ ∑ r : Fin n, ‖∑ s : Fin n, loMask r * B r s * B s r‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin n, ∑ s : Fin n, ‖loMask r * B r s * B s r‖ :=
            Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ ≤ ∑ r : Fin n, ∑ s : Fin n, (θ * (n : ℝ)) * ((‖B r s‖ ^ 2 + ‖B s r‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
            rw [norm_mul, norm_mul]
            have hlo_le : ‖loMask r‖ ≤ θ * (n : ℝ) := by
              dsimp [loMask]; split_ifs with hlt
              · simp; exact mul_nonneg hθ.le (Nat.cast_nonneg n)
              · rw [Complex.norm_real, Real.norm_eq_abs]; exact not_lt.mp hlt
            have hcs : ‖B r s‖ * ‖B s r‖ ≤ (‖B r s‖ ^ 2 + ‖B s r‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖B r s‖ - ‖B s r‖)]
            have h1 : ‖loMask r‖ * ‖B r s‖ * ‖B s r‖ = ‖loMask r‖ * (‖B r s‖ * ‖B s r‖) := by ring
            rw [h1]
            exact mul_le_mul hlo_le hcs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg hθ.le (Nat.cast_nonneg n))
      _ = θ * (n : ℝ) * (arcCount D : ℝ) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
            have hsw : ∑ r : Fin n, ∑ s : Fin n, ‖B s r‖ ^ 2 = ∑ r : Fin n, ∑ s : Fin n, ‖B r s‖ ^ 2 :=
              Finset.sum_comm
            rw [hsw, hB_frob]; ring
  have htr_tot : ((ST.map Complex.ofReal) * (AC * AC)).trace = (((ST * (D.adjMat * D.adjMat)).trace : ℝ) : ℂ) := by
    have hmap : (ST * (D.adjMat * D.adjMat)).map Complex.ofReal = (ST.map Complex.ofReal) * (AC * AC) := by
      ext i j; simp [AC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← hmap]
    simp [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
  have hsum_tr : ((ST * (D.adjMat * D.adjMat)).trace : ℝ) =
      ((S_hi * (AC * AC)).trace).re + ((S_lo * (AC * AC)).trace).re := by
    have hC : (((ST * (D.adjMat * D.adjMat)).trace : ℝ) : ℂ) =
        (S_hi * (AC * AC)).trace + (S_lo * (AC * AC)).trace := by
      rw [← htr_tot, hST_split, Matrix.add_mul, Matrix.trace_add]
    have hre := congrArg Complex.re hC
    simpa using hre
  have hre_ge : -(θ * (n : ℝ) * (arcCount D : ℝ)) ≤ ((S_lo * (AC * AC)).trace).re := by
    have habs : |((S_lo * (AC * AC)).trace).re| ≤ θ * (n : ℝ) * (arcCount D : ℝ) :=
      (Complex.abs_re_le_norm _).trans hSlo_norm
    exact (abs_le.mp habs).1
  exact ⟨hPart1, hPart2, by linarith⟩

/-! ### Part 3 — Upgraded Unconditional Goal-15 World Records (Strictly Beating Module 33) -/

/-- Helper 1D suffix-weight identities for `α i = max 0 (min 1 (p - i))` on `Fin d` (`0 ≤ p ≤ d`). -/
private lemma suffix_weight_sum_and_rank_bound36 (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hpd : p ≤ d) :
    (∑ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ)))) = p ∧
    (∑ i : Fin d, (i.val : ℝ) * max (0 : ℝ) (min 1 (p - (i.val : ℝ)))) ≤ p ^ 2 / 2 := by
  let j : ℕ := Nat.floor p
  have hj_le : (j : ℝ) ≤ p := Nat.floor_le hp0
  have hj_lt : p < (j : ℝ) + 1 := Nat.lt_floor_add_one p
  have hj_le_d : j ≤ d := by
    have : (j : ℝ) ≤ (d : ℝ) := hj_le.trans hpd
    exact_mod_cast this
  let δ : ℝ := p - (j : ℝ)
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hval : ∀ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ))) =
      if i.val < j then 1 else if i.val = j then δ else 0 := fun i => by
    by_cases h1 : i.val < j
    · have : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
      simp only [h1, ↓reduceIte]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · by_cases h2 : i.val = j
      · have hnot : ¬j < j := Nat.lt_irrefl j
        simp only [h2, hnot, ↓reduceIte]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      · have : (j : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i.val)
        simp only [h1, h2, ↓reduceIte]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hlt_card : (Finset.univ.filter fun i : Fin d => i.val < j).card = j := by
    have hbij : (Finset.univ.filter fun i : Fin d => i.val < j).card = (Finset.univ : Finset (Fin j)).card :=
      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  have hlt_sum : ∑ i : Fin d, (if i.val < j then (i.val : ℝ) else 0) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    rw [← Finset.sum_filter]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), (i.val : ℝ) =
        ∑ k : Fin j, (k.val : ℝ) :=
      Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hnat : 2 * ∑ k : Fin j, k.val = j * (j - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) j]
      have := Finset.sum_range_id_mul_two j; linarith
    have hR : 2 * ∑ k : Fin j, (k.val : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
      have h' : (2 * ∑ k : Fin j, k.val : ℕ) = j * (j - 1) := hnat
      have hcast := congrArg (Nat.cast (R := ℝ)) h'
      push_cast at hcast
      by_cases hj0 : j = 0
      · rw [hj0]; simp
      · rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hcast; exact hcast
    linarith
  by_cases hjd : j = d
  · have hδ_zero : δ = 0 := by dsimp [δ]; rw [hjd] at hj_le ⊢; linarith
    have hsum1 : ∑ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ))) = p := by
      simp_rw [hval]
      calc ∑ i : Fin d, (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0)
          = ∑ _i : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by simp [show i.val < j by omega]
        _ = (d : ℝ) := by simp
        _ = p := by rw [← hjd]; linarith
    have hsum2 : ∑ i : Fin d, (i.val : ℝ) * max (0 : ℝ) (min 1 (p - (i.val : ℝ))) ≤ p ^ 2 / 2 := by
      simp_rw [hval]
      have heq : ∑ i : Fin d, (i.val : ℝ) * (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0) =
          ∑ i : Fin d, if i.val < j then (i.val : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ => by simp [show i.val < j by omega]
      rw [heq, hlt_sum]
      have hpj : p = (j : ℝ) := by linarith
      rw [hpj]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨hsum1, hsum2⟩
  · have hj_lt_d : j < d := by omega
    let jFin : Fin d := ⟨j, hj_lt_d⟩
    have hsum1 : ∑ i : Fin d, max (0 : ℝ) (min 1 (p - (i.val : ℝ))) = p := by
      simp_rw [hval]
      have hpt : ∀ i : Fin d,
          (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0) =
          (if i.val < j then 1 else 0) + (if i = jFin then δ else 0) := fun i => by
        by_cases h1 : i.val < j
        · have hne : i ≠ jFin := fun h => by rw [h] at h1; dsimp [jFin] at h1; omega
          simp [h1, hne]
        · by_cases h2 : i.val = j
          · have heq : i = jFin := Fin.ext h2
            subst heq; simp [jFin]
          · have hne : i ≠ jFin := fun h => h2 (congrArg Fin.val h)
            simp [h1, h2, hne]
      simp_rw [hpt, Finset.sum_add_distrib]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hlt_card,
        Finset.sum_ite_eq' Finset.univ jFin]
      simp only [Finset.mem_univ, ↓reduceIte]
      dsimp [δ]; ring
    have hsum2 : ∑ i : Fin d, (i.val : ℝ) * max (0 : ℝ) (min 1 (p - (i.val : ℝ))) ≤ p ^ 2 / 2 := by
      simp_rw [hval]
      have hpt : ∀ i : Fin d,
          (i.val : ℝ) * (if i.val < j then (1 : ℝ) else if i.val = j then δ else 0) =
          (if i.val < j then (i.val : ℝ) else 0) + (if i = jFin then (j : ℝ) * δ else 0) := fun i => by
        by_cases h1 : i.val < j
        · have hne : i ≠ jFin := fun h => by rw [h] at h1; dsimp [jFin] at h1; omega
          simp [h1, hne]
        · by_cases h2 : i.val = j
          · have heq : i = jFin := Fin.ext h2
            subst heq; simp [jFin]
          · have hne : i ≠ jFin := fun h => h2 (congrArg Fin.val h)
            simp [h1, h2, hne]
      simp_rw [hpt, Finset.sum_add_distrib, hlt_sum, Finset.sum_ite_eq' Finset.univ jFin]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hp_eq : p = (j : ℝ) + δ := by dsimp [δ]; ring
      rw [hp_eq]
      nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) j]
    exact ⟨hsum1, hsum2⟩

/-- Helper concave weighted out-degree bound on any oriented digraph `H` (`[0, 1]`-weights). -/
private lemma weighted_outDeg_concave_bound36 {m : ℕ} (H : OrientedDigraph m) (β : Fin m → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∀ i, β i ≤ 1) :
    let W : ℝ := ∑ i : Fin m, β i
    ∑ i : Fin m, β i * (H.outDeg i : ℝ) ≤ W * ((m : ℝ) - 1 / 2) - W ^ 2 / 2 := by
  intro W
  have h2 : ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then β i * β j * (H.adjMat i j + H.adjMat j i) else 0) ≤
      ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then β i * β j else 0) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs with hij
      · have hle : H.adjMat i j + H.adjMat j i ≤ 1 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply]
          by_cases h : H.adj i j = true
          · simp [h, H.antisymm i j h]
          · by_cases h' : H.adj j i = true <;> simp [h, h']
        nlinarith [mul_nonneg (hβ0 i) (hβ0 j)]
      · exact le_rfl
  have hdiag : ∀ i : Fin m, H.adjMat i i = 0 := fun i => H.adjMat_diag i
  have hL : ∑ i : Fin m, β i * (H.outDeg i : ℝ) = ∑ i : Fin m, ∑ j : Fin m, β i * H.adjMat i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdeg : (H.outDeg i : ℝ) = ∑ j : Fin m, H.adjMat i j := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [hdeg, Finset.mul_sum]
  have hQ : ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then β i * β j * (H.adjMat i j + H.adjMat j i) else 0) =
      2 * ∑ i : Fin m, ∑ j : Fin m, β i * β j * H.adjMat i j := by
    have hpt : ∀ i j : Fin m,
        (if i ≠ j then β i * β j * (H.adjMat i j + H.adjMat j i) else 0) =
        β i * β j * H.adjMat i j + β i * β j * H.adjMat j i := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · simp [hij]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsw : ∑ i : Fin m, ∑ j : Fin m, β i * β j * H.adjMat j i =
        ∑ i : Fin m, ∑ j : Fin m, β i * β j * H.adjMat i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hS : ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then β i * β j else 0) = W ^ 2 - ∑ i : Fin m, (β i) ^ 2 := by
    have hpt : ∀ i j : Fin m, (if i ≠ j then β i * β j else 0) = β i * β j - (if i = j then (β i) ^ 2 else 0) :=
      fun i j => by by_cases hij : i = j <;> simp [hij, sq]
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hW2 : ∑ i : Fin m, ∑ j : Fin m, β i * β j = W ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp [W]; ring
    rw [hW2]
  have h1'' : ∑ i : Fin m, ∑ j : Fin m, β i * (1 - β j) * H.adjMat i j ≤
      ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then β i * (1 - β j) else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hnn : 0 ≤ β i * (1 - β j) := mul_nonneg (hβ0 i) (by linarith [hβ1 j])
      nlinarith [H.adjMat_le_one i j]
  have h1_rhs : ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then β i * (1 - β j) else 0) =
      W * (m : ℝ) - W ^ 2 - W + ∑ i : Fin m, (β i) ^ 2 := by
    have hpt : ∀ i j : Fin m, (if i ≠ j then β i * (1 - β j) else 0) =
        β i - β i * β j - (if i = j then β i - (β i) ^ 2 else 0) := fun i j => by
      by_cases hij : i = j <;> simp [hij, sq]; ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hA : ∑ i : Fin m, ∑ _j : Fin m, β i = W * (m : ℝ) := by
      simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; dsimp [W]; ring
    have hB : ∑ i : Fin m, ∑ j : Fin m, β i * β j = W ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp [W]; ring
    rw [hA, hB]; dsimp [W]; ring
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, β i * H.adjMat i j =
      (∑ i : Fin m, ∑ j : Fin m, β i * (1 - β j) * H.adjMat i j) +
      (∑ i : Fin m, ∑ j : Fin m, β i * β j * H.adjMat i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsq_le : ∑ i : Fin m, (β i) ^ 2 ≤ W := Finset.sum_le_sum fun i _ => by
    nlinarith [hβ0 i, hβ1 i]
  rw [hL, hsplit]
  linarith [h1'', h1_rhs, h2, hQ, hS, hsq_le]

/-- **Upgraded Orientation-Specific Selected-Arc Double Counting with `1 / 3` FAS (`V54` §4.2):**
    Upgrades Module 33's `M / 2` and `3 M / 2` to `M / 3` and `4 M / 3` using
    `qfree4_subset_exists_fas_le_third_gaps`! -/
theorem eulerian_qfree4_orientation_selection_bounds_third {n : ℕ}
    (T D : OrientedDigraph n) (hM : IsTriangleFreeMarking T D) (hEul : D.IsEulerian)
    (p : Fin n → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hpd : ∀ v, p v ≤ (D.outDeg v : ℝ)) :
    ∃ w : Fin n → ℝ,
      (∀ x, 0 ≤ w x ∧ w x ≤ (D.outDeg x : ℝ)) ∧
      (∑ x : Fin n, w x = ∑ v : Fin n, p v) ∧
      (let E : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w x)
       (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) - E ≤
         (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + (outNbrNonadjSum D : ℝ) / 3 ∧
       E + (1 / 2 : ℝ) * (∑ x : Fin n, ((w x) ^ 2 - (p x) ^ 2)) ≤
         (4 / 3 : ℝ) * (outNbrNonadjSum D : ℝ) + (1 / 2 : ℝ) * (∑ v : Fin n, p v)) := by
  classical
  have hfree : ¬D.hasDirectedCycleLe 4 := triangleFreeMarking_not_hasDirectedCycleLe_four hM
  choose ord hord_cost using fun v : Fin n =>
    qfree4_subset_exists_fas_le_third_gaps D hfree (D.outNbrs v)
  let α : Fin n → Fin n → ℝ := fun v x =>
    if hx : x ∈ D.outNbrs v then
      max (0 : ℝ) (min 1 (p v - (((ord v).symm ⟨x, hx⟩).val : ℝ)))
    else 0
  have hα_bounds : ∀ v x, 0 ≤ α v x ∧ α v x ≤ 1 := fun v x => by
    dsimp [α]; split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hα_row_sum : ∀ v : Fin n, ∑ x ∈ D.outNbrs v, α v x = p v := fun v => by
    calc ∑ x ∈ D.outNbrs v, α v x
        = ∑ u : D.outNbrs v, α v u.1 := (Finset.sum_coe_sort (D.outNbrs v) (fun x => α v x)).symm
      _ = ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 := (Equiv.sum_comp (ord v) (fun u : D.outNbrs v => α v u.1)).symm
      _ = ∑ i : Fin (D.outNbrs v).card, max (0 : ℝ) (min 1 (p v - (i.val : ℝ))) :=
            Finset.sum_congr rfl fun i _ => by
              dsimp only [α]; simp only [(ord v i).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply]
      _ = p v := (suffix_weight_sum_and_rank_bound36 (D.outNbrs v).card (p v) (hp0 v) (hpd v)).1
  have hα_rank_bound : ∀ v : Fin n,
      ∑ i : Fin (D.outNbrs v).card, (i.val : ℝ) * α v (ord v i).1 ≤ (p v) ^ 2 / 2 := fun v => by
    have heq : ∑ i : Fin (D.outNbrs v).card, (i.val : ℝ) * α v (ord v i).1 =
        ∑ i : Fin (D.outNbrs v).card, (i.val : ℝ) * max (0 : ℝ) (min 1 (p v - (i.val : ℝ))) :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [α]; simp only [(ord v i).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply]
    rw [heq]
    exact (suffix_weight_sum_and_rank_bound36 (D.outNbrs v).card (p v) (hp0 v) (hpd v)).2
  let w : Fin n → ℝ := fun x => ∑ v ∈ D.inNbrs x, α v x
  have hw_bounds : ∀ x : Fin n, 0 ≤ w x ∧ w x ≤ (D.outDeg x : ℝ) := fun x => by
    have hnn : 0 ≤ w x := Finset.sum_nonneg fun v _ => (hα_bounds v x).1
    have hle : w x ≤ (D.inDeg x : ℝ) := calc
      w x ≤ ∑ _v ∈ D.inNbrs x, (1 : ℝ) := Finset.sum_le_sum fun v _ => (hα_bounds v x).2
      _ = (D.inDeg x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have he : (D.inDeg x : ℝ) = (D.outDeg x : ℝ) := by exact_mod_cast (hEul x).symm
    exact ⟨hnn, he ▸ hle⟩
  have hw_sum : ∑ x : Fin n, w x = ∑ v : Fin n, p v := by
    dsimp [w]
    calc ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x
        = ∑ x : Fin n, ∑ v : Fin n, if D.adj v x = true then α v x else 0 :=
            Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]; rfl
      _ = ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then α v x else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
      _ = ∑ v : Fin n, p v := Finset.sum_congr rfl fun v _ => hα_row_sum v
  let s_cnt : Fin n → Fin n → ℕ := fun v x => (D.outNbrs v ∩ D.outNbrs x).card
  let l_cnt : Fin n → Fin n → ℕ := fun v x => (D.outNbrs v ∩ D.inNbrs x).card
  let g_cnt : Fin n → Fin n → ℕ := fun v x =>
    ((D.outNbrs v).filter fun y => y ≠ x ∧ D.adj x y = false ∧ D.adj y x = false).card
  have hslg_id : ∀ v x : Fin n, x ∈ D.outNbrs v → s_cnt v x + l_cnt v x + g_cnt v x = D.outDeg v - 1 := fun v x hx => by
    let A1 := D.outNbrs v ∩ D.outNbrs x
    let A2 := D.outNbrs v ∩ D.inNbrs x
    let A3 := (D.outNbrs v).filter fun y => y ≠ x ∧ D.adj x y = false ∧ D.adj y x = false
    have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun y h1 h2 => by
      have ha1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [D.antisymm x y ha1] at ha2; cases ha2
    have hd123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun y h12 h3 => by
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rw [(Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2] at h3'; exact Bool.false_ne_true h3'.2.1.symm
      · rw [(Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2] at h3'; exact Bool.false_ne_true h3'.2.2.symm
    have hunion : (A1 ∪ A2) ∪ A3 = (D.outNbrs v).erase x := by
      ext y; simp only [A1, A2, A3, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ((⟨hyv, hxy⟩ | ⟨hyv, hyx⟩) | ⟨hyv, hne, _, _⟩)
        · exact ⟨(fun h => by subst h; rw [D.irrefl] at hxy; cases hxy), hyv⟩
        · exact ⟨(fun h => by subst h; rw [D.irrefl] at hyx; cases hyx), hyv⟩
        · exact ⟨hne, hyv⟩
      · rintro ⟨hne, hyv⟩
        by_cases h1 : D.adj x y = true
        · exact Or.inl (Or.inl ⟨hyv, h1⟩)
        · by_cases h2 : D.adj y x = true
          · exact Or.inl (Or.inr ⟨hyv, h2⟩)
          · exact Or.inr ⟨hyv, hne, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2⟩
    change A1.card + A2.card + A3.card = (D.outNbrs v).card - 1
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion,
      Finset.card_erase_of_mem hx]
  have hs_lb : ∀ v x : Fin n, x ∈ D.outNbrs v →
      (D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ) ≤ (s_cnt v x : ℝ) := fun v x hx => by
    have hvx : D.adj v x = true := (Finset.mem_filter.mp hx).2
    have hOx_sub : D.outNbrs x ⊆ T.outNbrs v := fun y hy => by
      have hxy : D.adj x y = true := (Finset.mem_filter.mp hy).2
      have h2b := (triangleFreeMarking_iff_twoBall_subset T D hM.1 hM.2.1).mp hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        h2b v y ((D.cumBall_two_eq_true_iff v y).mpr (Or.inr ⟨x, hvx, y, hxy, rfl⟩))⟩
    have hOv_sub : D.outNbrs v ⊆ T.outNbrs v := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.2.1 v y (Finset.mem_filter.mp hy).2⟩
    have hunion : (D.outNbrs v ∪ D.outNbrs x).card ≤ (T.outNbrs v).card :=
      Finset.card_le_card (Finset.union_subset hOv_sub hOx_sub)
    have hiu := Finset.card_union_add_card_inter (D.outNbrs v) (D.outNbrs x)
    have hnat : D.outDeg v + D.outDeg x ≤ T.outDeg v + s_cnt v x := by
      change (D.outNbrs v).card + (D.outNbrs x).card ≤ (T.outNbrs v).card + (D.outNbrs v ∩ D.outNbrs x).card
      omega
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hR; linarith
  let S : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (s_cnt v x : ℝ)
  let L : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (l_cnt v x : ℝ)
  let G : ℝ := ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (g_cnt v x : ℝ)
  let E : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w x)
  have hS_lower : (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) - E ≤ S := by
    have h1 : ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) ≤ S :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hs_lb v x hx) (hα_bounds v x).1
    have h2 : ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) =
        (∑ v : Fin n, p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ))) +
        (∑ x : Fin n, (D.outDeg x : ℝ) * w x) := by
      have hsplit : ∀ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) =
          p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) + ∑ x ∈ D.outNbrs v, α v x * (D.outDeg x : ℝ) := fun v => by
        have hpt : ∀ x : Fin n, α v x * ((D.outDeg v : ℝ) + (D.outDeg x : ℝ) - (T.outDeg v : ℝ)) =
            α v x * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) + α v x * (D.outDeg x : ℝ) := fun x => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hα_row_sum v]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      calc ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (D.outDeg x : ℝ)
          = ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then α v x * (D.outDeg x : ℝ) else 0 :=
              Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
        _ = ∑ x : Fin n, ∑ v : Fin n, if D.adj v x = true then α v x * (D.outDeg x : ℝ) else 0 := Finset.sum_comm
        _ = ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x * (D.outDeg x : ℝ) :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]; rfl
        _ = ∑ x : Fin n, (D.outDeg x : ℝ) * w x :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, mul_comm]
    have h3 : (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) - E =
        (∑ v : Fin n, p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ))) +
        (∑ x : Fin n, (D.outDeg x : ℝ) * w x) := by
      dsimp [E]
      have : (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) -
          (∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w x)) =
          ∑ v : Fin n, (p v * ((D.outDeg v : ℝ) - (T.outDeg v : ℝ)) + (D.outDeg v : ℝ) * w v) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [this, Finset.sum_add_distrib]
    linarith
  have hS_upper : S ≤ (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + (outNbrNonadjSum D : ℝ) / 3 := by
    have hper : ∀ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (s_cnt v x : ℝ) ≤
        (p v) ^ 2 / 2 + (nonadjPairCount D (D.outNbrs v) : ℝ) / 3 := fun v => by
      rw [← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
      have hs_le : ∀ i : Fin (D.outNbrs v).card, (s_cnt v (ord v i).1 : ℝ) ≤
          (i.val : ℝ) + ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 := fun i => by
        have hnat : s_cnt v (ord v i).1 ≤ i.val + ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0 := by
          have hs_eq : s_cnt v (ord v i).1 = ∑ j : Fin (D.outNbrs v).card,
              if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0 := by
            dsimp [s_cnt]
            have hf : D.outNbrs v ∩ D.outNbrs (ord v i).1 =
                (D.outNbrs v).filter fun y => D.adj (ord v i).1 y = true := by
              ext y; simp [OrientedDigraph.outNbrs]
            rw [hf, Finset.card_filter, ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
          rw [hs_eq]
          have hpt : ∀ j : Fin (D.outNbrs v).card,
              (if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) ≤
              (if j.val < i.val then 1 else 0) +
              (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) := fun j => by
            rcases lt_trichotomy j.val i.val with hlt | heq | hgt
            · simp [hlt, show ¬i.val < j.val by omega]; split_ifs <;> omega
            · have hij : i = j := Fin.ext heq.symm
              subst hij; simp [D.irrefl]
            · simp [hgt, show ¬j.val < i.val by omega]
          have hlt_c : (∑ j : Fin (D.outNbrs v).card, if j.val < i.val then 1 else 0) = i.val := by
            rw [← Finset.card_filter]
            have hbij : (Finset.univ.filter fun j : Fin (D.outNbrs v).card => j.val < i.val).card =
                (Finset.univ : Finset (Fin i.val)).card :=
              Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun k _ => ⟨⟨k.val, lt_trans k.isLt i.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
            rw [hbij, Finset.card_fin]
          calc ∑ j, (if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0)
              ≤ ∑ j, ((if j.val < i.val then 1 else 0) +
                  (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0)) :=
                Finset.sum_le_sum fun j _ => hpt j
            _ = _ := by rw [Finset.sum_add_distrib, hlt_c]
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR; exact hR
      calc ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * (s_cnt v (ord v i).1 : ℝ)
          ≤ ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * ((i.val : ℝ) +
              ∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs_le i) (hα_bounds v _).1
        _ = (∑ i, (i.val : ℝ) * α v (ord v i).1) +
            ∑ i, α v (ord v i).1 * ∑ j,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ ≤ (p v) ^ 2 / 2 + ∑ i, ∑ j,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 := by
              refine add_le_add (hα_rank_bound v) (Finset.sum_le_sum fun i _ => ?_)
              have hnn : 0 ≤ ∑ j : Fin (D.outNbrs v).card,
                  if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
              calc α v (ord v i).1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hα_bounds v _).2 hnn
                _ = _ := one_mul _
        _ ≤ (p v) ^ 2 / 2 + (nonadjPairCount D (D.outNbrs v) : ℝ) / 3 := by
              have hcR := (Nat.cast_le (α := ℝ)).mpr (hord_cost v)
              push_cast at hcR; linarith
    calc S ≤ ∑ v : Fin n, ((p v) ^ 2 / 2 + (nonadjPairCount D (D.outNbrs v) : ℝ) / 3) :=
          Finset.sum_le_sum fun v _ => hper v
      _ = (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + (outNbrNonadjSum D : ℝ) / 3 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
          unfold outNbrNonadjSum; push_cast; ring
  have hSG_upper : S + G ≤ (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + 4 * (outNbrNonadjSum D : ℝ) / 3 := by
    have hper : ∀ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * ((s_cnt v x : ℝ) + (g_cnt v x : ℝ)) ≤
        (p v) ^ 2 / 2 + 4 * (nonadjPairCount D (D.outNbrs v) : ℝ) / 3 := fun v => by
      rw [← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
      have hcnt_le : ∀ i : Fin (D.outNbrs v).card, (s_cnt v (ord v i).1 : ℝ) + (g_cnt v (ord v i).1 : ℝ) ≤
          (i.val : ℝ) +
          (∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
          (∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
              D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0) := fun i => by
        have hnat : s_cnt v (ord v i).1 + g_cnt v (ord v i).1 ≤ i.val +
            (∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
            (∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) := by
          have hs_eq : s_cnt v (ord v i).1 = ∑ j : Fin (D.outNbrs v).card,
              if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0 := by
            dsimp [s_cnt]
            have hf : D.outNbrs v ∩ D.outNbrs (ord v i).1 =
                (D.outNbrs v).filter fun y => D.adj (ord v i).1 y = true := by
              ext y; simp [OrientedDigraph.outNbrs]
            rw [hf, Finset.card_filter, ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
          have hg_eq : g_cnt v (ord v i).1 = ∑ j : Fin (D.outNbrs v).card,
              if j ≠ i ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0 := by
            dsimp [g_cnt]
            rw [Finset.card_filter, ← Finset.sum_coe_sort (D.outNbrs v), ← Equiv.sum_comp (ord v)]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hne : (ord v j).1 ≠ (ord v i).1 ↔ j ≠ i :=
              ⟨fun h he => h (by rw [he]), fun h he => h ((ord v).injective (Subtype.ext he))⟩
            simp only [hne]
          rw [hs_eq, hg_eq, ← Finset.sum_add_distrib]
          have hpt : ∀ j : Fin (D.outNbrs v).card,
              (if D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
              (if j ≠ i ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) ≤
              (if j.val < i.val then 1 else 0) +
              (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
              (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) := fun j => by
            rcases lt_trichotomy j.val i.val with hlt | heq | hgt
            · simp only [hlt, ↓reduceIte, show ¬i.val < j.val by omega, false_and, add_zero]
              by_cases ha : D.adj (ord v i).1 (ord v j).1 = true
              · simp [ha]
              · simp [ha]; split_ifs <;> omega
            · have hij : j = i := Fin.ext heq
              subst hij; simp [D.irrefl]
            · have hne : j ≠ i := fun h => by rw [h] at hgt; omega
              simp only [hgt, hne, ne_eq, not_false_eq_true, true_and, show ¬j.val < i.val by omega, ↓reduceIte, zero_add]
              exact le_rfl
          have hlt_c : (∑ j : Fin (D.outNbrs v).card, if j.val < i.val then 1 else 0) = i.val := by
            rw [← Finset.card_filter]
            have hbij : (Finset.univ.filter fun j : Fin (D.outNbrs v).card => j.val < i.val).card =
                (Finset.univ : Finset (Fin i.val)).card :=
              Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun k _ => ⟨⟨k.val, lt_trans k.isLt i.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
            rw [hbij, Finset.card_fin]
          calc _ ≤ ∑ j, ((if j.val < i.val then 1 else 0) +
                (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then 1 else 0) +
                (if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0)) :=
                Finset.sum_le_sum fun j _ => hpt j
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlt_c]
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR; exact hR
      have hgap_ord : (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
              D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
          nonadjPairCount D (D.outNbrs v) := by
        have h2 : 2 * (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
            if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
              D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
          2 * nonadjPairCount D (D.outNbrs v) := by
          rw [two_mul_nonadjPairCount]
          unfold orderedNonadjCount
          have hsw : (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
            ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
              if j.val < i.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              by_cases h1 : j.val < i.val <;> by_cases h2 : D.adj (ord v i).1 (ord v j).1 = false <;>
                by_cases h3 : D.adj (ord v j).1 (ord v i).1 = false <;> simp [h1, h2, h3]
          have hcomb : (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) +
              (∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                if j.val < i.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
              ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                if i ≠ j ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0 := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rcases lt_trichotomy i.val j.val with h1 | h2 | h3
            · have hne : i ≠ j := fun h => by rw [h] at h1; omega
              by_cases ha : D.adj (ord v i).1 (ord v j).1 = false ∧ D.adj (ord v j).1 (ord v i).1 = false <;>
                simp [h1, hne, show ¬j.val < i.val by omega, ha]
            · have heq : i = j := Fin.ext h2; subst heq; simp
            · have hne : i ≠ j := fun h => by rw [h] at h3; omega
              by_cases ha : D.adj (ord v i).1 (ord v j).1 = false ∧ D.adj (ord v j).1 (ord v i).1 = false <;>
                simp [h3, hne, show ¬i.val < j.val by omega, ha]
          have heq_ord : ∑ i : Fin (D.outNbrs v).card, ∑ j : Fin (D.outNbrs v).card,
                (if i ≠ j ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) =
              ∑ u ∈ D.outNbrs v, ∑ x ∈ D.outNbrs v,
                (if u ≠ x ∧ D.adj u x = false ∧ D.adj x u = false then 1 else 0) := by
            calc _ = ∑ i, ∑ j, (if (ord v i).1 ≠ (ord v j).1 ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                    D.adj (ord v j).1 (ord v i).1 = false then 1 else 0) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    by_cases hij : i = j
                    · subst hij; simp
                    · have hne : (ord v i).1 ≠ (ord v j).1 := fun h => hij ((ord v).injective (Subtype.ext h))
                      simp [hij, hne]
              _ = ∑ u : D.outNbrs v, ∑ x : D.outNbrs v,
                    (if u.1 ≠ x.1 ∧ D.adj u.1 x.1 = false ∧ D.adj x.1 u.1 = false then 1 else 0) := by
                  rw [Equiv.sum_comp (ord v) (fun u : D.outNbrs v => ∑ j : Fin (D.outNbrs v).card,
                    if u.1 ≠ (ord v j).1 ∧ D.adj u.1 (ord v j).1 = false ∧
                      D.adj (ord v j).1 u.1 = false then 1 else 0)]
                  exact Finset.sum_congr rfl fun u _ =>
                    Equiv.sum_comp (ord v) (fun x : D.outNbrs v =>
                      if u.1 ≠ x.1 ∧ D.adj u.1 x.1 = false ∧ D.adj x.1 u.1 = false then 1 else 0)
              _ = _ := by
                  rw [Finset.sum_coe_sort (D.outNbrs v) (fun u => ∑ x : D.outNbrs v,
                    if u ≠ x.1 ∧ D.adj u x.1 = false ∧ D.adj x.1 u = false then 1 else 0)]
                  exact Finset.sum_congr rfl fun u _ =>
                    Finset.sum_coe_sort (D.outNbrs v) (fun x =>
                      if u ≠ x ∧ D.adj u x = false ∧ D.adj x u = false then 1 else 0)
          omega
        omega
      calc ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * ((s_cnt v (ord v i).1 : ℝ) + (g_cnt v (ord v i).1 : ℝ))
          ≤ ∑ i : Fin (D.outNbrs v).card, α v (ord v i).1 * ((i.val : ℝ) +
              (∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
              (∑ j : Fin (D.outNbrs v).card,
                if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                  D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcnt_le i) (hα_bounds v _).1
        _ = (∑ i, (i.val : ℝ) * α v (ord v i).1) +
            (∑ i, α v (ord v i).1 * ∑ j,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
            (∑ i, α v (ord v i).1 * ∑ j,
              if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 2; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ ≤ (p v) ^ 2 / 2 +
            (∑ i, ∑ j, if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0) +
            (∑ i, ∑ j, if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
              D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0) := by
              refine add_le_add (add_le_add (hα_rank_bound v) (Finset.sum_le_sum fun i _ => ?_))
                (Finset.sum_le_sum fun i _ => ?_)
              · have hnn : 0 ≤ ∑ j : Fin (D.outNbrs v).card,
                    if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = true then (1 : ℝ) else 0 :=
                  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
                calc α v (ord v i).1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hα_bounds v _).2 hnn
                  _ = _ := one_mul _
              · have hnn : 0 ≤ ∑ j : Fin (D.outNbrs v).card,
                    if i.val < j.val ∧ D.adj (ord v i).1 (ord v j).1 = false ∧
                      D.adj (ord v j).1 (ord v i).1 = false then (1 : ℝ) else 0 :=
                  Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
                calc α v (ord v i).1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hα_bounds v _).2 hnn
                  _ = _ := one_mul _
        _ ≤ (p v) ^ 2 / 2 + 4 * (nonadjPairCount D (D.outNbrs v) : ℝ) / 3 := by
              have hcR := (Nat.cast_le (α := ℝ)).mpr (hord_cost v)
              push_cast at hcR
              have hgR := congrArg (Nat.cast (R := ℝ)) hgap_ord
              push_cast at hgR
              linarith
    have hSG_eq : S + G = ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * ((s_cnt v x : ℝ) + (g_cnt v x : ℝ)) := by
      dsimp [S, G]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hSG_eq]
    calc _ ≤ ∑ v : Fin n, ((p v) ^ 2 / 2 + 4 * (nonadjPairCount D (D.outNbrs v) : ℝ) / 3) :=
          Finset.sum_le_sum fun v _ => hper v
      _ = (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) + 4 * (outNbrNonadjSum D : ℝ) / 3 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
          unfold outNbrNonadjSum; push_cast; ring
  have hL_upper : L ≤ ∑ x : Fin n, (w x * ((D.outDeg x : ℝ) - 1 / 2) - (w x) ^ 2 / 2) := by
    have hL_sw : L = ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x * (l_cnt v x : ℝ) := by
      dsimp [L]
      calc ∑ v : Fin n, ∑ x ∈ D.outNbrs v, α v x * (l_cnt v x : ℝ)
          = ∑ v : Fin n, ∑ x : Fin n, if D.adj v x = true then α v x * (l_cnt v x : ℝ) else 0 :=
              Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
        _ = ∑ x : Fin n, ∑ v : Fin n, if D.adj v x = true then α v x * (l_cnt v x : ℝ) else 0 := Finset.sum_comm
        _ = ∑ x : Fin n, ∑ v ∈ D.inNbrs x, α v x * (l_cnt v x : ℝ) :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]; rfl
    rw [hL_sw]
    refine Finset.sum_le_sum fun x _ => ?_
    let eI : Fin (D.inNbrs x).card ≃ D.inNbrs x := (D.inNbrs x).equivFin.symm
    let Hx : OrientedDigraph (D.inNbrs x).card := inducedDigraph D fun i => (eI i).1
    let αx : Fin (D.inNbrs x).card → ℝ := fun i => α (eI i).1 x
    have hbd := weighted_outDeg_concave_bound36 Hx αx
      (fun i => (hα_bounds _ _).1) (fun i => (hα_bounds _ _).2)
    have hwx_eq : ∑ i : Fin (D.inNbrs x).card, αx i = w x := by
      dsimp [αx, w]
      rw [Equiv.sum_comp eI (fun u : D.inNbrs x => α u.1 x),
        Finset.sum_coe_sort (D.inNbrs x) (fun v => α v x)]
    have hdeg_eq : ∀ i : Fin (D.inNbrs x).card, Hx.outDeg i = l_cnt (eI i).1 x := fun i => by
      dsimp [Hx, l_cnt, OrientedDigraph.outDeg, OrientedDigraph.outNbrs, inducedDigraph]
      exact Finset.card_bij (fun j _ => (eI j).1)
        (fun j hj => Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eI j).2⟩)
        (fun a _ b _ h => eI.injective (Subtype.ext h))
        (fun y hy => ⟨eI.symm ⟨y, (Finset.mem_inter.mp hy).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩,
          by simp⟩)
    have hsum_eq : ∑ v ∈ D.inNbrs x, α v x * (l_cnt v x : ℝ) =
        ∑ i : Fin (D.inNbrs x).card, αx i * (Hx.outDeg i : ℝ) := by
      rw [← Finset.sum_coe_sort (D.inNbrs x), ← Equiv.sum_comp eI]
      exact Finset.sum_congr rfl fun i _ => by rw [hdeg_eq i]
    have hcard_eq : ((D.inNbrs x).card : ℝ) = (D.outDeg x : ℝ) := by exact_mod_cast (hEul x).symm
    rw [hsum_eq, ← hcard_eq, ← hwx_eq]; exact hbd
  have hSGL : S + G + L = ∑ v : Fin n, p v * ((D.outDeg v : ℝ) - 1) := by
    dsimp [S, G, L]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hv : D.outDeg v = 0
    · have hemp : D.outNbrs v = ∅ := Finset.card_eq_zero.mp hv
      have hpv0 : p v = 0 := le_antisymm (by simpa [hv] using hpd v) (hp0 v)
      simp [hemp, hpv0]
    · calc ∑ x ∈ D.outNbrs v, (α v x * (s_cnt v x : ℝ) + α v x * (g_cnt v x : ℝ) + α v x * (l_cnt v x : ℝ))
          = ∑ x ∈ D.outNbrs v, α v x * ((D.outDeg v : ℝ) - 1) :=
              Finset.sum_congr rfl fun x hx => by
                have hid := hslg_id v x hx
                have hR : (s_cnt v x : ℝ) + (l_cnt v x : ℝ) + (g_cnt v x : ℝ) = (D.outDeg v : ℝ) - 1 := by
                  have h1 := congrArg (Nat.cast (R := ℝ)) hid
                  push_cast at h1; rw [Nat.cast_sub (by omega : 1 ≤ D.outDeg v), Nat.cast_one] at h1
                  exact h1
                linear_combination α v x * hR
        _ = p v * ((D.outDeg v : ℝ) - 1) := by rw [← Finset.sum_mul, hα_row_sum v]
  have hEq5 : E + (1 / 2 : ℝ) * (∑ x : Fin n, ((w x) ^ 2 - (p x) ^ 2)) ≤
      (4 / 3 : ℝ) * (outNbrNonadjSum D : ℝ) + (1 / 2 : ℝ) * (∑ v : Fin n, p v) := by
    have hL_exp : ∑ x : Fin n, (w x * ((D.outDeg x : ℝ) - 1 / 2) - (w x) ^ 2 / 2) =
        (∑ x : Fin n, (D.outDeg x : ℝ) * w x) - (1 / 2 : ℝ) * (∑ x : Fin n, w x) -
          (1 / 2 : ℝ) * (∑ x : Fin n, (w x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hSGL_exp : ∑ v : Fin n, p v * ((D.outDeg v : ℝ) - 1) =
        (∑ v : Fin n, (D.outDeg v : ℝ) * p v) - ∑ v : Fin n, p v := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun v _ => by ring
    have hE_exp : E = (∑ x : Fin n, (D.outDeg x : ℝ) * p x) - ∑ x : Fin n, (D.outDeg x : ℝ) * w x := by
      dsimp [E]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsq_exp : ∑ x : Fin n, ((w x) ^ 2 - (p x) ^ 2) =
        (∑ x : Fin n, (w x) ^ 2) - ∑ x : Fin n, (p x) ^ 2 := Finset.sum_sub_distrib _ _
    linarith [hSG_upper, hL_upper, hSGL, hL_exp, hSGL_exp, hE_exp, hsq_exp, hw_sum]
  exact ⟨w, hw_bounds, hw_sum, by linarith, hEq5⟩

/-- **Upgraded Averaged Two-Orientation Selection Bound (`1 / 3` FAS, `V54` §4.2):** -/
theorem eulerian_qfree4_averaged_selection_bound_third {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hEul : D.IsEulerian)
    (p : Fin n → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hpd : ∀ v, p v ≤ (D.outDeg v : ℝ)) :
    ∃ (w₁ w₂ : Fin n → ℝ),
      (∀ x, 0 ≤ w₁ x ∧ w₁ x ≤ (D.outDeg x : ℝ)) ∧
      (∀ x, 0 ≤ w₂ x ∧ w₂ x ≤ (D.outDeg x : ℝ)) ∧
      (∑ x : Fin n, w₁ x = ∑ v : Fin n, p v) ∧
      (∑ x : Fin n, w₂ x = ∑ v : Fin n, p v) ∧
      (let E₁ : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₁ x)
       let E₂ : ℝ := ∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₂ x)
       (∑ v : Fin n, (p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - (p v) ^ 2 / 2)) ≤
         (outNbrNonadjSum D : ℝ) / 3 + (E₁ + E₂) / 2 ∧
       E₁ + (1 / 2 : ℝ) * (∑ x : Fin n, ((w₁ x) ^ 2 - (p x) ^ 2)) ≤
         (4 / 3 : ℝ) * (outNbrNonadjSum D : ℝ) + (1 / 2 : ℝ) * (∑ v : Fin n, p v) ∧
       E₂ + (1 / 2 : ℝ) * (∑ x : Fin n, ((w₂ x) ^ 2 - (p x) ^ 2)) ≤
         (4 / 3 : ℝ) * (outNbrNonadjSum D : ℝ) + (1 / 2 : ℝ) * (∑ v : Fin n, p v)) := by
  obtain ⟨T, hM⟩ := qfree4_exists_host_tournament D hfree
  have hM_rev : IsTriangleFreeMarking T.rev D.rev :=
    ⟨fun u v huv => (hM.1 v u huv.symm),
     fun u v h => hM.2.1 v u h,
     fun u v w h1 h2 h3 ⟨ha1, ha2⟩ => hM.2.2 w v u h2 h1 h3 ⟨ha2, ha1⟩⟩
  have hEul_rev : D.rev.IsEulerian := fun v => (hEul v).symm
  have hdeg_rev : ∀ v : Fin n, D.rev.outDeg v = D.outDeg v := fun v => (hEul v).symm
  obtain ⟨w₁, hw1_b, hw1_s, h1_eq2, h1_eq5⟩ :=
    eulerian_qfree4_orientation_selection_bounds_third T D hM hEul p hp0 hpd
  obtain ⟨w₂, hw2_b, hw2_s, h2_eq2, h2_eq5⟩ :=
    eulerian_qfree4_orientation_selection_bounds_third T.rev D.rev hM_rev hEul_rev p hp0
      (fun v => by rw [hdeg_rev v]; exact hpd v)
  simp_rw [hdeg_rev, eulerian_outNbrNonadjSum_rev D hEul] at hw2_b h2_eq2 h2_eq5
  have ht_sum : ∀ v : Fin n, (T.outDeg v : ℝ) + (T.rev.outDeg v : ℝ) ≤ (n : ℝ) := fun v => by
    have hdj : Disjoint (T.outNbrs v) (T.inNbrs v) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have := T.antisymm v u (Finset.mem_filter.mp h1).2
        rw [(Finset.mem_filter.mp h2).2] at this; cases this
    have hle : T.outDeg v + T.inDeg v ≤ n := by
      change (T.outNbrs v).card + (T.inNbrs v).card ≤ n
      rw [← Finset.card_union_of_disjoint hdj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hR := (Nat.cast_le (α := ℝ)).mpr hle
    push_cast at hR; exact hR
  have havg : (∑ v : Fin n, (p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - (p v) ^ 2 / 2)) ≤
      (outNbrNonadjSum D : ℝ) / 3 +
        ((∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₁ x)) +
         (∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₂ x))) / 2 := by
    have hstep : 2 * (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2)) ≤
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.outDeg v : ℝ))) +
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (T.rev.outDeg v : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => by nlinarith [ht_sum v, hp0 v]
    have hsub : ∑ v : Fin n, (p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - (p v) ^ 2 / 2) =
        (∑ v : Fin n, p v * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2)) -
          (1 / 2 : ℝ) * (∑ v : Fin n, (p v) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]; ring
    linarith [hstep, h1_eq2, h2_eq2, hsub]
  exact ⟨w₁, w₂, hw1_b, hw2_b, hw1_s, hw2_s, havg, h1_eq5, h2_eq5⟩

/-- **Upgraded Unconditional Doubly `d`-Regular `QFree(4)` World Record (`V54` Thm 4.1):**
    Every nonempty doubly `d`-regular `4`-cycle-free oriented digraph on `n` vertices satisfies
    `d < ((9 + √3) / 39) * n ≈ 0.275181 n` (strictly beating Module 33's `5n / 18 ≈ 0.277778 n`). -/
theorem doublyRegular_qfree4_lt_nine_add_sqrt3_div_39 {n d : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hregOut : ∀ v : Fin n, D.outDeg v = d) (hregIn : ∀ v : Fin n, D.inDeg v = d) :
    (d : ℝ) < ((9 + Real.sqrt 3) / 39) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hq : 4 * d ≤ n
  · have h1 : (d : ℝ) ≤ (n : ℝ) / 4 := by
      have : (4 * d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq
      linarith
    have hs : (3 / 4 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  · push Not at hq
    have hEul : D.IsEulerian := fun v => by
      change D.outDeg v = D.inDeg v; rw [hregOut v, hregIn v]
    have hd_half : (d : ℝ) ≤ (n : ℝ) / 2 := by
      have h0 : D.outDeg ⟨0, hn⟩ + D.inDeg ⟨0, hn⟩ ≤ n - 1 := by
        have hdj : Disjoint (D.outNbrs ⟨0, hn⟩) (D.inNbrs ⟨0, hn⟩) :=
          Finset.disjoint_left.mpr fun u h1 h2 => by
            have := D.antisymm _ _ (Finset.mem_filter.mp h1).2
            rw [(Finset.mem_filter.mp h2).2] at this; cases this
        have hsub : D.outNbrs ⟨0, hn⟩ ∪ D.inNbrs ⟨0, hn⟩ ⊆ Finset.univ.erase ⟨0, hn⟩ := by
          intro u hu
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rintro rfl
          rcases Finset.mem_union.mp hu with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
          · have := (Finset.mem_filter.mp h2).2; rw [D.irrefl] at this; cases this
        change (D.outNbrs ⟨0, hn⟩).card + (D.inNbrs ⟨0, hn⟩).card ≤ n - 1
        rw [← Finset.card_union_of_disjoint hdj]
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      rw [hregOut ⟨0, hn⟩, hregIn ⟨0, hn⟩] at h0
      have hR : (2 * d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ n)
      linarith
    have hd_gt : (n : ℝ) < 4 * (d : ℝ) := by exact_mod_cast hq
    let p0 : ℝ := 2 * (d : ℝ) - (n : ℝ) / 2
    have hp0_nn : 0 ≤ p0 := by dsimp [p0]; linarith
    have hp0_le : p0 ≤ (d : ℝ) := by dsimp [p0]; linarith
    obtain ⟨w₁, w₂, _, _, hw1_s, hw2_s, havg, _, _⟩ :=
      eulerian_qfree4_averaged_selection_bound_third D hfree hEul (fun _ => p0) (fun _ => hp0_nn)
        (fun v => by rw [hregOut v]; exact hp0_le)
    have hE1 : ∑ x : Fin n, (D.outDeg x : ℝ) * (p0 - w₁ x) = 0 := by
      simp_rw [hregOut, ← Finset.mul_sum, Finset.sum_sub_distrib, hw1_s, sub_self, mul_zero]
    have hE2 : ∑ x : Fin n, (D.outDeg x : ℝ) * (p0 - w₂ x) = 0 := by
      simp_rw [hregOut, ← Finset.mul_sum, Finset.sum_sub_distrib, hw2_s, sub_self, mul_zero]
    have hM_ge : 3 * (n : ℝ) * p0 ^ 2 ≤ 2 * (outNbrNonadjSum D : ℝ) := by
      have hphi : ∑ v : Fin n, (p0 * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - p0 ^ 2 / 2) =
          (n : ℝ) * p0 ^ 2 / 2 := by
        calc ∑ v : Fin n, (p0 * (2 * (D.outDeg v : ℝ) - (n : ℝ) / 2) - p0 ^ 2 / 2)
            = ∑ _v : Fin n, (p0 ^ 2 / 2) := Finset.sum_congr rfl fun v _ => by
                rw [hregOut v]; dsimp [p0]; ring
          _ = (n : ℝ) * p0 ^ 2 / 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      linarith [havg, hE1, hE2, hphi]
    have hcnt := eulerian_qfree4_marked_neighborhood_count D hfree hEul
    have hD_eq : ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2 = (n : ℝ) * (d : ℝ) ^ 2 := by simp [hregOut]
    have harc_eq : (arcCount D : ℝ) = (n : ℝ) * (d : ℝ) := by
      rw [arcCount_eq_sum_outDeg36]; simp [hregOut]
    rw [hD_eq, harc_eq] at hcnt
    have hquad_neg : 39 * (d : ℝ) ^ 2 - 18 * (d : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 < 0 := by
      have h1 : 12 * ((n : ℝ) * (d : ℝ) ^ 2 + 3 * (n : ℝ) * p0 ^ 2) < (n : ℝ) ^ 3 := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith [hcnt, hM_ge, hn_pos, hd_nn]
      have h2 : 12 * ((n : ℝ) * (d : ℝ) ^ 2 + 3 * (n : ℝ) * p0 ^ 2) - (n : ℝ) ^ 3 =
          4 * (n : ℝ) * (39 * (d : ℝ) ^ 2 - 18 * (d : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2) := by
        dsimp [p0]; ring
      nlinarith
    have hsq : (39 * (d : ℝ) - 9 * (n : ℝ)) ^ 2 < (Real.sqrt 3 * (n : ℝ)) ^ 2 := by
      have hfac : (39 * (d : ℝ) - 9 * (n : ℝ)) ^ 2 - 3 * (n : ℝ) ^ 2 =
          39 * (39 * (d : ℝ) ^ 2 - 18 * (d : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2) := by ring
      have hrt : (Real.sqrt 3 * (n : ℝ)) ^ 2 = 3 * (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hpos_rhs : 0 < Real.sqrt 3 * (n : ℝ) := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hn_pos
    have hlin : 39 * (d : ℝ) - 9 * (n : ℝ) < Real.sqrt 3 * (n : ℝ) := by nlinarith
    linarith

/-- Upgraded exact quadratic-root density constant
    `ρ_{1/3} = (3888 + √2864451) / 19950 ≈ 0.2797227524 < 7 / 25`. -/
noncomputable def eulerianTwentyEightTwentyFifthsRho : ℝ :=
  (3888 + Real.sqrt 2864451) / 19950

lemma eulerianTwentyEightTwentyFifthsRho_gt_z0 :
    (2797 / 10000 : ℝ) < eulerianTwentyEightTwentyFifthsRho := by
  unfold eulerianTwentyEightTwentyFifthsRho
  have hs : (338403 / 200 : ℝ) < Real.sqrt 2864451 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 338403 / 200)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma eulerianTwentyEightTwentyFifthsRho_lt_seven_twentyfifths :
    eulerianTwentyEightTwentyFifthsRho < 7 / 25 := by
  unfold eulerianTwentyEightTwentyFifthsRho
  have hs : Real.sqrt 2864451 < 1698 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1698)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma four_mul_eulerianTwentyEightTwentyFifthsRho_eq :
    4 * eulerianTwentyEightTwentyFifthsRho = 2 * (3888 + Real.sqrt 2864451) / 9975 := by
  unfold eulerianTwentyEightTwentyFifthsRho; ring

lemma four_mul_eulerianTwentyEightTwentyFifthsRho_lt_twentyEight_twentyFifths :
    4 * eulerianTwentyEightTwentyFifthsRho < 28 / 25 := by
  linarith [eulerianTwentyEightTwentyFifthsRho_lt_seven_twentyfifths]

/-- Pointwise `Δ`-preserving low-degree correction inequality (`V54` §4.2, Eq. 4.2) at
    `h_0 = 11 / 50, c_0 = 48 / 13, z_0 = 2797 / 10000`. -/
private lemma low_degree_correction_pt_third (dv d n wv : ℝ)
    (hn0 : 0 ≤ n) (hd_ge : 2797 * n / 10000 ≤ d) (hw0 : 0 ≤ wv) (hw_le : wv ≤ dv) :
    let h : ℝ := 11 * n / 50
    let c0 : ℝ := 48 / 13
    let m : ℝ := n / 2
    let pv : ℝ := max 0 (dv - h)
    let tpv : ℝ := max 0 (h - dv)
    let phi : ℝ → ℝ := fun x => x * (2 * dv - m) - x ^ 2 / 2
    phi (dv - h) - phi pv ≤ (wv - pv - c0 * (d - dv)) ^ 2 / (2 * c0) + tpv * wv / c0 := by
  intro h c0 m pv tpv phi
  by_cases hdv : h ≤ dv
  · have hpv : pv = dv - h := max_eq_right (by linarith)
    rw [hpv, sub_self]
    have htp0 : 0 ≤ tpv := le_max_left _ _
    have hc_pos : (0 : ℝ) < c0 := by dsimp [c0]; norm_num
    exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg htp0 hw0) hc_pos.le)
  · let t : ℝ := h - dv
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have hpv : pv = 0 := max_eq_left (by linarith)
    have htpv : tpv = t := max_eq_right ht_pos.le
    let g : ℝ := d - h
    let Δ : ℝ := c0 * g - h
    have hΔ_nn : 0 ≤ Δ := by dsimp [Δ, c0, g, h]; linarith
    have hR_id : (wv - pv - c0 * (d - dv)) ^ 2 / (2 * c0) + tpv * wv / c0 =
        t * (g + t) - t ^ 2 / (2 * c0) + (wv - (c0 * g + (c0 - 1) * t)) ^ 2 / (2 * c0) := by
      rw [hpv, htpv]; dsimp [g, t, c0]; ring
    have hneg : wv - (c0 * g + (c0 - 1) * t) ≤ -(Δ + c0 * t) := by
      have hw_t : wv ≤ h - t := by dsimp [t]; linarith
      dsimp [Δ]; linarith
    have hpos_sum : 0 ≤ Δ + c0 * t := by
      have : 0 < c0 * t := by dsimp [c0]; linarith
      linarith
    have hsq_ge : (Δ + c0 * t) ^ 2 ≤ (wv - (c0 * g + (c0 - 1) * t)) ^ 2 := by nlinarith
    have hdiv : (Δ + c0 * t) ^ 2 / (2 * c0) ≤ (wv - (c0 * g + (c0 - 1) * t)) ^ 2 / (2 * c0) :=
      div_le_div_of_nonneg_right hsq_ge (by dsimp [c0]; norm_num)
    have hphi_eq : phi (dv - h) - phi pv = t * (m - 2 * h) + (3 / 2 : ℝ) * t ^ 2 := by
      rw [hpv]; dsimp [phi, t]; ring
    have hdiff : t * (g + t) - t ^ 2 / (2 * c0) + (Δ + c0 * t) ^ 2 / (2 * c0) -
        (t * (m - 2 * h) + (3 / 2 : ℝ) * t ^ 2) =
        Δ ^ 2 / (2 * c0) + t * ((c0 + 1) * d - c0 * h - m) +
          (1511 / 1248 : ℝ) * t ^ 2 := by
      dsimp [Δ, c0, g, m]; ring
    have hlin_nn : 0 ≤ (c0 + 1) * d - c0 * h - m := by dsimp [c0, h, m]; linarith
    have hΔsq_nn : 0 ≤ Δ ^ 2 / (2 * c0) := div_nonneg (sq_nonneg _) (by dsimp [c0]; norm_num)
    have htlin_nn : 0 ≤ t * ((c0 + 1) * d - c0 * h - m) := mul_nonneg ht_pos.le hlin_nn
    have htsq_nn : 0 ≤ (1511 / 1248 : ℝ) * t ^ 2 := by positivity
    rw [hphi_eq, hR_id]
    have h0 : 0 ≤ Δ ^ 2 / (2 * c0) + t * ((c0 + 1) * d - c0 * h - m) + (1511 / 1248 : ℝ) * t ^ 2 :=
      add_nonneg (add_nonneg hΔsq_nn htlin_nn) htsq_nn
    have h1 : t * (m - 2 * h) + (3 / 2 : ℝ) * t ^ 2 ≤
        t * (g + t) - t ^ 2 / (2 * c0) + (Δ + c0 * t) ^ 2 / (2 * c0) :=
      sub_nonneg.mp (hdiff.symm ▸ h0)
    exact h1.trans (add_le_add le_rfl hdiv)

/-- Pure quadratic root inequality isolated for fast elaboration (`997500 z² - 388800 z + 30707 < 0`). -/
private lemma rho_third_quad_root_lt (z : ℝ) (hz : 2797 / 10000 ≤ z)
    (hpoly : (133 / 72 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 30707 / 540000 < 0) :
    z < eulerianTwentyEightTwentyFifthsRho := by
  unfold eulerianTwentyEightTwentyFifthsRho
  have hsq : (19950 * z - 3888) ^ 2 < 2864451 := by
    have hfac : (19950 * z - 3888) ^ 2 - 2864451 =
        215460000 * ((133 / 72 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 30707 / 540000) := by ring
    linarith
  have hpos : 0 ≤ 19950 * z - 3888 := by linarith
  have hrt : 19950 * z - 3888 < Real.sqrt 2864451 := by
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- **Upgraded Unconditional Unweighted Eulerian `QFree(4)` Density Bound (`V54` Thm 4.2(1)):**
    Every nonempty Eulerian `4`-cycle-free oriented digraph on `n` vertices satisfies
    `|A(D)| < ((3888 + √2864451) / 19950) * n² < (7 / 25) * n²`. -/
theorem unweighted_eulerian_qfree4_arcs_lt_rho_third {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4) (hEul : D.IsEulerian) :
    (arcCount D : ℝ) < eulerianTwentyEightTwentyFifthsRho * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let d : ℝ := (arcCount D : ℝ) / (n : ℝ)
  have hnd : (n : ℝ) * d = (arcCount D : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hsum_deg : ∑ v : Fin n, (D.outDeg v : ℝ) = (n : ℝ) * d := by
    rw [hnd, arcCount_eq_sum_outDeg36]; push_cast; rfl
  by_cases hd_small : d < 2797 * (n : ℝ) / 10000
  · have hlt := eulerianTwentyEightTwentyFifthsRho_gt_z0
    have hmul : (n : ℝ) * d < eulerianTwentyEightTwentyFifthsRho * (n : ℝ) ^ 2 := by nlinarith
    rwa [hnd] at hmul
  · push Not at hd_small
    let h : ℝ := 11 * (n : ℝ) / 50
    let c0 : ℝ := 48 / 13
    let m : ℝ := (n : ℝ) / 2
    let p : Fin n → ℝ := fun v => max (0 : ℝ) ((D.outDeg v : ℝ) - h)
    let tp : Fin n → ℝ := fun v => max (0 : ℝ) (h - (D.outDeg v : ℝ))
    have hp0 : ∀ v, 0 ≤ p v := fun v => le_max_left _ _
    have hpd : ∀ v, p v ≤ (D.outDeg v : ℝ) := fun v =>
      max_le (Nat.cast_nonneg _) (by dsimp [h]; linarith)
    obtain ⟨w₁, w₂, hw1_b, hw2_b, hw1_s, hw2_s, havg, h1_eq5, h2_eq5⟩ :=
      eulerian_qfree4_averaged_selection_bound_third D hfree hEul p hp0 hpd
    let Dsq : ℝ := ∑ v : Fin n, (D.outDeg v : ℝ) ^ 2
    let V : ℝ := Dsq - (n : ℝ) * d ^ 2
    have hV_eq : V = ∑ v : Fin n, ((D.outDeg v : ℝ) - d) ^ 2 := by
      have hexp : ∑ v : Fin n, ((D.outDeg v : ℝ) - d) ^ 2 =
          Dsq - 2 * d * (∑ v : Fin n, (D.outDeg v : ℝ)) + (n : ℝ) * d ^ 2 := by
        dsimp [Dsq]; simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          show ∀ v : Fin n, 2 * (D.outDeg v : ℝ) * d = 2 * d * (D.outDeg v : ℝ) from fun _ => by ring,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hexp, hsum_deg]; dsimp [V]; ring
    have hV_nn : 0 ≤ V := by rw [hV_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    let M : ℝ := (outNbrNonadjSum D : ℝ)
    let P : ℝ := ∑ v : Fin n, p v
    have hP_le : P ≤ (n : ℝ) * d := by
      dsimp [P]; rw [← hsum_deg]; exact Finset.sum_le_sum fun v _ => hpd v
    let phi (v : Fin n) (x : ℝ) : ℝ := x * (2 * (D.outDeg v : ℝ) - m) - x ^ 2 / 2
    have hcorr : ∀ (w : Fin n → ℝ),
        (∀ v, 0 ≤ w v ∧ w v ≤ (D.outDeg v : ℝ)) →
        (∑ v : Fin n, w v = P) →
        (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
          (1 / 2 : ℝ) * (∑ v : Fin n, ((w v) ^ 2 - (p v) ^ 2)) ≤ (4 / 3 : ℝ) * M + (1 / 2 : ℝ) * P →
        (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
          (∑ v : Fin n, (phi v ((D.outDeg v : ℝ) - h) - phi v (p v))) ≤
          c0 * V / 2 + ((4 / 3 : ℝ) * M + (1 / 2 : ℝ) * P) / c0 := by
      intro w hw_b hw_s heq5
      let u : Fin n → ℝ := fun v => w v - p v
      let R : Fin n → ℝ := fun v => (u v - c0 * (d - (D.outDeg v : ℝ))) ^ 2 / (2 * c0) + tp v * w v / c0
      have hu_sum : ∑ v : Fin n, u v = 0 := by
        dsimp [u]; rw [Finset.sum_sub_distrib, hw_s]; exact sub_self P
      have h5' : ∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v) ≤ (4 / 3 : ℝ) * M + (1 / 2 : ℝ) * P := by
        have hrew : ∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v) =
            (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
            (1 / 2 : ℝ) * (∑ v : Fin n, ((w v) ^ 2 - (p v) ^ 2)) := by
          have hzero : h * ∑ v : Fin n, (p v - w v) = 0 := by
            rw [Finset.sum_sub_distrib, hw_s, sub_self, mul_zero]
          have hpt : ∀ v : Fin n,
              ((u v) ^ 2 / 2 + tp v * w v) =
              (D.outDeg v : ℝ) * (p v - w v) + (1 / 2 : ℝ) * ((w v) ^ 2 - (p v) ^ 2) -
                h * (p v - w v) := fun v => by
            dsimp [u, p, tp]
            by_cases hdv : h ≤ (D.outDeg v : ℝ)
            · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
            · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          calc ∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v)
              = ∑ v : Fin n, ((D.outDeg v : ℝ) * (p v - w v) + (1 / 2 : ℝ) * ((w v) ^ 2 - (p v) ^ 2) -
                  h * (p v - w v)) := Finset.sum_congr rfl fun v _ => hpt v
            _ = (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) +
                (1 / 2 : ℝ) * (∑ v : Fin n, ((w v) ^ 2 - (p v) ^ 2)) -
                h * ∑ v : Fin n, (p v - w v) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = _ := by rw [hzero, sub_zero]
        linarith
      have h6 : (∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)) + ∑ v : Fin n, R v ≤
          c0 * V / 2 + ((4 / 3 : ℝ) * M + (1 / 2 : ℝ) * P) / c0 := by
        have hE_eq : ∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v) =
            ∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v := by
          have hdu : d * ∑ v : Fin n, u v = 0 := by rw [hu_sum, mul_zero]
          calc ∑ v : Fin n, (D.outDeg v : ℝ) * (p v - w v)
              = ∑ v : Fin n, ((d - (D.outDeg v : ℝ)) * u v - d * u v) :=
                  Finset.sum_congr rfl fun v _ => by dsimp [u]; ring
            _ = (∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v) - d * ∑ v : Fin n, u v := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = ∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v := by rw [hdu, sub_zero]
        have hcomp : (∑ v : Fin n, (d - (D.outDeg v : ℝ)) * u v) + ∑ v : Fin n, R v =
            c0 * V / 2 + (∑ v : Fin n, ((u v) ^ 2 / 2 + tp v * w v)) / c0 := by
          rw [hV_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [R, c0]; ring
        have hc_pos : (0 : ℝ) < c0 := by dsimp [c0]; norm_num
        have hdiv := div_le_div_of_nonneg_right h5' hc_pos.le
        linarith
      have h7 : ∀ v : Fin n, phi v ((D.outDeg v : ℝ) - h) - phi v (p v) ≤ R v := fun v =>
        low_degree_correction_pt_third (D.outDeg v : ℝ) d (n : ℝ) (w v) hn_pos.le hd_small (hw_b v).1 (hw_b v).2
      have h7_sum : ∑ v : Fin n, (phi v ((D.outDeg v : ℝ) - h) - phi v (p v)) ≤ ∑ v : Fin n, R v :=
        Finset.sum_le_sum fun v _ => h7 v
      linarith
    have hc1 := hcorr w₁ hw1_b hw1_s h1_eq5
    have hc2 := hcorr w₂ hw2_b hw2_s h2_eq5
    have hphi_sum : ∑ v : Fin n, phi v ((D.outDeg v : ℝ) - h) =
        (3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2) := by
      have hpt : ∀ v : Fin n, phi v ((D.outDeg v : ℝ) - h) =
          (3 / 2 : ℝ) * (D.outDeg v : ℝ) ^ 2 - (m + h) * (D.outDeg v : ℝ) + (m * h - h ^ 2 / 2) :=
        fun v => by dsimp [phi]; ring
      calc ∑ v : Fin n, phi v ((D.outDeg v : ℝ) - h)
          = ∑ v : Fin n, ((3 / 2 : ℝ) * (D.outDeg v : ℝ) ^ 2 - (m + h) * (D.outDeg v : ℝ) + (m * h - h ^ 2 / 2)) :=
              Finset.sum_congr rfl fun v _ => hpt v
        _ = (3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_deg]
    have hsub_phi : (∑ v : Fin n, phi v (p v)) +
        ∑ v : Fin n, (phi v ((D.outDeg v : ℝ) - h) - phi v (p v)) =
        ∑ v : Fin n, phi v ((D.outDeg v : ℝ) - h) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    have hcomb : (3 / 2 : ℝ) * Dsq - (m + h) * ((n : ℝ) * d) + (n : ℝ) * (m * h - h ^ 2 / 2) ≤
        (25 / 36 : ℝ) * M + (24 / 13 : ℝ) * V + (13 / 96 : ℝ) * ((n : ℝ) * d) := by
      have havg' : ∑ v : Fin n, phi v (p v) ≤ M / 3 +
          ((∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₁ x)) +
           (∑ x : Fin n, (D.outDeg x : ℝ) * (p x - w₂ x))) / 2 := havg
      have hnum : c0 * V / 2 + ((4 / 3 : ℝ) * M + (1 / 2 : ℝ) * P) / c0 =
          (24 / 13 : ℝ) * V + (13 / 36 : ℝ) * M + (13 / 96 : ℝ) * P := by dsimp [c0]; ring
      rw [hnum] at hc1 hc2
      linarith [havg', hc1, hc2, hsub_phi, hphi_sum, hP_le]
    have hcnt := eulerian_qfree4_marked_neighborhood_count D hfree hEul
    have hcnt' : 12 * (Dsq + (n : ℝ) * d + 2 * M) ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
      rw [← hnd] at hcnt; exact hcnt
    let z : ℝ := d / (n : ℝ)
    have hd_eq : d = (n : ℝ) * z := (mul_div_cancel₀ d hn_pos.ne').symm
    have hpoly_le : (n : ℝ) ^ 3 * ((133 / 72 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 30707 / 540000) +
        V / 936 + (61 / 288 : ℝ) * ((n : ℝ) * d) + (25 / 864 : ℝ) * (n : ℝ) ≤ 0 := by
      have hDsq_eq : Dsq = V + (n : ℝ) * d ^ 2 := by dsimp [V]; ring
      have h2 : (25 / 864 : ℝ) * (12 * (Dsq + (n : ℝ) * d + 2 * M)) ≤
          (25 / 864 : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by linarith [hcnt']
      have hid : ((3 / 2 : ℝ) * (V + (n : ℝ) * ((n : ℝ) * z) ^ 2) -
            ((n : ℝ) / 2 + 11 * (n : ℝ) / 50) * ((n : ℝ) * ((n : ℝ) * z)) +
            (n : ℝ) * ((n : ℝ) / 2 * (11 * (n : ℝ) / 50) - (11 * (n : ℝ) / 50) ^ 2 / 2)) -
          ((25 / 36 : ℝ) * M + (24 / 13 : ℝ) * V + (13 / 96 : ℝ) * ((n : ℝ) * ((n : ℝ) * z))) +
          ((25 / 864 : ℝ) * (12 * (V + (n : ℝ) * ((n : ℝ) * z) ^ 2 + (n : ℝ) * ((n : ℝ) * z) + 2 * M)) -
            (25 / 864 : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) =
          (n : ℝ) ^ 3 * ((133 / 72 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 30707 / 540000) +
          V / 936 + (61 / 288 : ℝ) * ((n : ℝ) * ((n : ℝ) * z)) + (25 / 864 : ℝ) * (n : ℝ) := by ring
      dsimp only [m, h] at hcomb
      rw [hDsq_eq] at hcomb h2
      rw [hd_eq] at hcomb h2 ⊢
      linarith
    have hnd_nn : 0 ≤ (n : ℝ) * d := by rw [hnd]; exact Nat.cast_nonneg _
    have hpoly_neg : (133 / 72 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 30707 / 540000 < 0 := by
      have hlt : (n : ℝ) ^ 3 * ((133 / 72 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 30707 / 540000) < 0 := by
        linarith [hpoly_le, hV_nn, hnd_nn, hn_pos]
      have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      nlinarith
    have hz_ge : (2797 / 10000 : ℝ) ≤ z := by
      change (2797 / 10000 : ℝ) ≤ d / (n : ℝ)
      rw [le_div_iff₀ hn_pos]; linarith
    have hz_lt : z < eulerianTwentyEightTwentyFifthsRho := rho_third_quad_root_lt z hz_ge hpoly_neg
    have hmul : (n : ℝ) ^ 2 * z < eulerianTwentyEightTwentyFifthsRho * (n : ℝ) ^ 2 := by
      rw [mul_comm ((n : ℝ) ^ 2) z]
      exact mul_lt_mul_of_pos_right hz_lt (sq_pos_of_pos hn_pos)
    have hEq : (n : ℝ) ^ 2 * z = (arcCount D : ℝ) := by rw [← hnd, hd_eq]; ring
    rwa [hEq] at hmul

/-- **Step 1 of Upgraded Weighted Lift (`V54` Thm 4.2(2)):**
    Every weighted-Eulerian `QFree(4)` oriented digraph satisfies
    `wᵀ A w ≤ ρ_{1/3} = (3888 + √2864451) / 19950`. -/
theorem weightedEulerian_qfree4_quad_le_rho_third {n : ℕ} (_hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j ≤ eulerianTwentyEightTwentyFifthsRho := by
  by_contra hgt
  push Not at hgt
  have heul' : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * w j = ∑ j : Fin n, D.adjMat j i * w j :=
    fun i => by rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs, heul i]
  let gap : ℝ := (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) - eulerianTwentyEightTwentyFifthsRho
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := gap / (4 * (n : ℝ) ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
  obtain ⟨q, hq_nn, hq_sum, hq_eul, hq_close⟩ :=
    rat_eulerian_dense_in_real_eulerian D w hw_nn hw_sum heul' hε_pos
  have hdiff_adj : |(∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) -
      (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ))| ≤ 2 * (n : ℝ) ^ 2 * ε := by
    simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin n, |∑ j : Fin n, (w i * D.adjMat i j * w j - (q i : ℝ) * D.adjMat i j * (q j : ℝ))| :=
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
                      rw [← abs_mul]; congr 1; ring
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
  have hq_gt : eulerianTwentyEightTwentyFifthsRho < ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := by
    have h2 : 2 * (n : ℝ) ^ 2 * ε < gap := by
      have hden_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 + 1 := by positivity
      calc 2 * (n : ℝ) ^ 2 * ε = (2 * (n : ℝ) ^ 2) * (gap / (4 * (n : ℝ) ^ 2 + 1)) := rfl
        _ < (4 * (n : ℝ) ^ 2 + 1) * (gap / (4 * (n : ℝ) ^ 2 + 1)) :=
            mul_lt_mul_of_pos_right (by nlinarith) hε_pos
        _ = gap := mul_div_cancel₀ gap hden_pos.ne'
    linarith [(abs_le.mp hdiff_adj).2]
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < q i
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ i : Fin n, q i = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (not_lt.mp fun hlt => by
        have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm) (hq_nn i)
    linarith
  let s : ℕ := S.card
  let eS : Fin s ≃ S := S.equivFin.symm
  let emb : Fin s → Fin n := fun i => (eS i).val
  let DS : OrientedDigraph s := inducedDigraph D emb
  have hDS_free : ¬DS.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe D emb hfree
  have hq_out : ∀ i : Fin n, i ∉ S → q i = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hq_nn i)
  have hq_pos : ∀ i : Fin s, 0 < q (emb i) := fun i => (Finset.mem_filter.mp (eS i).property).2
  let M : ℕ := ∏ i : Fin s, (q (emb i)).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (q (emb i)).den_pos
  let a : Fin s → ℕ := fun i => (q (emb i) * (M : ℚ)).num.toNat
  have ha_eq : ∀ i : Fin s, (a i : ℚ) = q (emb i) * (M : ℚ) := fun i => by
    have hdvd : ((q (emb i)).den : ℤ) ∣ (M : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem (fun j : Fin s => (q (emb j)).den) (Finset.mem_univ i)
    have hmul_int : q (emb i) * (M : ℚ) =
        ((q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) : ℤ) := by
      have hM_split : (M : ℤ) = ((q (emb i)).den : ℤ) * ((M : ℤ) / ((q (emb i)).den : ℤ)) :=
        (Int.mul_ediv_cancel' hdvd).symm
      have hM_q : (M : ℚ) = ((q (emb i)).den : ℚ) * (((M : ℤ) / ((q (emb i)).den : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hM_split
      conv_lhs => rw [← Rat.num_div_den (q (emb i))]
      rw [hM_q]
      have hdn : ((q (emb i)).den : ℚ) ≠ 0 := by exact_mod_cast (q (emb i)).den_ne_zero
      field_simp [hdn]; push_cast; ring
    have hnn_int : 0 ≤ (q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) := by
      have : 0 ≤ q (emb i) * (M : ℚ) := mul_nonneg (hq_pos i).le (by exact_mod_cast Nat.zero_le M)
      rw [hmul_int] at this; exact_mod_cast this
    simp only [a, hmul_int, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnn_int
  have hsum_a : ∑ i : Fin s, a i = M := by
    have hQ_sum : ∑ i : Fin s, q (emb i) = 1 := by
      calc ∑ i : Fin s, q (emb i) = ∑ u : S, q u.val := Equiv.sum_comp eS (fun u : S => q u.val)
        _ = ∑ i ∈ S, q i := Finset.sum_coe_sort S q
        _ = ∑ i : Fin n, q i := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq_out i hi
        _ = 1 := hq_sum
    have hQ : ((∑ i : Fin s, a i : ℕ) : ℚ) = (M : ℚ) := by
      push_cast; simp_rw [ha_eq, ← Finset.sum_mul, hQ_sum, one_mul]
    exact_mod_cast hQ
  have ha_eul : ∀ i : Fin s,
      (∑ j : Fin s, if DS.adj i j = true then a j else 0) =
        ∑ j : Fin s, if DS.adj j i = true then a j else 0 := fun i => by
    have hi := hq_eul (emb i)
    have hL : (∑ j : Fin s, if DS.adj i j = true then (a j : ℚ) else 0) =
        (M : ℚ) * ∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j := by
      have h1 : ∀ j : Fin s, (if DS.adj i j = true then (a j : ℚ) else 0) =
          (M : ℚ) * ((if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * q (emb j)) := fun j => by
        rw [ha_eq j]; change (if D.adj (emb i) (emb j) = true then _ else _) = _; split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]; congr 1
      calc ∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * q (emb j)
          = ∑ u : S, (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val :=
              Equiv.sum_comp eS (fun u : S => (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val)
        _ = ∑ j ∈ S, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
              Finset.sum_coe_sort S (fun j => (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j)
        _ = ∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
              Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hR : (∑ j : Fin s, if DS.adj j i = true then (a j : ℚ) else 0) =
        (M : ℚ) * ∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j := by
      have h1 : ∀ j : Fin s, (if DS.adj j i = true then (a j : ℚ) else 0) =
          (M : ℚ) * ((if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * q (emb j)) := fun j => by
        rw [ha_eq j]; change (if D.adj (emb j) (emb i) = true then _ else _) = _; split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]; congr 1
      calc ∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * q (emb j)
          = ∑ u : S, (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val :=
              Equiv.sum_comp eS (fun u : S => (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val)
        _ = ∑ j ∈ S, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
              Finset.sum_coe_sort S (fun j => (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j)
        _ = ∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
              Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hQ : ((∑ j : Fin s, if DS.adj i j = true then a j else 0 : ℕ) : ℚ) =
        ((∑ j : Fin s, if DS.adj j i = true then a j else 0 : ℕ) : ℚ) := by
      have hL' : ((∑ j : Fin s, if DS.adj i j = true then a j else 0 : ℕ) : ℚ) =
          ∑ j : Fin s, if DS.adj i j = true then (a j : ℚ) else 0 := by
        push_cast; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      have hR' : ((∑ j : Fin s, if DS.adj j i = true then a j else 0 : ℕ) : ℚ) =
          ∑ j : Fin s, if DS.adj j i = true then (a j : ℚ) else 0 := by
        push_cast; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hL', hR', hL, hR, hi]
    exact_mod_cast hQ
  let B0 : OrientedDigraph (∑ i : Fin s, a i) := indepBlowup DS a
  have hB0_free : ¬B0.hasDirectedCycleLe 4 := indepBlowup_not_hasDirectedCycleLe DS a hDS_free
  let eB : Fin (∑ i : Fin s, a i) ≃ Σ i : Fin s, Fin (a i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  have hB0_eul : B0.IsEulerian := fun u => by
    have hOut : B0.outDeg u = ∑ j : Fin s, if DS.adj (eB u).1 j = true then a j else 0 := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs; rw [Finset.card_filter]
      dsimp only [B0, indepBlowup]
      calc ∑ v : Fin (∑ i, a i), (if DS.adj (eB u).1 (eB v).1 = true then 1 else 0)
          = ∑ p : Σ j : Fin s, Fin (a j), (if DS.adj (eB u).1 p.1 = true then 1 else 0) :=
              Equiv.sum_comp eB (fun p => if DS.adj (eB u).1 p.1 = true then 1 else 0)
        _ = ∑ j : Fin s, ∑ _x : Fin (a j), (if DS.adj (eB u).1 j = true then 1 else 0) := Fintype.sum_sigma _
        _ = _ := Finset.sum_congr rfl fun j _ => by simp
    have hIn : B0.inDeg u = ∑ j : Fin s, if DS.adj j (eB u).1 = true then a j else 0 := by
      unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs; rw [Finset.card_filter]
      dsimp only [B0, indepBlowup]
      calc ∑ v : Fin (∑ i, a i), (if DS.adj (eB v).1 (eB u).1 = true then 1 else 0)
          = ∑ p : Σ j : Fin s, Fin (a j), (if DS.adj p.1 (eB u).1 = true then 1 else 0) :=
              Equiv.sum_comp eB (fun p => if DS.adj p.1 (eB u).1 = true then 1 else 0)
        _ = ∑ j : Fin s, ∑ _x : Fin (a j), (if DS.adj j (eB u).1 = true then 1 else 0) := Fintype.sum_sigma _
        _ = _ := Finset.sum_congr rfl fun j _ => by simp
    change B0.outDeg u = B0.inDeg u; rw [hOut, hIn, ha_eul]
  have hB0_arcs : (arcCount B0 : ℝ) =
      (M : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := by
    have hnat : arcCount B0 = ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then a i * a j else 0 := by
      rw [arcCount_eq_sum_ite]; dsimp only [B0, indepBlowup]
      calc ∑ u : Fin (∑ i, a i), ∑ v : Fin (∑ i, a i), (if DS.adj (eB u).1 (eB v).1 = true then 1 else 0)
          = ∑ p : Σ i : Fin s, Fin (a i), ∑ r : Σ j : Fin s, Fin (a j),
              (if DS.adj p.1 r.1 = true then 1 else 0) := by
              rw [Equiv.sum_comp eB (fun p => ∑ v, if DS.adj p.1 (eB v).1 = true then 1 else 0)]
              exact Finset.sum_congr rfl fun p _ =>
                Equiv.sum_comp eB (fun r => if DS.adj p.1 r.1 = true then 1 else 0)
        _ = ∑ i : Fin s, ∑ _x : Fin (a i), ∑ j : Fin s, ∑ _y : Fin (a j),
              (if DS.adj i j = true then 1 else 0) := by
              rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _
        _ = ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then a i * a j else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hnat]; push_cast
    have haR : ∀ i : Fin s, (a i : ℝ) = (q (emb i) : ℝ) * (M : ℝ) := fun i => by exact_mod_cast ha_eq i
    have hterm : ∀ i j : Fin s,
        (if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
        (M : ℝ) ^ 2 * ((q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)) := fun i j => by
      rw [haR i, haR j]; change (if D.adj (emb i) (emb j) = true then _ else _) = _
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    calc ∑ i : Fin s, ∑ j : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)
        = ∑ i : Fin s, ∑ j : Fin n, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
            Finset.sum_congr rfl fun i _ => by
              calc _ = ∑ u : S, (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ) :=
                      Equiv.sum_comp eS (fun u : S => (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ))
                _ = ∑ j ∈ S, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
                      Finset.sum_coe_sort S (fun j => (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ))
                _ = _ := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
      _ = ∑ j : Fin n, ∑ i : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
            Finset.sum_congr rfl fun j _ => by
              calc _ = ∑ u : S, (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ) :=
                      Equiv.sum_comp eS (fun u : S => (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ))
                _ = ∑ i ∈ S, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
                      Finset.sum_coe_sort S (fun i => (q i : ℝ) * D.adjMat i j * (q j : ℝ))
                _ = _ := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hq_out i hi]
      _ = ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := Finset.sum_comm
  have hB0_lt := unweighted_eulerian_qfree4_arcs_lt_rho_third (by rw [hsum_a]; exact hM_pos) B0 hB0_free hB0_eul
  rw [hB0_arcs, hsum_a] at hB0_lt
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  nlinarith

private def lexProdDigraph36 {n₁ n₂ : ℕ} (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂) :
    OrientedDigraph (n₁ * n₂) where
  adj := fun x y =>
    let p := finProdFinEquiv.symm x
    let r := finProdFinEquiv.symm y
    if p.1 = r.1 then D₂.adj p.2 r.2 else D₁.adj p.1 r.1
  irrefl := fun x => by simp [D₂.irrefl]
  antisymm := fun x y hxy => by
    by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · simp only [h, ↓reduceIte] at hxy; simp only [h.symm, ↓reduceIte]; exact D₂.antisymm _ _ hxy
    · simp only [h, ↓reduceIte] at hxy; simp only [Ne.symm h, ↓reduceIte]; exact D₁.antisymm _ _ hxy

private lemma lexProdDigraph36_not_hasDirectedCycleLe {n₁ n₂ q : ℕ}
    (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂)
    (h1 : ¬D₁.hasDirectedCycleLe q) (h2 : ¬D₂.hasDirectedCycleLe q) :
    ¬(lexProdDigraph36 D₁ D₂).hasDirectedCycleLe q := by
  have hdich : ∀ (k : ℕ) (x y : Fin (n₁ * n₂)), (lexProdDigraph36 D₁ D₂).hasWalk k x y →
      ((finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 ∧
        D₂.hasWalk k (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
        D₁.hasWalk r (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1) := by
    intro k; induction k with
    | zero => intro x y h; change x = y at h; subst h; exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
        intro x y ⟨z, hxz, hzy⟩
        have ih' := ih z y hzy
        by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1
        · simp only [lexProdDigraph36, h, ↓reduceIte] at hxz
          rcases ih' with ⟨hzy_eq, hzy_w⟩ | ⟨r, hr1, hrk, hw⟩
          · exact Or.inl ⟨h.trans hzy_eq, (finProdFinEquiv.symm z).2, hxz, hzy_w⟩
          · exact Or.inr ⟨r, hr1, by omega, h ▸ hw⟩
        · simp only [lexProdDigraph36, h, ↓reduceIte] at hxz
          rcases ih' with ⟨hzy_eq, _⟩ | ⟨r, hr1, hrk, hw⟩
          · exact Or.inr ⟨1, le_rfl, by omega, (finProdFinEquiv.symm y).1, hzy_eq ▸ hxz, rfl⟩
          · exact Or.inr ⟨r + 1, by omega, by omega, (finProdFinEquiv.symm z).1, hxz, hw⟩
  rintro ⟨k, hk1, hkq, x, hx⟩
  rcases hdich k x x hx with ⟨_, hw2⟩ | ⟨r, hr1, hrk, hw1⟩
  · exact h2 ⟨k, hk1, hkq, (finProdFinEquiv.symm x).2, hw2⟩
  · exact h1 ⟨r, hr1, by omega, (finProdFinEquiv.symm x).1, hw1⟩

/-- **Upgraded Unconditional All-`n` Weighted-Eulerian `CH(4)` World Record (`V54` Thm 4.2(2)):**
    For every nonempty finite `4`-cycle-free oriented digraph `D` and every Eulerian probability
    vector `w ∈ Δ_n` (`A w = Aᵀ w`):
    `4 wᵀ A w ≤ (2 (3888 + √2864451) / 9975) (1 - ‖w‖₂²) ≈ 1.118891 (1 - ‖w‖₂²) < (28 / 25) (1 - ‖w‖₂²)`,
    strictly beating Module 33 (`1.124490 < 9 / 8`) and Module 25 (`2 / √3 ≈ 1.1547`). -/
theorem weightedEulerian_qfree4_twentyEight_twentyFifths_bound {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤
      (2 * (3888 + Real.sqrt 2864451) / 9975) * (1 - ∑ i : Fin n, (w i) ^ 2) := by
  let a : ℝ := ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j
  let s : ℝ := ∑ i : Fin n, (w i) ^ 2
  have hs_le : s ≤ 1 := by
    calc s ≤ ∑ i : Fin n, w i := Finset.sum_le_sum fun i _ => by
          have hle1 : w i ≤ 1 := by
            rw [← hw_sum]; exact Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)
          nlinarith [hw_nn i]
      _ = 1 := hw_sum
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  by_cases hs1 : s = 1
  · have hzero : ∑ i : Fin n, w i * (1 - w i) = 0 := by
      have : ∑ i : Fin n, w i * (1 - w i) = (∑ i : Fin n, w i) - ∑ i : Fin n, (w i) ^ 2 := by
        simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
      linarith
    have h01 : ∀ i : Fin n, w i = 0 ∨ w i = 1 := fun i => by
      have hterm : w i * (1 - w i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
          have hj1 : w j ≤ 1 := by
            rw [← hw_sum]; exact Finset.single_le_sum (fun k _ => hw_nn k) (Finset.mem_univ j)
          nlinarith [hw_nn j]).mp hzero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hterm with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have ha0 : a = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i = j
      · subst hij; simp [D.adjMat_diag]
      · rcases h01 i with hi0 | hi1
        · simp [hi0]
        · rcases h01 j with hj0 | hj1
          · simp [hj0]
          · exfalso
            have hge2 : w i + w j ≤ ∑ k : Fin n, w k := by
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin n)))
                fun k _ _ => hw_nn k
              rw [Finset.sum_pair hij] at hle; exact hle
            linarith
    change 4 * a ≤ (2 * (3888 + Real.sqrt 2864451) / 9975) * (1 - s)
    rw [ha0, hs1]; simp
  · have hs_lt : s < 1 := lt_of_le_of_ne hs_le hs1
    have hiter : ∀ r : ℕ, ∃ (m : ℕ), 0 < m ∧ ∃ (E : OrientedDigraph m) (v : Fin m → ℝ),
        ¬E.hasDirectedCycleLe 4 ∧
        (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
        (∀ i, ∑ j ∈ E.outNbrs i, v j = ∑ j ∈ E.inNbrs i, v j) ∧
        (∑ i, ∑ j, v i * E.adjMat i j * v j = a * ∑ k ∈ Finset.range (r + 1), s ^ k) := by
      intro r; induction r with
      | zero => exact ⟨n, hn, D, w, hfree, hw_nn, hw_sum, heul, by simp [a]⟩
      | succ r ih =>
          obtain ⟨m, hm, E, v, hE_free, hv_nn, hv_sum, hv_eul, hv_quad⟩ := ih
          let P := lexProdDigraph36 D E
          let pv : Fin (n * m) → ℝ := fun x => w (finProdFinEquiv.symm x).1 * v (finProdFinEquiv.symm x).2
          have hpv_nn : ∀ x, 0 ≤ pv x := fun x => mul_nonneg (hw_nn _) (hv_nn _)
          have hpv_sum : ∑ x : Fin (n * m), pv x = 1 := by
            dsimp [pv]
            rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m => w p.1 * v p.2),
              Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, hv_sum, mul_one]; exact hw_sum
          have hpv_eul : ∀ x : Fin (n * m), ∑ y ∈ P.outNbrs x, pv y = ∑ y ∈ P.inNbrs x, pv y := fun x => by
            let p := finProdFinEquiv.symm x
            have hOut : ∑ y ∈ P.outNbrs x, pv y =
                w p.1 * (∑ b ∈ E.outNbrs p.2, v b) + ∑ a1 ∈ D.outNbrs p.1, w a1 := by
              calc ∑ y ∈ P.outNbrs x, pv y
                  = ∑ y : Fin (n * m), if P.adj x y = true then pv y else 0 := by rw [← Finset.sum_filter]; rfl
                _ = ∑ r : Fin n × Fin m,
                      if (if p.1 = r.1 then E.adj p.2 r.2 else D.adj p.1 r.1) = true then w r.1 * v r.2 else 0 := by
                      dsimp only [P, lexProdDigraph36, pv]
                      exact Equiv.sum_comp finProdFinEquiv.symm
                        (fun r : Fin n × Fin m =>
                          if (if p.1 = r.1 then E.adj p.2 r.2 else D.adj p.1 r.1) = true then w r.1 * v r.2 else 0)
                _ = ∑ a1 : Fin n, ∑ b : Fin m,
                      if (if p.1 = a1 then E.adj p.2 b else D.adj p.1 a1) = true then w a1 * v b else 0 :=
                      Fintype.sum_prod_type _
                _ = ∑ a1 : Fin n, (if a1 = p.1 then w p.1 * ∑ b ∈ E.outNbrs p.2, v b
                      else if D.adj p.1 a1 = true then w a1 else 0) :=
                      Finset.sum_congr rfl fun a1 _ => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp only [↓reduceIte, Finset.mul_sum]; rw [← Finset.sum_filter]; rfl
                        · have hne : p.1 ≠ a1 := Ne.symm ha1
                          simp only [ha1, hne, ↓reduceIte]
                          by_cases hd : D.adj p.1 a1 = true
                          · simp only [hd, ↓reduceIte, ← Finset.mul_sum, hv_sum, mul_one]
                          · simp [hd]
                _ = w p.1 * (∑ b ∈ E.outNbrs p.2, v b) + ∑ a1 ∈ D.outNbrs p.1, w a1 := by
                      have hsplit : ∀ a1 : Fin n,
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.outNbrs p.2, v b
                           else if D.adj p.1 a1 = true then w a1 else 0) =
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.outNbrs p.2, v b else 0) +
                          (if D.adj p.1 a1 = true then w a1 else 0) := fun a1 => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp [D.irrefl]
                        · simp [ha1]
                      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p.1]
                      simp only [Finset.mem_univ, ↓reduceIte]; congr 1; rw [← Finset.sum_filter]; rfl
            have hIn : ∑ y ∈ P.inNbrs x, pv y =
                w p.1 * (∑ b ∈ E.inNbrs p.2, v b) + ∑ a1 ∈ D.inNbrs p.1, w a1 := by
              calc ∑ y ∈ P.inNbrs x, pv y
                  = ∑ y : Fin (n * m), if P.adj y x = true then pv y else 0 := by rw [← Finset.sum_filter]; rfl
                _ = ∑ r : Fin n × Fin m,
                      if (if r.1 = p.1 then E.adj r.2 p.2 else D.adj r.1 p.1) = true then w r.1 * v r.2 else 0 := by
                      dsimp only [P, lexProdDigraph36, pv]
                      exact Equiv.sum_comp finProdFinEquiv.symm
                        (fun r : Fin n × Fin m =>
                          if (if r.1 = p.1 then E.adj r.2 p.2 else D.adj r.1 p.1) = true then w r.1 * v r.2 else 0)
                _ = ∑ a1 : Fin n, ∑ b : Fin m,
                      if (if a1 = p.1 then E.adj b p.2 else D.adj a1 p.1) = true then w a1 * v b else 0 :=
                      Fintype.sum_prod_type _
                _ = ∑ a1 : Fin n, (if a1 = p.1 then w p.1 * ∑ b ∈ E.inNbrs p.2, v b
                      else if D.adj a1 p.1 = true then w a1 else 0) :=
                      Finset.sum_congr rfl fun a1 _ => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp only [↓reduceIte, Finset.mul_sum]; rw [← Finset.sum_filter]; rfl
                        · simp only [ha1, ↓reduceIte]
                          by_cases hd : D.adj a1 p.1 = true
                          · simp only [hd, ↓reduceIte, ← Finset.mul_sum, hv_sum, mul_one]
                          · simp [hd]
                _ = w p.1 * (∑ b ∈ E.inNbrs p.2, v b) + ∑ a1 ∈ D.inNbrs p.1, w a1 := by
                      have hsplit : ∀ a1 : Fin n,
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.inNbrs p.2, v b
                           else if D.adj a1 p.1 = true then w a1 else 0) =
                          (if a1 = p.1 then w p.1 * ∑ b ∈ E.inNbrs p.2, v b else 0) +
                          (if D.adj a1 p.1 = true then w a1 else 0) := fun a1 => by
                        by_cases ha1 : a1 = p.1
                        · subst ha1; simp [D.irrefl]
                        · simp [ha1]
                      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p.1]
                      simp only [Finset.mem_univ, ↓reduceIte]; congr 1; rw [← Finset.sum_filter]; rfl
            rw [hOut, hIn, hv_eul p.2, heul p.1]
          have hpv_quad : ∑ x : Fin (n * m), ∑ y : Fin (n * m), pv x * P.adjMat x y * pv y =
              a * ∑ k ∈ Finset.range (r + 2), s ^ k := by
            have hstep : ∑ x : Fin (n * m), ∑ y : Fin (n * m), pv x * P.adjMat x y * pv y =
                a + s * ∑ i : Fin m, ∑ j : Fin m, v i * E.adjMat i j * v j := by
              calc _ = ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
                    (w p.1 * v p.2) * (if (if p.1 = q.1 then E.adj p.2 q.2 else D.adj p.1 q.1) = true then (1 : ℝ) else 0) *
                      (w q.1 * v q.2) := by
                    dsimp only [pv, P, lexProdDigraph36, OrientedDigraph.adjMat, Matrix.of_apply]
                    rw [Equiv.sum_comp finProdFinEquiv.symm
                      (fun p : Fin n × Fin m => ∑ y : Fin (n * m),
                        (w p.1 * v p.2) *
                        (if (if p.1 = (finProdFinEquiv.symm y).1 then E.adj p.2 (finProdFinEquiv.symm y).2
                            else D.adj p.1 (finProdFinEquiv.symm y).1) = true then (1 : ℝ) else 0) *
                        (w (finProdFinEquiv.symm y).1 * v (finProdFinEquiv.symm y).2))]
                    exact Finset.sum_congr rfl fun p _ => Equiv.sum_comp finProdFinEquiv.symm
                      (fun q : Fin n × Fin m =>
                        (w p.1 * v p.2) *
                        (if (if p.1 = q.1 then E.adj p.2 q.2 else D.adj p.1 q.1) = true then (1 : ℝ) else 0) *
                        (w q.1 * v q.2))
                _ = ∑ i1 : Fin n, ∑ i2 : Fin m, ∑ j1 : Fin n, ∑ j2 : Fin m,
                    (w i1 * v i2) * (if (if i1 = j1 then E.adj i2 j2 else D.adj i1 j1) = true then (1 : ℝ) else 0) *
                      (w j1 * v j2) := by
                    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
                _ = ∑ i1 : Fin n, ∑ j1 : Fin n, ∑ i2 : Fin m, ∑ j2 : Fin m,
                    (w i1 * v i2) * (if (if i1 = j1 then E.adj i2 j2 else D.adj i1 j1) = true then (1 : ℝ) else 0) *
                      (w j1 * v j2) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i1 : Fin n, ∑ j1 : Fin n,
                    ((if i1 = j1 then (w i1) ^ 2 * ∑ i2 : Fin m, ∑ j2 : Fin m, v i2 * E.adjMat i2 j2 * v j2 else 0) +
                     w i1 * D.adjMat i1 j1 * w j1) :=
                    Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun j1 _ => by
                      by_cases h1 : i1 = j1
                      · subst h1
                        simp only [↓reduceIte, D.adjMat_diag, mul_zero, zero_mul, add_zero]
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ => ?_
                        simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
                      · simp only [h1, ↓reduceIte, zero_add]
                        have hf : ∀ i2 j2 : Fin m,
                            (w i1 * v i2) * (if D.adj i1 j1 = true then (1 : ℝ) else 0) * (w j1 * v j2) =
                            (w i1 * D.adjMat i1 j1 * w j1) * (v i2 * v j2) := fun i2 j2 => by
                          simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
                        simp_rw [hf, ← Finset.mul_sum, hv_sum, mul_one]; rw [hv_sum, mul_one]
                _ = s * (∑ i2 : Fin m, ∑ j2 : Fin m, v i2 * E.adjMat i2 j2 * v j2) + a := by
                    simp_rw [Finset.sum_add_distrib]; congr 1
                    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]; rfl
                _ = a + s * (∑ i2 : Fin m, ∑ j2 : Fin m, v i2 * E.adjMat i2 j2 * v j2) := add_comm _ _
            rw [hstep, hv_quad]
            have hgeom : ∑ k ∈ Finset.range (r + 2), s ^ k = 1 + s * ∑ k ∈ Finset.range (r + 1), s ^ k := by
              rw [Finset.sum_range_succ', pow_zero, add_comm]; congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => pow_succ' s k
            rw [hgeom]; ring
          exact ⟨n * m, Nat.mul_pos hn hm, P, pv,
            lexProdDigraph36_not_hasDirectedCycleLe D E hfree hE_free,
            hpv_nn, hpv_sum, hpv_eul, hpv_quad⟩
    have hbound_r : ∀ r : ℕ, a * (1 - s ^ (r + 1)) / (1 - s) ≤ eulerianTwentyEightTwentyFifthsRho := fun r => by
      obtain ⟨m, hm, E, v, hEf, hv_nn, hv_sum, hv_eul, hv_quad⟩ := hiter r
      have hle := weightedEulerian_qfree4_quad_le_rho_third hm E hEf v hv_nn hv_sum hv_eul
      rw [hv_quad] at hle
      have hgeom : (∑ k ∈ Finset.range (r + 1), s ^ k) = (1 - s ^ (r + 1)) / (1 - s) := by
        have h := geom_sum_mul s (r + 1)
        exact eq_div_of_mul_eq (by linarith) (by linarith)
      rw [hgeom, ← mul_div_assoc] at hle; exact hle
    have hlim : a / (1 - s) ≤ eulerianTwentyEightTwentyFifthsRho := by
      have htend : Filter.Tendsto (fun r : ℕ => a * (1 - s ^ (r + 1)) / (1 - s))
          Filter.atTop (nhds (a / (1 - s))) := by
        have hpow : Filter.Tendsto (fun r : ℕ => s ^ (r + 1)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hs_nn hs_lt).comp (Filter.tendsto_add_atTop_nat 1)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul a |>.div_const (1 - s)
      exact le_of_tendsto htend (Filter.Eventually.of_forall hbound_r)
    have hmul : a ≤ eulerianTwentyEightTwentyFifthsRho * (1 - s) := (div_le_iff₀ (by linarith)).mp hlim
    have h4 := four_mul_eulerianTwentyEightTwentyFifthsRho_eq
    change 4 * a ≤ (2 * (3888 + Real.sqrt 2864451) / 9975) * (1 - s)
    rw [← h4]; linarith

/-- **Strict `< 28 / 25` and Diagonal-Sum World-Record Corollaries (`V54` Thm 4.2(2)):**
    For every nonempty finite `4`-cycle-free oriented digraph `D` and every weighted-Eulerian
    probability law `w ∈ Δ_n`:
    1. `4 wᵀ A w ≤ (28 / 25) * (1 - ‖w‖₂²)` (and strictly `<` whenever `‖w‖₂² < 1`),
    2. `‖w‖₂² + 4 wᵀ A w < 28 / 25` unconditionally (improving `9 / 8 = 1.125` down to `< 1.12`)! -/
theorem weightedEulerian_qfree4_twentyEight_twentyFifths_strict_and_diag {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (w : Fin n → ℝ) (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) :
    (4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤
      (28 / 25 : ℝ) * (1 - ∑ i : Fin n, (w i) ^ 2)) ∧
    ((∑ i : Fin n, (w i) ^ 2) < 1 →
      4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) <
        (28 / 25 : ℝ) * (1 - ∑ i : Fin n, (w i) ^ 2)) ∧
    ((∑ i : Fin n, (w i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) < 28 / 25) := by
  have hbd := weightedEulerian_qfree4_twentyEight_twentyFifths_bound hn D hfree w hw_nn hw_sum heul
  have hlt := four_mul_eulerianTwentyEightTwentyFifthsRho_lt_twentyEight_twentyFifths
  have heq := four_mul_eulerianTwentyEightTwentyFifthsRho_eq
  have hgt1 : (1 : ℝ) < 4 * eulerianTwentyEightTwentyFifthsRho := by
    linarith [eulerianTwentyEightTwentyFifthsRho_gt_z0]
  have hs_le : ∑ i : Fin n, (w i) ^ 2 ≤ 1 := by
    calc ∑ i : Fin n, (w i) ^ 2 ≤ ∑ i : Fin n, w i := Finset.sum_le_sum fun i _ => by
          have h1 : w i ≤ 1 := by
            rw [← hw_sum]; exact Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)
          nlinarith [hw_nn i]
      _ = 1 := hw_sum
  have hs_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨by nlinarith, fun hs_lt => by nlinarith, by nlinarith⟩

end DATG.Capstone
