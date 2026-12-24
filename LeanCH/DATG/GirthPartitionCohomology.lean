/-
  LeanCH/DATG/GirthPartitionCohomology.lean
  Stage `§5.23` Modular Leaf Module #3 (Module 27) — All-`q` Girth-Partition
  Cohomology (`Ext #1` Thms 1, 2(2–3), 4, 8(1)), All-Length Complementary Hosts
  (`Astra DATG v12 §IV.1`), and the Walk-Observation Conditional-Variance
  Identity (`Astra DATG v12 Eq. 0.1`):

  - **Part 1 — All-`q` Girth-Partition Complex (`Ext #1 Thm 1`):**
    `girthPartition_fourCycle_top_strata`,
    `girthPartition_fourCycleDiagIncl_cumBall`,
    `girthPartition_fourCycleDiagIncl_distStratum`.
  - **Part 2 — Exact `QFree(4)` Cohomological Excess & Gen 2 ↔ Gen 5 Dictionary (`Ext #1 Thm 2(2–3)`):**
    `cycTwoStepRel`, `twoHoleCount`, `acycTwoStepCount`,
    `qfree4_C21_fourCycleDiagIncl`, `qfree4_M4_fourCycleDiagIncl`,
    `qfree4_C12_fourCycleDiagIncl`,
    `qfree4_excess_eq_C21_cohomology`, `qfree4_excess_eq_M4_cohomology`,
    `qfree3_H0_C12_iff_arc_closed_mul`.
  - **Part 3 — `FAS`-Deficit Hall Bound & Out-Regular Acyclic-Neighborhood Closure (`Ext #1 Thm 4`):**
    `c3free_outNbrs_fas_deficit_bound`,
    `dOutRegular_acyclicNbr_qfree4_four_arcs_le_sub_holes`.
  - **Part 4 — Universal `QFree(4)` Gap-Connectivity (`Ext #1 Thm 8(1)`):**
    `stronglyConnected_qfree4_gap_connected`.
  - **Part 5 — All-Length Complementary Hosts (`Astra DATG v12 §IV.1`):**
    `IsComplementaryHost`, `qfree_iff_exists_complementaryHost`.
  - **Part 6 — Walk-Observation Conditional-Variance Identity (`Astra DATG v12 Eq. 0.1`):**
    `walk_observation_covariance_decomp`, `walk_observation_refinement_mono`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQTower
import LeanCH.DATG.SixRegularCH4AndBHall

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.23C. All-`q` Girth-Partition Cohomology, `FAS`-Deficit Hall Bound,
            Universal Gap-Connectivity, Complementary Hosts & Conditional Variance
    ========================================================================== -/

/-! ### Part 1 — All-`q` Girth-Partition Complex (`Ext #1 Thm 1`) -/

/-- **Theorem 1(1) (`Ext #1`):** On any `QFree(q)` oriented digraph (`q ≥ 3`) and
    `r₁ + r₂ + r₃ + r₄ = q + 1` (`rᵢ ≥ 1`), any 4-cycle in `(H_{r₁}, H_{r₂}, H_{r₃}, H_{r₄})`
    forces every leg into its top exact distance stratum `D_{rᵢ}` and both diagonals into
    `D_{r₁+r₂} ∩ D_{r₃+r₄}ᵀ` and `D_{r₂+r₃} ∩ D_{r₄+r₁}ᵀ`. -/
theorem girthPartition_fourCycle_top_strata {n q r1 r2 r3 r4 : ℕ}
    (hq : 3 ≤ q) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hr3 : 1 ≤ r3) (hr4 : 1 ≤ r4)
    (hsum : r1 + r2 + r3 + r4 = q + 1)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    {u0 u1 u2 u3 : Fin n}
    (h01 : D.cumBall r1 u0 u1 = true) (h12 : D.cumBall r2 u1 u2 = true)
    (h23 : D.cumBall r3 u2 u3 = true) (h30 : D.cumBall r4 u3 u0 = true) :
    D.distStratum r1 u0 u1 = true ∧ D.distStratum r2 u1 u2 = true ∧
    D.distStratum r3 u2 u3 = true ∧ D.distStratum r4 u3 u0 = true ∧
    (D.distStratum (r1 + r2) u0 u2 = true ∧ D.distStratum (r3 + r4) u2 u0 = true) ∧
    (D.distStratum (r2 + r3) u1 u3 = true ∧ D.distStratum (r4 + r1) u3 u1 = true) := by
  obtain ⟨l1, hl1_1, hl1_2, hw1⟩ := (D.cumBall_eq_true_iff r1 u0 u1).mp h01
  obtain ⟨l2, hl2_1, hl2_2, hw2⟩ := (D.cumBall_eq_true_iff r2 u1 u2).mp h12
  obtain ⟨l3, hl3_1, hl3_2, hw3⟩ := (D.cumBall_eq_true_iff r3 u2 u3).mp h23
  obtain ⟨l4, hl4_1, hl4_2, hw4⟩ := (D.cumBall_eq_true_iff r4 u3 u0).mp h30
  have hL_ge : q + 1 ≤ l1 + l2 + l3 + l4 := by
    by_contra hlt; push Not at hlt
    exact hfree ⟨l1 + l2 + l3 + l4, by omega, by omega, u0,
      D.hasWalk_trans (D.hasWalk_trans (D.hasWalk_trans hw1 hw2) hw3) hw4⟩
  have heq1 : l1 = r1 := by omega
  have heq2 : l2 = r2 := by omega
  have heq3 : l3 = r3 := by omega
  have heq4 : l4 = r4 := by omega
  rw [heq1] at hw1; rw [heq2] at hw2; rw [heq3] at hw3; rw [heq4] at hw4
  have hleg : ∀ {a b : ℕ} {x y : Fin n}, 1 ≤ a → 1 ≤ b → a + b = q + 1 →
      D.hasWalk a x y → D.hasWalk b y x → D.distStratum a x y = true :=
    fun {a b x y} ha hb hab hxy hyx =>
      distStratum_eq_true_of_no_short_walk hxy fun m hm hmx =>
        hfree ⟨m + b, by omega, by omega, x, D.hasWalk_trans hmx hyx⟩
  have hw02 : D.hasWalk (r1 + r2) u0 u2 := D.hasWalk_trans hw1 hw2
  have hw20 : D.hasWalk (r3 + r4) u2 u0 := D.hasWalk_trans hw3 hw4
  have hw13 : D.hasWalk (r2 + r3) u1 u3 := D.hasWalk_trans hw2 hw3
  have hw31 : D.hasWalk (r4 + r1) u3 u1 := D.hasWalk_trans hw4 hw1
  have hd1 := hleg hr1 (by omega) (by omega) hw1 (D.hasWalk_trans hw2 (D.hasWalk_trans hw3 hw4))
  have hd2 := hleg hr2 (by omega) (by omega) hw2 (D.hasWalk_trans hw3 (D.hasWalk_trans hw4 hw1))
  have hd3 := hleg hr3 (by omega) (by omega) hw3 (D.hasWalk_trans hw4 (D.hasWalk_trans hw1 hw2))
  have hd4 := hleg hr4 (by omega) (by omega) hw4 (D.hasWalk_trans hw1 (D.hasWalk_trans hw2 hw3))
  have h02 := hleg (by omega) (by omega) (by omega) hw02 hw20
  have h20 := hleg (by omega) (by omega) (by omega) hw20 hw02
  have h13 := hleg (by omega) (by omega) (by omega) hw13 hw31
  have h31 := hleg (by omega) (by omega) (by omega) hw31 hw13
  have _ := hq
  exact ⟨hd1, hd2, hd3, hd4, ⟨h02, h20⟩, ⟨h13, h31⟩⟩

/-- **Theorem 1(2a) (`Ext #1`):** `FourCycleDiagIncl` on cumulative balls `H_{rᵢ}`. -/
theorem girthPartition_fourCycleDiagIncl_cumBall {n q r1 r2 r3 r4 : ℕ}
    (hq : 3 ≤ q) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hr3 : 1 ≤ r3) (hr4 : 1 ≤ r4)
    (hsum : r1 + r2 + r3 + r4 = q + 1)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) :
    FourCycleDiagIncl (D.cumBall r1) (D.cumBall r2) (D.cumBall r3) (D.cumBall r4)
      (fun u v => D.distStratum (r1 + r2) u v && D.distStratum (r3 + r4) v u)
      (fun u v => D.distStratum (r2 + r3) u v && D.distStratum (r4 + r1) v u) := by
  intro u0 u1 u2 u3 h01 h12 h23 h30
  obtain ⟨_, _, _, _, ⟨h02, h20⟩, ⟨h13, h31⟩⟩ :=
    girthPartition_fourCycle_top_strata hq hr1 hr2 hr3 hr4 hsum D hfree h01 h12 h23 h30
  exact ⟨by simp [h02, h20], by simp [h13, h31]⟩

/-- **Theorem 1(2b) (`Ext #1`):** `FourCycleDiagIncl` on exact distance strata `D_{rᵢ}`. -/
theorem girthPartition_fourCycleDiagIncl_distStratum {n q r1 r2 r3 r4 : ℕ}
    (hq : 3 ≤ q) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hr3 : 1 ≤ r3) (hr4 : 1 ≤ r4)
    (hsum : r1 + r2 + r3 + r4 = q + 1)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) :
    FourCycleDiagIncl (D.distStratum r1) (D.distStratum r2) (D.distStratum r3) (D.distStratum r4)
      (fun u v => D.distStratum (r1 + r2) u v && D.distStratum (r3 + r4) v u)
      (fun u v => D.distStratum (r2 + r3) u v && D.distStratum (r4 + r1) v u) := by
  have hd_cb : ∀ {r : ℕ} {x y : Fin n}, 1 ≤ r → D.distStratum r x y = true → D.cumBall r x y = true :=
    fun {r x y} hr h => (D.cumBall_eq_true_iff r x y).mpr
      ⟨r, hr, le_rfl, ((D.distStratum_eq_true_iff r x y).mp h).1⟩
  intro u0 u1 u2 u3 h01 h12 h23 h30
  exact girthPartition_fourCycleDiagIncl_cumBall hq hr1 hr2 hr3 hr4 hsum D hfree
    u0 u1 u2 u3 (hd_cb hr1 h01) (hd_cb hr2 h12) (hd_cb hr3 h23) (hd_cb hr4 h30)

/-! ### Part 2 — Exact `QFree(4)` Cohomological Excess & Gen 2 ↔ Gen 5 Dictionary
    (`Ext #1 Thm 2(2–3)`) -/

/-- 5-cycle 2-path relation `N_2^{cyc} := D_2 ∩ D_3ᵀ`. -/
def cycTwoStepRel {n : ℕ} (D : OrientedDigraph n) (u v : Fin n) : Bool :=
  D.distStratum 2 u v && D.distStratum 3 v u

/-- Number of unordered 2-holes `g(D) = (1/2) |G_2|`. -/
def twoHoleCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u.val < v.val ∧ D.isGap u v = true ∧ D.cumBall 2 u v = false ∧ D.cumBall 2 v u = false
    then 1 else 0

/-- Number of acyclic 2-paths `|N_2^{acyc}| = |N_2 \ N_2^{cyc}|`. -/
def acycTwoStepCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if D.twoStepGap u v = true ∧ cycTwoStepRel D u v = false then 1 else 0

private lemma qfree4_twoStepGap_eq_distStratum2 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (u v : Fin n) :
    D.twoStepGap u v = D.distStratum 2 u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, D.hasWalkBool_eq_true_iff,
    D.isGap_eq_true_iff, D.distStratum_eq_true_iff]
  constructor
  · rintro ⟨⟨hne, hna, _⟩, hw2⟩
    refine ⟨hw2, fun m hm hwm => ?_⟩
    interval_cases m
    · exact hne hwm
    · rcases hwm with ⟨z, huz, hzv⟩; change z = v at hzv; subst z
      rw [hna] at huz; cases huz
  · rintro ⟨hw2, hmin⟩
    refine ⟨⟨?_, ?_, ?_⟩, hw2⟩
    · intro heq; subst heq; exact hmin 0 (by omega) rfl
    · exact Bool.eq_false_iff.mpr fun ha => hmin 1 (by omega) ⟨v, ha, rfl⟩
    · exact Bool.eq_false_iff.mpr fun hvu => by
        obtain ⟨z, huz, y, hzy, hy⟩ := hw2
        change y = v at hy; subst y
        exact hfree ⟨3, by omega, by omega, u, z, huz, v, hzy, u, hvu, rfl⟩

private lemma qfree4_twoStepGap_eq_true_of_cycTwoStep {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) {u v : Fin n} (h : cycTwoStepRel D u v = true) :
    D.twoStepGap u v = true := by
  rw [qfree4_twoStepGap_eq_distStratum2 D hfree]
  exact (Bool.and_eq_true _ _ |>.mp h).1

/-- **`C_{21}^•` diagonal inclusion on `QFree(4)` (eliminating 100% of holes `G_2`).** -/
theorem qfree4_C21_fourCycleDiagIncl {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    FourCycleDiagIncl D.twoStepGap D.adj D.adj D.adj
      (fun u v => D.twoStepGap v u) D.twoStepGap := by
  intro u0 u1 u2 u3 h01 h12 h23 h30
  rw [qfree4_twoStepGap_eq_distStratum2 D hfree] at h01
  rw [← D.distStratum_one_eq_adj] at h12 h23 h30
  have ⟨_, _, _, _, ⟨_, h20⟩, ⟨h13, _⟩⟩ :=
    girthPartition_fourCycle_top_strata (q := 4) (r1 := 2) (r2 := 1) (r3 := 1) (r4 := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D hfree
      ((D.cumBall_eq_true_iff 2 u0 u1).mpr ⟨2, by omega, le_rfl, ((D.distStratum_eq_true_iff 2 u0 u1).mp h01).1⟩)
      ((D.cumBall_eq_true_iff 1 u1 u2).mpr ⟨1, le_rfl, le_rfl, ((D.distStratum_eq_true_iff 1 u1 u2).mp h12).1⟩)
      ((D.cumBall_eq_true_iff 1 u2 u3).mpr ⟨1, le_rfl, le_rfl, ((D.distStratum_eq_true_iff 1 u2 u3).mp h23).1⟩)
      ((D.cumBall_eq_true_iff 1 u3 u0).mpr ⟨1, le_rfl, le_rfl, ((D.distStratum_eq_true_iff 1 u3 u0).mp h30).1⟩)
  exact ⟨by dsimp only; rwa [qfree4_twoStepGap_eq_distStratum2 D hfree],
    by rwa [qfree4_twoStepGap_eq_distStratum2 D hfree]⟩

/-- **`M_4^•` sharp 5-cycle diagonal inclusion on `QFree(4)`.** -/
theorem qfree4_M4_fourCycleDiagIncl {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    FourCycleDiagIncl D.twoStepGap D.adj D.adj D.adj
      (fun u v => cycTwoStepRel D v u) (cycTwoStepRel D) := by
  intro u0 u1 u2 u3 h01 h12 h23 h30
  rw [qfree4_twoStepGap_eq_distStratum2 D hfree] at h01
  rw [← D.distStratum_one_eq_adj] at h12 h23 h30
  have ⟨h02, h13⟩ :=
    girthPartition_fourCycleDiagIncl_distStratum (q := 4) (r1 := 2) (r2 := 1) (r3 := 1) (r4 := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) D hfree
      u0 u1 u2 u3 h01 h12 h23 h30
  simp only [cycTwoStepRel, Bool.and_eq_true] at h02 h13 ⊢
  exact ⟨⟨h02.2, h02.1⟩, h13⟩

/-- **`C_{12}^•` diagonal inclusion on `QFree(4)`.** -/
theorem qfree4_C12_fourCycleDiagIncl {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    FourCycleDiagIncl D.adj D.adj D.adj D.twoStepGap D.twoStepGap D.twoStepGap := by
  intro u0 u1 u2 u3 h01 h12 h23 h30
  have hnt := not_hasDirectedTriangle_of_not_hasDirectedCycleLe3
    (D.not_hasDirectedCycleLe_of_le (by omega) hfree)
  constructor
  · simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, D.hasWalkBool_eq_true_iff,
      D.isGap_eq_true_iff]
    have h02_walk : D.hasWalk 2 u0 u2 := ⟨u1, h01, u2, h12, rfl⟩
    have h30_walk : D.hasWalk 2 u3 u0 :=
      (D.hasWalkBool_eq_true_iff 2 u3 u0).mp (Bool.and_eq_true _ _ |>.mp h30).2
    refine ⟨⟨?_, ?_, ?_⟩, h02_walk⟩
    · intro heq; subst heq; rw [D.antisymm u0 u1 h01] at h12; cases h12
    · exact Bool.eq_false_iff.mpr fun ha => by
        obtain ⟨z, h3z, hz0⟩ := h30_walk
        exact hfree ⟨4, by omega, by omega, u0, u2, ha, u3, h23, z, h3z, hz0⟩
    · exact Bool.eq_false_iff.mpr fun ha => hnt ⟨u0, u1, u2, h01, h12, ha⟩
  · simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, D.hasWalkBool_eq_true_iff,
      D.isGap_eq_true_iff]
    have h13_walk : D.hasWalk 2 u1 u3 := ⟨u2, h12, u3, h23, rfl⟩
    have h30_walk : D.hasWalk 2 u3 u0 :=
      (D.hasWalkBool_eq_true_iff 2 u3 u0).mp (Bool.and_eq_true _ _ |>.mp h30).2
    refine ⟨⟨?_, ?_, ?_⟩, h13_walk⟩
    · intro heq; subst heq; rw [D.antisymm u1 u2 h12] at h23; cases h23
    · exact Bool.eq_false_iff.mpr fun ha => by
        obtain ⟨z, h3z, y, hzy, hy0⟩ := h30_walk
        change y = u0 at hy0; subst y
        exact hfree ⟨4, by omega, by omega, u1, u3, ha, z, h3z, u0, hzy, u1, h01, rfl⟩
    · exact Bool.eq_false_iff.mpr fun ha => hnt ⟨u1, u2, u3, h12, h23, ha⟩

private lemma qfree4_excess_partition {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    let n2Count : ℕ := ∑ u : Fin n, ∑ v : Fin n, if D.twoStepGap u v = true then 1 else 0
    (4 * (arcCount D : ℤ) - (n : ℤ) * ((n : ℤ) - 1)) =
      2 * ((arcCount D : ℤ) - (n2Count : ℤ) - (twoHoleCount D : ℤ)) := by
  intro n2Count
  have h2hole : 2 * twoHoleCount D = ∑ u : Fin n, ∑ v : Fin n,
      if D.isGap u v = true ∧ D.cumBall 2 u v = false ∧ D.cumBall 2 v u = false
      then 1 else 0 := by
    let H : Fin n → Fin n → ℕ := fun u v =>
      if D.isGap u v = true ∧ D.cumBall 2 u v = false ∧ D.cumBall 2 v u = false then 1 else 0
    have hsym : ∀ u v, H v u = H u v := fun u v => by
      dsimp [H]; by_cases hg : D.isGap u v = true
      · have hg' : D.isGap v u = true := by rwa [D.isGap_symm]
        simp [hg, hg', and_comm]
      · have hg' : D.isGap v u ≠ true := fun h => hg (by rwa [D.isGap_symm])
        simp [hg, hg']
    have hpt : ∀ u v : Fin n, H u v =
        (if u.val < v.val then H u v else 0) + (if v.val < u.val then H u v else 0) := fun u v => by
      rcases lt_trichotomy u.val v.val with h | h | h
      · simp [h, show ¬v.val < u.val by omega]
      · have heq : u = v := Fin.ext h; subst heq; simp [H]
      · simp [h, show ¬u.val < v.val by omega]
    have hsw : ∑ u : Fin n, ∑ v : Fin n, (if v.val < u.val then H u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if u.val < v.val then H u v else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [hsym v u]
    have hL : twoHoleCount D = ∑ u : Fin n, ∑ v : Fin n, (if u.val < v.val then H u v else 0) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        dsimp [H]; split_ifs <;> tauto
    calc 2 * twoHoleCount D
        = (∑ u, ∑ v, if u.val < v.val then H u v else 0) +
          (∑ u, ∑ v, if v.val < u.val then H u v else 0) := by rw [hL, hsw]; ring
      _ = ∑ u, ∑ v, H u v := by
            simp_rw [← Finset.sum_add_distrib, ← hpt]
  have hcb_asym : ∀ u v : Fin n, D.cumBall 2 u v = true → D.cumBall 2 v u = false := fun u v h1 =>
    Bool.eq_false_iff.mpr fun h2 => by
      obtain ⟨m1, h11, h12, hw1⟩ := (D.cumBall_eq_true_iff 2 u v).mp h1
      obtain ⟨m2, h21, h22, hw2⟩ := (D.cumBall_eq_true_iff 2 v u).mp h2
      exact hfree ⟨m1 + m2, by omega, by omega, u, D.hasWalk_trans hw1 hw2⟩
  have hpart_pt : ∀ u v : Fin n,
      (1 : ℕ) = (if u = v then 1 else 0) +
        (if D.adj u v = true then 1 else 0) +
        (if D.adj v u = true then 1 else 0) +
        (if D.twoStepGap u v = true then 1 else 0) +
        (if D.twoStepGap v u = true then 1 else 0) +
        (if D.isGap u v = true ∧ D.cumBall 2 u v = false ∧ D.cumBall 2 v u = false then 1 else 0) :=
    fun u v => by
      by_cases huv : u = v
      · subst huv
        have hn2 : D.twoStepGap u u = false := by simp [OrientedDigraph.twoStepGap]
        simp [D.irrefl, hn2]
      · by_cases ha : D.adj u v = true
        · have hba := D.antisymm u v ha
          have hng : D.isGap u v = false := by simp [OrientedDigraph.isGap, ha]
          have hng' : D.isGap v u = false := by rwa [D.isGap_symm]
          simp [huv, ha, hba, OrientedDigraph.twoStepGap, hng, hng']
        · by_cases hba : D.adj v u = true
          · have hng : D.isGap u v = false := by simp [OrientedDigraph.isGap, hba]
            have hng' : D.isGap v u = false := by rwa [D.isGap_symm]
            simp [huv, ha, hba, OrientedDigraph.twoStepGap, hng, hng']
          · have hg : D.isGap u v = true := (D.isGap_eq_true_iff u v).mpr
              ⟨huv, Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hba⟩
            have hg' : D.isGap v u = true := by rwa [D.isGap_symm]
            have hcb_iff : ∀ x y : Fin n, D.adj x y = false →
                (D.cumBall 2 x y = true ↔ D.hasWalk 2 x y) := fun x y hf => by
              rw [D.cumBall_eq_true_iff]
              constructor
              · rintro ⟨m, hm1, hm2, hw⟩
                interval_cases m
                · rcases hw with ⟨z, hxz, hzy⟩; change z = y at hzy; subst z; rw [hf] at hxz; cases hxz
                · exact hw
              · intro hw; exact ⟨2, by omega, le_rfl, hw⟩
            by_cases h2uv : D.cumBall 2 u v = true
            · have h2vu := hcb_asym u v h2uv
              have hw1 : D.hasWalkBool 2 u v = true :=
                (D.hasWalkBool_eq_true_iff 2 u v).mpr ((hcb_iff u v (Bool.eq_false_iff.mpr ha)).mp h2uv)
              have hw2 : D.hasWalkBool 2 v u = false :=
                Bool.eq_false_iff.mpr fun h => by
                  have := (hcb_iff v u (Bool.eq_false_iff.mpr hba)).mpr ((D.hasWalkBool_eq_true_iff 2 v u).mp h)
                  rw [h2vu] at this; cases this
              simp [huv, ha, hba, OrientedDigraph.twoStepGap, hg, hg', hw1, hw2, h2uv]
            · have h2uv_f : D.cumBall 2 u v = false := Bool.eq_false_iff.mpr h2uv
              have hw1 : D.hasWalkBool 2 u v = false :=
                Bool.eq_false_iff.mpr fun h => h2uv
                  ((hcb_iff u v (Bool.eq_false_iff.mpr ha)).mpr ((D.hasWalkBool_eq_true_iff 2 u v).mp h))
              by_cases h2vu : D.cumBall 2 v u = true
              · have hw2 : D.hasWalkBool 2 v u = true :=
                  (D.hasWalkBool_eq_true_iff 2 v u).mpr ((hcb_iff v u (Bool.eq_false_iff.mpr hba)).mp h2vu)
                simp [huv, ha, hba, OrientedDigraph.twoStepGap, hg, hg', hw1, hw2, h2uv_f, h2vu]
              · have h2vu_f : D.cumBall 2 v u = false := Bool.eq_false_iff.mpr h2vu
                have hw2 : D.hasWalkBool 2 v u = false :=
                  Bool.eq_false_iff.mpr fun h => h2vu
                    ((hcb_iff v u (Bool.eq_false_iff.mpr hba)).mpr ((D.hasWalkBool_eq_true_iff 2 v u).mp h))
                simp [huv, ha, hba, OrientedDigraph.twoStepGap, hg, hg', hw1, hw2, h2uv_f, h2vu_f]
  have htot : n * n = n + 2 * arcCount D + 2 * n2Count + 2 * twoHoleCount D := by
    have hsum : ∑ u : Fin n, ∑ v : Fin n, (1 : ℕ) =
        ∑ u : Fin n, ∑ v : Fin n,
          ((if u = v then 1 else 0) +
            (if D.adj u v = true then 1 else 0) +
            (if D.adj v u = true then 1 else 0) +
            (if D.twoStepGap u v = true then 1 else 0) +
            (if D.twoStepGap v u = true then 1 else 0) +
            (if D.isGap u v = true ∧ D.cumBall 2 u v = false ∧ D.cumBall 2 v u = false then 1 else 0)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpart_pt u v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one] at hsum
    have hdiag : ∑ u : Fin n, ∑ v : Fin n, (if u = v then 1 else 0) = n := by simp
    have hA1 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then 1 else 0) = arcCount D :=
      (arcCount_eq_sum_ite D).symm
    have hA2 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj v u = true then 1 else 0) = arcCount D := by
      rw [Finset.sum_comm, ← arcCount_eq_sum_ite]
    have hN2 : ∑ u : Fin n, ∑ v : Fin n, (if D.twoStepGap v u = true then 1 else 0) = n2Count :=
      Finset.sum_comm
    rw [hdiag, hA1, hA2, hN2, ← h2hole] at hsum
    change n * n = n + arcCount D + arcCount D + n2Count + n2Count + 2 * twoHoleCount D at hsum
    omega
  have htotZ : (n : ℤ) * (n : ℤ) = (n : ℤ) + 2 * (arcCount D : ℤ) +
      2 * (n2Count : ℤ) + 2 * (twoHoleCount D : ℤ) := by exact_mod_cast htot
  linarith

/-- **Theorem 2(2a) (`Ext #1` Eq. 1.6):** Exact `CH(4)` excess decomposition via `C_{21}^•`. -/
theorem qfree4_excess_eq_C21_cohomology {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.twoStepGap (fun _ => 1) (fun _ => 1) 𝔽)
    (V : BlockMat D.adj (fun _ => 1) (fun _ => 1) 𝔽) :
    let K1 := relStackedMap D.twoStepGap D.adj D.adj (fun u v => D.twoStepGap v u) D.twoStepGap
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) U V
    let K2 := relStackedMap D.adj D.adj D.twoStepGap D.twoStepGap (fun u v => D.twoStepGap v u)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) V U
    let dimH1 := Module.finrank 𝔽 (relComplexH1 D.twoStepGap D.adj D.adj D.adj
      (fun u v => D.twoStepGap v u) D.twoStepGap
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) U V)
    4 * (arcCount D : ℤ) - (n : ℤ) * ((n : ℤ) - 1) =
      (Module.finrank 𝔽 (LinearMap.ker K1) : ℤ) + (Module.finrank 𝔽 (LinearMap.ker K2) : ℤ) -
      (dimH1 : ℤ) - 2 * (twoHoleCount D : ℤ) := by
  intro K1 K2 dimH1
  have hcoh := (four_partite_relation_complex_exact_cohomology
    D.twoStepGap D.adj D.adj D.adj (fun u v => D.twoStepGap v u) D.twoStepGap
    (qfree4_C21_fourCycleDiagIncl D hfree)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) U V).2.2
  simp only [mul_one] at hcoh
  have hm : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then 1 else 0) = arcCount D :=
    (arcCount_eq_sum_ite D).symm
  have hsw : ∑ i : Fin n, ∑ j : Fin n, (if D.twoStepGap j i = true then 1 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if D.twoStepGap i j = true then 1 else 0) := Finset.sum_comm
  rw [hm, hsw] at hcoh
  have hcohZ : (Module.finrank 𝔽 (LinearMap.ker K1) : ℤ) +
      (Module.finrank 𝔽 (LinearMap.ker K2) : ℤ) +
      2 * (∑ i : Fin n, ∑ j : Fin n, if D.twoStepGap i j = true then (1 : ℤ) else 0) =
      2 * (arcCount D : ℤ) + (dimH1 : ℤ) := by
    have hZ : ((Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) +
        (∑ i, ∑ j, if D.twoStepGap i j = true then 1 else 0) +
        (∑ i, ∑ j, if D.twoStepGap i j = true then 1 else 0) : ℕ) : ℤ) =
        ((arcCount D + arcCount D + dimH1 : ℕ) : ℤ) := by exact_mod_cast hcoh
    push_cast at hZ; linarith
  have hex := qfree4_excess_partition D hfree
  dsimp only at hex
  push_cast at hex
  linarith [hcohZ, hex]

/-- **Theorem 2(2b) (`Ext #1` Eq. 1.7):** Exact `CH(4)` excess decomposition via `M_4^•`. -/
theorem qfree4_excess_eq_M4_cohomology {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.twoStepGap (fun _ => 1) (fun _ => 1) 𝔽)
    (V : BlockMat D.adj (fun _ => 1) (fun _ => 1) 𝔽) :
    let K1 := relStackedMap D.twoStepGap D.adj D.adj (fun u v => cycTwoStepRel D v u)
      (cycTwoStepRel D) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) U V
    let K2 := relStackedMap D.adj D.adj D.twoStepGap (cycTwoStepRel D)
      (fun u v => cycTwoStepRel D v u) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) V U
    let dimH1 := Module.finrank 𝔽 (relComplexH1 D.twoStepGap D.adj D.adj D.adj
      (fun u v => cycTwoStepRel D v u) (cycTwoStepRel D)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) U V)
    4 * (arcCount D : ℤ) - (n : ℤ) * ((n : ℤ) - 1) =
      (Module.finrank 𝔽 (LinearMap.ker K1) : ℤ) + (Module.finrank 𝔽 (LinearMap.ker K2) : ℤ) -
      (dimH1 : ℤ) - 2 * (acycTwoStepCount D : ℤ) - 2 * (twoHoleCount D : ℤ) := by
  intro K1 K2 dimH1
  have hcoh := (four_partite_relation_complex_exact_cohomology
    D.twoStepGap D.adj D.adj D.adj (fun u v => cycTwoStepRel D v u) (cycTwoStepRel D)
    (qfree4_M4_fourCycleDiagIncl D hfree)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) U V).2.2
  simp only [mul_one] at hcoh
  have hm : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then 1 else 0) = arcCount D :=
    (arcCount_eq_sum_ite D).symm
  have hsw : ∑ i : Fin n, ∑ j : Fin n, (if cycTwoStepRel D j i = true then 1 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if cycTwoStepRel D i j = true then 1 else 0) := Finset.sum_comm
  rw [hm, hsw] at hcoh
  have hn2_split : (∑ i : Fin n, ∑ j : Fin n, if D.twoStepGap i j = true then 1 else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if cycTwoStepRel D i j = true then 1 else 0) +
      acycTwoStepCount D := by
    dsimp only [acycTwoStepCount]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hc : cycTwoStepRel D u v
    · simp
    · simp [qfree4_twoStepGap_eq_true_of_cycTwoStep D hfree hc]
  have hcohZ : (Module.finrank 𝔽 (LinearMap.ker K1) : ℤ) +
      (Module.finrank 𝔽 (LinearMap.ker K2) : ℤ) +
      2 * (∑ i : Fin n, ∑ j : Fin n, if cycTwoStepRel D i j = true then (1 : ℤ) else 0) =
      2 * (arcCount D : ℤ) + (dimH1 : ℤ) := by
    have hZ : ((Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) +
        (∑ i, ∑ j, if cycTwoStepRel D i j = true then 1 else 0) +
        (∑ i, ∑ j, if cycTwoStepRel D i j = true then 1 else 0) : ℕ) : ℤ) =
        ((arcCount D + arcCount D + dimH1 : ℕ) : ℤ) := by exact_mod_cast hcoh
    push_cast at hZ; linarith
  have hspZ : (∑ i : Fin n, ∑ j : Fin n, if D.twoStepGap i j = true then (1 : ℤ) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if cycTwoStepRel D i j = true then (1 : ℤ) else 0) +
      (acycTwoStepCount D : ℤ) := by exact_mod_cast hn2_split
  have hex := qfree4_excess_partition D hfree
  dsimp only at hex
  push_cast at hex
  linarith [hcohZ, hspZ, hex]

/-- **Theorem 2(3) (`Ext #1` Eq. 1.8) — Exact Gen 2 ↔ Gen 5 Dictionary (`3A-C1c = H^0(C_{12}^•)`):**
    For any `QFree(3)` digraph `D`, any field `𝔽`, and any arc-supported matrix `B`,
    `Z ∈ ker K₁(C_{12}^•(B, B))` iff both `B * Z` and `Z * B` are supported on `D.adj`,
    and every such `Z` yields a kernel pair `(P, Q) = (-(I + B) Z, Z (I + t B))` of the
    detuned Sylvester operator `P (I + t B) + (I + B) Q = 0`! -/
theorem qfree3_H0_C12_iff_arc_closed_mul {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) {𝔽 : Type*} [Field 𝔽]
    (B Z : BlockMat D.adj (fun _ => 1) (fun _ => 1) 𝔽) :
    let toMat : BlockMat D.adj (fun _ => 1) (fun _ => 1) 𝔽 → Matrix (Fin n) (Fin n) 𝔽 :=
      fun X => Matrix.of fun i j => blockMatGet X i j 0 0
    let Bm := toMat B
    let Zm := toMat Z
    let K1 := relStackedMap D.adj D.adj D.adj D.twoStepGap D.twoStepGap
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) B B
    (Z ∈ LinearMap.ker K1 ↔
      (∀ i j : Fin n, D.adj i j = false → (Bm * Zm) i j = 0) ∧
      (∀ i j : Fin n, D.adj i j = false → (Zm * Bm) i j = 0)) ∧
    (Z ∈ LinearMap.ker K1 → ∀ t : 𝔽,
      let P := -(((1 : Matrix (Fin n) (Fin n) 𝔽) + Bm) * Zm)
      let Q := Zm * ((1 : Matrix (Fin n) (Fin n) 𝔽) + t • Bm)
      (∀ i j : Fin n, D.adj i j = false → P i j = 0) ∧
      (∀ i j : Fin n, D.adj i j = false → Q i j = 0) ∧
      P * ((1 : Matrix (Fin n) (Fin n) 𝔽) + t • Bm) +
        ((1 : Matrix (Fin n) (Fin n) 𝔽) + Bm) * Q = 0) := by
  intro toMat Bm Zm K1
  have hsupp_mul : ∀ (X Y : BlockMat D.adj (fun _ => 1) (fun _ => 1) 𝔽) (i j : Fin n),
      D.adj i j = false → D.twoStepGap i j = false → (toMat X * toMat Y) i j = 0 := by
    intro X Y i j hna hng
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : D.adj i k = true
    · by_cases h2 : D.adj k j = true
      · exfalso
        have hne : i ≠ j := by rintro rfl; rw [D.antisymm i k h1] at h2; cases h2
        have hnba : D.adj j i = false := Bool.eq_false_iff.mpr fun hji =>
          hfree ⟨3, by omega, by omega, i, ⟨k, h1, j, h2, i, hji, rfl⟩⟩
        have hg : D.isGap i j = true := (D.isGap_eq_true_iff i j).mpr ⟨hne, hna, hnba⟩
        have hw : D.hasWalkBool 2 i j = true :=
          (D.hasWalkBool_eq_true_iff 2 i j).mpr ⟨k, h1, j, h2, rfl⟩
        have : D.twoStepGap i j = true := by simp [OrientedDigraph.twoStepGap, hg, hw]
        rw [this] at hng; cases hng
      · have h0 : blockMatGet Y k j 0 0 = 0 := by
          rw [blockMatGet_eq_zero Y (Bool.eq_false_iff.mpr h2)]; rfl
        simp [toMat, h0]
    · have h0 : blockMatGet X i k 0 0 = 0 := by
        rw [blockMatGet_eq_zero X (Bool.eq_false_iff.mpr h1)]; rfl
      simp [toMat, h0]
  have hker_iff : Z ∈ LinearMap.ker K1 ↔
      (∀ i j : Fin n, D.adj i j = false → (Bm * Zm) i j = 0) ∧
      (∀ i j : Fin n, D.adj i j = false → (Zm * Bm) i j = 0) := by
    constructor
    · intro hker
      have h0 : K1 Z = 0 := hker
      have hL : relLeftMap D.adj D.adj D.twoStepGap (fun _ => 1) (fun _ => 1) (fun _ => 1) B Z = 0 :=
        congrArg Prod.fst h0
      have hR : relRightMap D.adj D.adj D.twoStepGap (fun _ => 1) (fun _ => 1) (fun _ => 1) B Z = 0 :=
        congrArg Prod.snd h0
      constructor
      · intro i j hna
        by_cases hg : D.twoStepGap i j = true
        · have h := congrFun hL ⟨(i, j), hg⟩
          have h' : ∑ k : Fin n, blockMatGet B i k 0 0 * blockMatGet Z k j 0 0 = 0 := by
            have := congrArg (fun M => M 0 0) h
            simpa [relLeftMap, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_one] using this
          simpa [Bm, Zm, toMat, Matrix.mul_apply] using h'
        · exact hsupp_mul B Z i j hna (Bool.eq_false_iff.mpr hg)
      · intro i j hna
        by_cases hg : D.twoStepGap i j = true
        · have h := congrFun hR ⟨(i, j), hg⟩
          have h' : ∑ k : Fin n, blockMatGet Z i k 0 0 * blockMatGet B k j 0 0 = 0 := by
            have := congrArg (fun M => M 0 0) h
            simpa [relRightMap, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_one] using this
          simpa [Bm, Zm, toMat, Matrix.mul_apply] using h'
        · exact hsupp_mul Z B i j hna (Bool.eq_false_iff.mpr hg)
    · rintro ⟨hBZ, hZB⟩
      change K1 Z = 0
      refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
      · rcases p with ⟨⟨i, j⟩, hg⟩
        have hna : D.adj i j = false :=
          ((D.isGap_eq_true_iff i j).mp (Bool.and_eq_true _ _ |>.mp hg).1).2.1
        ext a b; fin_cases a; fin_cases b
        have := hBZ i j hna
        simpa [K1, relStackedMap, relLeftMap, Bm, Zm, toMat, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_one] using this
      · rcases p with ⟨⟨i, j⟩, hg⟩
        have hna : D.adj i j = false :=
          ((D.isGap_eq_true_iff i j).mp (Bool.and_eq_true _ _ |>.mp hg).1).2.1
        ext a b; fin_cases a; fin_cases b
        have := hZB i j hna
        simpa [K1, relStackedMap, relRightMap, Bm, Zm, toMat, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_one] using this
  refine ⟨hker_iff, fun hker t => ?_⟩
  obtain ⟨hBZ, hZB⟩ := hker_iff.mp hker
  have hZ_supp : ∀ i j, D.adj i j = false → Zm i j = 0 := fun i j hna => by
    simp only [Zm, toMat, Matrix.of_apply, blockMatGet_eq_zero Z hna]; rfl
  refine ⟨fun i j hna => ?_, fun i j hna => ?_, ?_⟩
  · simp only [Matrix.neg_apply, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, hZ_supp i j hna,
      hBZ i j hna, add_zero, neg_zero]
  · simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hZ_supp i j hna, hZB i j hna, mul_zero, add_zero]
  · rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]

/-! ### Part 3 — `FAS`-Deficit Hall Bound & Out-Regular Acyclic-Neighborhood Closure
    (`Ext #1 Thm 4`) -/

/-- **Theorem 4 (`Ext #1` Eq. 1.12) — `FAS`-Deficit Hall Bound on `C_3`-Free Digraphs:**
    For every `C_3`-free oriented digraph `D`, vertex `i`, vertex ordering `π`, and `S ⊆ O_i`,
    `|S| - |O(S) ∩ N_2^+(i)| ≤ max_{u ∈ O_i} (b_π(u) + d_i^+ - d_u^+)_+`. -/
theorem c3free_outNbrs_fas_deficit_bound {n : ℕ} (D : OrientedDigraph n)
    (hnt : ¬D.hasDirectedTriangle) (i : Fin n) (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hS : S ⊆ D.outNbrs i) :
    (S.card : ℤ) - ((S.biUnion D.outNbrs ∩ (D.kOutBall 2 i \ D.outNbrs i)).card : ℤ) ≤
      if hne : (D.outNbrs i).Nonempty then
        max 0 ((D.outNbrs i).sup' hne fun u =>
          (((D.outNbrs i).filter fun w => (π w).val < (π u).val ∧ D.adj u w = true).card : ℤ) +
          (D.outDeg i : ℤ) - (D.outDeg u : ℤ))
      else 0 := by
  by_cases hSne : S.Nonempty
  · have hOne : (D.outNbrs i).Nonempty := hSne.mono hS
    rw [dite_eq_left hOne]
    obtain ⟨u, huS, humax⟩ := S.exists_max_image (fun v => (π v).val) hSne
    have huO : u ∈ D.outNbrs i := hS huS
    have hiu : D.adj i u = true := (Finset.mem_filter.mp huO).2
    let after : Finset (Fin n) := (D.outNbrs i).filter fun w => (π u).val < (π w).val
    let back : Finset (Fin n) := (D.outNbrs i).filter fun w => (π w).val < (π u).val ∧ D.adj u w = true
    have hdisj_Sa : Disjoint S after := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have h1 := humax w hw1
      have h2 := (Finset.mem_filter.mp hw2).2
      omega
    have hcard_after : S.card + after.card ≤ D.outDeg i := by
      have hle := Finset.card_le_card
        (Finset.union_subset hS (Finset.filter_subset (fun w => (π u).val < (π w).val) (D.outNbrs i)))
      rwa [Finset.card_union_of_disjoint hdisj_Sa] at hle
    have hinter_sub : D.outNbrs u ∩ D.outNbrs i ⊆ back ∪ after := fun w hw => by
      obtain ⟨hwu, hwi⟩ := Finset.mem_inter.mp hw
      have huw : D.adj u w = true := (Finset.mem_filter.mp hwu).2
      have hne : w ≠ u := by rintro rfl; rw [D.irrefl] at huw; cases huw
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (π.injective.ne hne)) with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwi, hlt, huw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwi, hgt⟩)
    have hinter_le : (D.outNbrs u ∩ D.outNbrs i).card ≤ back.card + after.card :=
      (Finset.card_le_card hinter_sub).trans (Finset.card_union_le _ _)
    have hdiff_sub : D.outNbrs u \ D.outNbrs i ⊆
        S.biUnion D.outNbrs ∩ (D.kOutBall 2 i \ D.outNbrs i) := fun w hw => by
      obtain ⟨hwu, hwni⟩ := Finset.mem_sdiff.mp hw
      have huw : D.adj u w = true := (Finset.mem_filter.mp hwu).2
      refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huS, hwu⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 i w).mpr ⟨2, by omega, le_rfl, ⟨u, hiu, w, huw, rfl⟩⟩⟩, hwni⟩⟩
    have hdiff_card := Finset.card_le_card hdiff_sub
    have hpart := Finset.card_sdiff_add_card_inter (D.outNbrs u) (D.outNbrs i)
    have hle_sup : (back.card : ℤ) + (D.outDeg i : ℤ) - (D.outDeg u : ℤ) ≤
        (D.outNbrs i).sup' hOne fun v =>
          (((D.outNbrs i).filter fun w => (π w).val < (π v).val ∧ D.adj v w = true).card : ℤ) +
          (D.outDeg i : ℤ) - (D.outDeg v : ℤ) :=
      Finset.le_sup' (f := fun v =>
        (((D.outNbrs i).filter fun w => (π w).val < (π v).val ∧ D.adj v w = true).card : ℤ) +
        (D.outDeg i : ℤ) - (D.outDeg v : ℤ)) huO
    have h1 : (D.outDeg u : ℤ) ≤
        ((S.biUnion D.outNbrs ∩ (D.kOutBall 2 i \ D.outNbrs i)).card : ℤ) +
        (D.outNbrs u ∩ D.outNbrs i).card := by
      have : (D.outNbrs u \ D.outNbrs i).card + (D.outNbrs u ∩ D.outNbrs i).card = D.outDeg u := hpart
      omega
    have _ := hnt
    exact le_trans (by omega) (le_trans hle_sup (le_max_right 0 _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℤ) - ((∅ : Finset (Fin n)).biUnion D.outNbrs ∩ (D.kOutBall 2 i \ D.outNbrs i)).card ≤ 0 := by
      omega
    refine this.trans ?_
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl

/-- **Corollary 4.1 (`Ext #1`):** On every `d`-out-regular `QFree(4)` digraph whose
    out-neighborhoods are acyclic (zero Eulerian/prime/hole assumptions),
    `4 * |A| + 2 * g(D) ≤ n * (n - 1)`! -/
theorem dOutRegular_acyclicNbr_qfree4_four_arcs_le_sub_holes {n d : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hreg : D.Outregular d)
    (hacyc : ∀ i : Fin n, ∀ S : Finset (Fin n), S ⊆ D.outNbrs i → S.Nonempty →
      ∃ u ∈ S, ∀ w ∈ S, D.adj u w = false) :
    4 * arcCount D + 2 * twoHoleCount D ≤ n * (n - 1) := by
  have hnt := not_hasDirectedTriangle_of_not_hasDirectedCycleLe3
    (D.not_hasDirectedCycleLe_of_le (by omega) hfree)
  -- Build a topological ordering `π` on each `D.outNbrs i` (every backward arc count = 0).
  have hrow_le : ∀ i : Fin n, D.outDeg i ≤
      ∑ j : Fin n, if D.twoStepGap i j = true then 1 else 0 := by
    intro i
    -- Construct a list containing all vertices of `D.outNbrs i` in topological order by strong recursion.
    have htopo : ∀ (k : ℕ) (S : Finset (Fin n)), S ⊆ D.outNbrs i → S.card = k →
        ∃ ord : Fin n → ℕ, ∀ u ∈ S, ∀ w ∈ S, D.adj u w = true → ord u < ord w := by
      intro k; induction k with
      | zero =>
          intro S _ hc; rw [Finset.card_eq_zero.mp hc]
          exact ⟨fun _ => 0, fun _ h => absurd h (notMem_empty _)⟩
      | succ k ih =>
          intro S hS hc
          obtain ⟨u, huS, hsink⟩ := hacyc i S hS (Finset.card_pos.mp (by omega))
          obtain ⟨ord', hord'⟩ := ih (S.erase u) ((Finset.erase_subset u S).trans hS)
            (by rw [Finset.card_erase_of_mem huS, hc]; omega)
          refine ⟨fun v => if v = u then k + 1 + ∑ x : Fin n, ord' x else ord' v, fun a ha b hb hab => ?_⟩
          have hne_a : a ≠ u := fun heq => by subst heq; rw [hsink b hb] at hab; cases hab
          by_cases hbu : b = u
          · subst hbu
            simp only [hne_a, ↓reduceIte]
            have hle : ord' a ≤ ∑ x : Fin n, ord' x :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            omega
          · simp only [hne_a, hbu, ↓reduceIte]
            exact hord' a (Finset.mem_erase.mpr ⟨hne_a, ha⟩) b (Finset.mem_erase.mpr ⟨hbu, hb⟩) hab
    obtain ⟨ord, hord⟩ := htopo (D.outNbrs i).card (D.outNbrs i) Subset.rfl rfl
    -- Directly evaluate the FAS bound using `ord`!
    by_cases hOne : (D.outNbrs i).Nonempty
    · obtain ⟨u, huO, humax⟩ := (D.outNbrs i).exists_max_image ord hOne
      have hiu : D.adj i u = true := (Finset.mem_filter.mp huO).2
      have hno_in : ∀ w ∈ D.outNbrs i, D.adj u w = false := fun w hw =>
        Bool.eq_false_iff.mpr fun huw => by
          have := hord u huO w hw huw
          have := humax w hw
          omega
      have hsub : D.outNbrs u ⊆ Finset.univ.filter fun j => D.twoStepGap i j = true := fun w hw => by
        have huw : D.adj u w = true := (Finset.mem_filter.mp hw).2
        have hwni : w ∉ D.outNbrs i := fun hwi => by rw [hno_in w hwi] at huw; cases huw
        have hna : D.adj i w = false := Bool.eq_false_iff.mpr fun h =>
          hwni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hne : i ≠ w := by rintro rfl; rw [D.antisymm i u hiu] at huw; cases huw
        have hnba : D.adj w i = false := Bool.eq_false_iff.mpr fun h => hnt ⟨i, u, w, hiu, huw, h⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, D.isGap_eq_true_iff,
          D.hasWalkBool_eq_true_iff]
        exact ⟨⟨hne, hna, hnba⟩, ⟨u, hiu, w, huw, rfl⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_filter] at hc
      change (D.outNbrs u).card ≤ _ at hc
      change D.outDeg u ≤ _ at hc
      rwa [hreg u, ← hreg i] at hc
    · change (D.outNbrs i).card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hOne]; simp
  have hA_le_N2 : arcCount D ≤ ∑ i : Fin n, ∑ j : Fin n, if D.twoStepGap i j = true then 1 else 0 := by
    have hsum_out : arcCount D = ∑ i : Fin n, D.outDeg i := by
      rw [arcCount_eq_sum_ite]
      exact Finset.sum_congr rfl fun i _ => by
        change _ = (D.outNbrs i).card; rw [OrientedDigraph.outNbrs, Finset.card_filter]
    rw [hsum_out]; exact Finset.sum_le_sum fun i _ => hrow_le i
  have hex := qfree4_excess_partition D hfree
  dsimp only at hex
  have hex' : (4 * arcCount D + 2 * twoHoleCount D : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    have : (arcCount D : ℤ) ≤
        ((∑ i : Fin n, ∑ j : Fin n, if D.twoStepGap i j = true then 1 else 0 : ℕ) : ℤ) := by
      exact_mod_cast hA_le_N2
    linarith
  by_cases hn0 : n = 0
  · subst hn0; simp [arcCount_eq_sum_ite, twoHoleCount]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hZ : ((4 * arcCount D + 2 * twoHoleCount D : ℕ) : ℤ) ≤ ((n * (n - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
      exact_mod_cast hex'
    exact_mod_cast hZ

/-! ### Part 4 — Universal `QFree(4)` Gap-Connectivity (`Ext #1 Thm 8(1)`) -/

/-- **Theorem 8(1) (`Ext #1`) — Universal `QFree(4)` Gap-Connectivity:**
    EVERY strongly connected `QFree(4)` oriented digraph (`n ≥ 2`) has a connected gap graph
    (zero primeness, saturation, or Eulerian hypotheses!). -/
theorem stronglyConnected_qfree4_gap_connected {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hSC : ∀ u v : Fin n, u ≠ v → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v)
    (V1 : Finset (Fin n)) (hV1_ne : V1.Nonempty) (hV1_lt : V1 ≠ Finset.univ) :
    ∃ u ∈ V1, ∃ v ∉ V1, D.isGap u v = true := by
  by_contra hno_gap
  push Not at hno_gap
  let V2 : Finset (Fin n) := V1ᶜ
  have hV2_ne : V2.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hV1_lt (Finset.eq_univ_iff_forall.mpr fun v => by
      by_contra hv; have : v ∈ V2 := Finset.mem_compl.mpr hv; simp [hemp] at this)
  have hno_gap' : ∀ u ∈ V1, ∀ v ∈ V2, D.adj u v = true ∨ D.adj v u = true := fun u hu v hv => by
    have hng : D.isGap u v = false := Bool.eq_false_iff.mpr (hno_gap u hu v (Finset.mem_compl.mp hv))
    have hne : u ≠ v := fun heq => (Finset.mem_compl.mp hv) (heq ▸ hu)
    by_contra hneither; push Not at hneither
    have ht : D.isGap u v = true := (D.isGap_eq_true_iff u v).mpr
      ⟨hne, Bool.eq_false_iff.mpr hneither.1, Bool.eq_false_iff.mpr hneither.2⟩
    rw [ht] at hng; cases hng
  -- Total preorder on `{O_x ∩ V2 : x ∈ V1}` by `QFree(4)`.
  have htot : ∀ x ∈ V1, ∀ y ∈ V1,
      D.outNbrs x ∩ V2 ⊆ D.outNbrs y ∩ V2 ∨ D.outNbrs y ∩ V2 ⊆ D.outNbrs x ∩ V2 := by
    intro x hx y hy
    by_contra hboth; push Not at hboth
    obtain ⟨v, hv1, hv2⟩ := Finset.not_subset.mp hboth.1
    obtain ⟨w, hw1, hw2⟩ := Finset.not_subset.mp hboth.2
    have hvV2 : v ∈ V2 := (Finset.mem_inter.mp hv1).2
    have hwV2 : w ∈ V2 := (Finset.mem_inter.mp hw1).2
    have hxv : D.adj x v = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).1).2
    have hyw : D.adj y w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).1).2
    have hvy : D.adj v y = true := (hno_gap' y hy v hvV2).resolve_left fun hyv =>
      hv2 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩, hvV2⟩)
    have hwx : D.adj w x = true := (hno_gap' x hx w hwV2).resolve_left fun hxw =>
      hw2 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩, hwV2⟩)
    exact hfree ⟨4, by omega, by omega, x, v, hxv, y, hvy, w, hyw, x, hwx, rfl⟩
  -- Arc monotonicity inside `V1`: `u → u' → O_{u'} ∩ V2 ⊆ O_u ∩ V2`.
  have hmono : ∀ u ∈ V1, ∀ u' ∈ V1, D.adj u u' = true →
      D.outNbrs u' ∩ V2 ⊆ D.outNbrs u ∩ V2 := fun u hu u' _ huu' v hv => by
    have hvV2 := (Finset.mem_inter.mp hv).2
    have hu'v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvV2⟩
    exact (hno_gap' u hu v hvV2).resolve_right fun hvu =>
      hfree ⟨3, by omega, by omega, u, u', huu', v, hu'v, u, hvu, rfl⟩
  -- Pick `x0 ∈ V1` minimizing `|O_x ∩ V2|`.
  obtain ⟨x0, hx0, hmin⟩ := V1.exists_min_image (fun x => (D.outNbrs x ∩ V2).card) hV1_ne
  let M : Finset (Fin n) := D.outNbrs x0 ∩ V2
  have hM_sub : ∀ x ∈ V1, M ⊆ D.outNbrs x ∩ V2 := fun x hx =>
    (htot x0 hx0 x hx).elim id fun hsub =>
      (Finset.eq_of_subset_of_card_le hsub (hmin x hx)).symm.subset
  have hno_exit : ∀ (S : Finset (Fin n)), S.Nonempty → S ≠ Finset.univ →
      (∀ u ∈ S, ∀ z : Fin n, D.adj u z = true → z ∈ S) → False := by
    intro S hSne hSlt hcl
    obtain ⟨u, huS⟩ := hSne
    obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
      by_contra hall; push Not at hall; exact hSlt (Finset.eq_univ_iff_forall.mpr hall)
    have hne : u ≠ v := fun heq => hv (heq ▸ huS)
    obtain ⟨t, _, hw⟩ := hSC u v hne
    have hreach : ∀ k a b, D.hasWalk k a b → a ∈ S → b ∈ S := by
      intro k; induction k with
      | zero => intro a b h ha; change a = b at h; rwa [← h]
      | succ k ih => intro a b ⟨c, hac, hcb⟩ ha; exact ih c b hcb (hcl a ha c hac)
    exact hv (hreach t u v hw huS)
  by_cases hM0 : M = ∅
  · let Amin : Finset (Fin n) := V1.filter fun x => D.outNbrs x ∩ V2 = ∅
    have hAne : Amin.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hM0⟩⟩
    have hAlt : Amin ≠ Finset.univ := fun heq => by
      obtain ⟨v, hv⟩ := hV2_ne
      have : v ∈ Amin := by rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mp this).1
    refine hno_exit Amin hAne hAlt fun u hu z huz => ?_
    obtain ⟨huV1, huM⟩ := Finset.mem_filter.mp hu
    have hzV1 : z ∈ V1 := by
      by_contra hzn
      have hzV2 : z ∈ V2 := Finset.mem_compl.mpr hzn
      have : z ∈ D.outNbrs u ∩ V2 := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, hzV2⟩
      simp [huM] at this
    refine Finset.mem_filter.mpr ⟨hzV1, Finset.subset_empty.mp ?_⟩
    rw [← huM]; exact hmono u huV1 z hzV1 huz
  · have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM0
    have hMlt : M ≠ Finset.univ := fun heq => by
      have : x0 ∈ M := by rw [heq]; exact Finset.mem_univ x0
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp this).2) hx0
    refine hno_exit M hMne hMlt fun v hv z hvz => ?_
    have hvV2 : v ∈ V2 := (Finset.mem_inter.mp hv).2
    by_cases hzV1 : z ∈ V1
    · have hzv : D.adj z v = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (hM_sub z hzV1 hv)).1).2
      rw [D.antisymm z v hzv] at hvz; cases hvz
    · have hzV2 : z ∈ V2 := Finset.mem_compl.mpr hzV1
      have hx0v : D.adj x0 v = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
      have hx0z : D.adj x0 z = true := (hno_gap' x0 hx0 z hzV2).resolve_right fun hzx0 =>
        hfree ⟨3, by omega, by omega, x0, v, hx0v, z, hvz, x0, hzx0, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0z⟩, hzV2⟩

/-! ### Part 5 — All-Length Complementary Hosts (`Astra DATG v12 §IV.1`) -/

/-- A complementary host `a : Fin n → Fin n → ℕ` for `(D, q)` assigns `a_{ij} ∈ [1, q]`
    with `a_{ij} + a_{ji} = q + 1` and forbids any walk `i ↝_t j` with `1 ≤ t < a_{ij}`. -/
def IsComplementaryHost {n : ℕ} (D : OrientedDigraph n) (q : ℕ)
    (a : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    1 ≤ a i j ∧ a i j ≤ q ∧ a i j + a j i = q + 1 ∧
    ∀ t : ℕ, 1 ≤ t → t < a i j → ¬D.hasWalk t i j

/-- **All-Length Complementary Host Characterization (`Astra DATG v12 §IV.1`):**
    For every `q ≥ 2` and every finite oriented digraph `D`,
    `¬D.hasDirectedCycleLe q ↔ ∃ a, IsComplementaryHost D q a`. -/
theorem qfree_iff_exists_complementaryHost {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n) :
    ¬D.hasDirectedCycleLe q ↔ ∃ a : Fin n → Fin n → ℕ, IsComplementaryHost D q a := by
  constructor
  · intro hfree
    let d : Fin n → Fin n → ℕ := fun i j =>
      if h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ q ∧ D.hasWalk t i j then Nat.find h else q
    have hd_bd : ∀ i j : Fin n, 1 ≤ d i j ∧ d i j ≤ q := fun i j => by
      dsimp [d]; split_ifs with h
      · have hs := Nat.find_spec h; exact ⟨hs.1, hs.2.1⟩
      · exact ⟨by omega, le_rfl⟩
    have hd_min : ∀ (i j : Fin n) (t : ℕ), 1 ≤ t → t < d i j → ¬D.hasWalk t i j := by
      intro i j t ht1 hlt hw
      dsimp [d] at hlt; split_ifs at hlt with h
      · exact Nat.find_min h hlt ⟨ht1, by have := (Nat.find_spec h).2.1; omega, hw⟩
      · exact h ⟨t, ht1, hlt.le, hw⟩
    have hd_sum : ∀ i j : Fin n, d i j + d j i ≥ q + 1 := fun i j => by
      by_contra hlt; push Not at hlt
      dsimp [d] at hlt
      by_cases h1 : ∃ t : ℕ, 1 ≤ t ∧ t ≤ q ∧ D.hasWalk t i j <;>
        by_cases h2 : ∃ t : ℕ, 1 ≤ t ∧ t ≤ q ∧ D.hasWalk t j i <;>
        simp only [h1, h2, ↓reduceDIte] at hlt
      · have s1 := Nat.find_spec h1
        have s2 := Nat.find_spec h2
        exact hfree ⟨Nat.find h1 + Nat.find h2, by omega, by omega, i, D.hasWalk_trans s1.2.2 s2.2.2⟩
      · have s1 := Nat.find_spec h1; omega
      · have s2 := Nat.find_spec h2; omega
      · omega
    let a : Fin n → Fin n → ℕ := fun i j => if i.val < j.val then d i j else q + 1 - d j i
    refine ⟨a, fun i j hne => ?_⟩
    have h1 := hd_bd i j; have h2 := hd_bd j i; have hs := hd_sum i j
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hnot : ¬j.val < i.val := by omega
      simp only [a, hlt, hnot, ↓reduceIte]
      exact ⟨h1.1, h1.2, by omega, hd_min i j⟩
    · have hnot : ¬i.val < j.val := by omega
      simp only [a, hgt, hnot, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, fun t ht1 ht2 => hd_min i j t ht1 (by omega)⟩
  · rintro ⟨a, ha⟩ ⟨t, ht1, htq, v, hw⟩
    cases t with
    | zero => omega
    | succ t' =>
        obtain ⟨w, hvw, hwv⟩ := hw
        have hne : v ≠ w := by rintro rfl; rw [D.irrefl] at hvw; cases hvw
        have havw := ha v w hne
        have hawv := ha w v hne.symm
        have ha1 : a v w = 1 := by
          by_contra hne1
          exact havw.2.2.2 1 le_rfl (by omega) ⟨w, hvw, rfl⟩
        have haq : a w v = q := by omega
        cases t' with
        | zero => change w = v at hwv; exact hne hwv.symm
        | succ t'' => exact hawv.2.2.2 (t'' + 1) (by omega) (by omega) hwv

/-! ### Part 6 — Walk-Observation Conditional-Variance Identity
    (`Astra DATG v12 Eq. 0.1`) -/

/-- **Common Calculation (`Astra DATG v12` Eq. 0.1) — Walk-Observation Conditional-Variance Decomposition:**
    For any finite walk space `W`, endpoint space `B`, endpoint map `e : W → B`, positive weights `m`,
    features `f : W → Fin d → ℝ`, and probe `u : Fin d → ℝ`, the quadratic form of
    `G = ∑_w m_w f_w f_wᵀ` splits identically into the between-fiber term
    `∑_b (J_b)² / z_b` plus the nonnegative within-fiber conditional variance! -/
theorem walk_observation_covariance_decomp {W B : Type*} [Fintype W] [Fintype B] [DecidableEq B]
    {d : ℕ} (e : W → B) (m : W → ℝ) (hm : ∀ w : W, 0 < m w)
    (f : W → Fin d → ℝ) (u : Fin d → ℝ) :
    let ip : W → ℝ := fun w => ∑ k : Fin d, u k * f w k
    let z : B → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w
    let J : B → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * ip w
    let μ : B → ℝ := fun b => J b / z b
    (∑ w : W, m w * (ip w) ^ 2 =
      (∑ b : B, (J b) ^ 2 / z b) +
      (∑ b : B, ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * (ip w - μ b) ^ 2)) ∧
    (∑ b : B, (J b) ^ 2 / z b ≤ ∑ w : W, m w * (ip w) ^ 2) := by
  intro ip z J μ
  have hfiber : ∀ b : B,
      ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * (ip w) ^ 2 =
      (J b) ^ 2 / z b +
      ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * (ip w - μ b) ^ 2 := by
    intro b
    let F := Finset.univ.filter fun w => e w = b
    by_cases hF : F = ∅
    · simp [z, J, μ, F, hF]
    · have hz_pos : 0 < z b :=
        Finset.sum_pos (fun w _ => hm w) (Finset.nonempty_iff_ne_empty.mpr hF)
      have hexp : ∑ w ∈ F, m w * (ip w - μ b) ^ 2 =
          (∑ w ∈ F, m w * (ip w) ^ 2) - 2 * μ b * (∑ w ∈ F, m w * ip w) +
          (μ b) ^ 2 * (∑ w ∈ F, m w) := by
        have hpt : ∀ w ∈ F, m w * (ip w - μ b) ^ 2 =
            m w * (ip w) ^ 2 - 2 * μ b * (m w * ip w) + (μ b) ^ 2 * m w := fun w _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      change ∑ w ∈ F, m w * (ip w) ^ 2 = (J b) ^ 2 / z b + ∑ w ∈ F, m w * (ip w - μ b) ^ 2
      rw [hexp]
      change ∑ w ∈ F, m w * (ip w) ^ 2 = (J b) ^ 2 / z b +
        ((∑ w ∈ F, m w * (ip w) ^ 2) - 2 * μ b * J b + (μ b) ^ 2 * z b)
      dsimp [μ]; field_simp [hz_pos.ne']; ring
  have hpart : ∑ w : W, m w * (ip w) ^ 2 =
      ∑ b : B, ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * (ip w) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := e) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hdecomp : ∑ w : W, m w * (ip w) ^ 2 =
      (∑ b : B, (J b) ^ 2 / z b) +
      (∑ b : B, ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * (ip w - μ b) ^ 2) := by
    rw [hpart, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => hfiber b
  refine ⟨hdecomp, ?_⟩
  have hnn : 0 ≤ ∑ b : B, ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * (ip w - μ b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => mul_nonneg (hm w).le (sq_nonneg _)
  linarith

/-- **Refinement Monotonicity (`Astra DATG v12` §0):**
    Refining the endpoint map (`e₂ = π ∘ e₁`) monotonically increases the between-fiber
    quadratic form `∑_b (J_b)² / z_b` in PSD order! -/
theorem walk_observation_refinement_mono {W B1 B2 : Type*}
    [Fintype W] [Fintype B1] [Fintype B2] [DecidableEq B1] [DecidableEq B2]
    {d : ℕ} (e1 : W → B1) (π : B1 → B2) (m : W → ℝ) (hm : ∀ w : W, 0 < m w)
    (f : W → Fin d → ℝ) (u : Fin d → ℝ) :
    let e2 : W → B2 := π ∘ e1
    let ip : W → ℝ := fun w => ∑ k : Fin d, u k * f w k
    let z1 : B1 → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e1 w = b), m w
    let J1 : B1 → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e1 w = b), m w * ip w
    let z2 : B2 → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e2 w = b), m w
    let J2 : B2 → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e2 w = b), m w * ip w
    ∑ b2 : B2, (J2 b2) ^ 2 / z2 b2 ≤ ∑ b1 : B1, (J1 b1) ^ 2 / z1 b1 := by
  intro e2 ip z1 J1 z2 J2
  have hpart : ∑ b1 : B1, (J1 b1) ^ 2 / z1 b1 =
      ∑ b2 : B2, ∑ b1 ∈ Finset.univ.filter (fun b1 => π b1 = b2), (J1 b1) ^ 2 / z1 b1 :=
    (Finset.sum_fiberwise_of_maps_to (g := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart]
  refine Finset.sum_le_sum fun b2 _ => ?_
  let F1 := Finset.univ.filter fun b1 : B1 => π b1 = b2
  have hz_eq : z2 b2 = ∑ b1 ∈ F1, z1 b1 := by
    dsimp [z2, z1, F1, e2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := e1)
      (s := Finset.univ.filter fun w => π (e1 w) = b2) (t := Finset.univ.filter fun b1 => π b1 = b2)
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)]
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_filter.mp hb1).2, h⟩⟩
  have hJ_eq : J2 b2 = ∑ b1 ∈ F1, J1 b1 := by
    dsimp [J2, J1, F1, e2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := e1)
      (s := Finset.univ.filter fun w => π (e1 w) = b2) (t := Finset.univ.filter fun b1 => π b1 = b2)
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)]
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_filter.mp hb1).2, h⟩⟩
  have hz1_nn : ∀ b1 : B1, 0 ≤ z1 b1 := fun b1 =>
    Finset.sum_nonneg fun w _ => (hm w).le
  by_cases hz2 : z2 b2 = 0
  · rw [hz2, div_zero]
    exact Finset.sum_nonneg fun b1 _ => div_nonneg (sq_nonneg _) (hz1_nn b1)
  · have hz2_pos : 0 < z2 b2 := lt_of_le_of_ne (by rw [hz_eq]; exact Finset.sum_nonneg fun _ _ => hz1_nn _) (Ne.symm hz2)
    let μ2 : ℝ := J2 b2 / z2 b2
    have hsq_nn : 0 ≤ ∑ b1 ∈ F1,
        (if z1 b1 = 0 then 0 else z1 b1 * (J1 b1 / z1 b1 - μ2) ^ 2) :=
      Finset.sum_nonneg fun b1 _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hz1_nn b1) (sq_nonneg _)
    have hterm : ∀ b1 ∈ F1,
        (if z1 b1 = 0 then 0 else z1 b1 * (J1 b1 / z1 b1 - μ2) ^ 2) =
        (J1 b1) ^ 2 / z1 b1 - 2 * μ2 * J1 b1 + μ2 ^ 2 * z1 b1 := fun b1 _ => by
      by_cases h0 : z1 b1 = 0
      · have hemp : Finset.univ.filter (fun w => e1 w = b1) = ∅ := by
          by_contra hne
          have hpos : 0 < z1 b1 := Finset.sum_pos (fun w _ => hm w)
            (Finset.nonempty_iff_ne_empty.mpr hne)
          linarith
        have hJ0 : J1 b1 = 0 := by simp [J1, hemp]
        simp [h0, hJ0]
      · simp only [ite_eq_right h0]; field_simp [h0]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hJ_eq, ← hz_eq] at hsq_nn
    have heq : (∑ b1 ∈ F1, (J1 b1) ^ 2 / z1 b1) - 2 * μ2 * J2 b2 + μ2 ^ 2 * z2 b2 =
        (∑ b1 ∈ F1, (J1 b1) ^ 2 / z1 b1) - (J2 b2) ^ 2 / z2 b2 := by
      dsimp [μ2]; field_simp [hz2_pos.ne']; ring
    linarith

end DATG.Capstone
