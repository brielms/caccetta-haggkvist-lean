/-
  LeanCH/DATG/TwinCompletedBHGAndRegularHubs.lean
  Stage `§5.30` Modular Leaf Module #3 (Module 50) — Twin-Completed Bilateral
  Half-Girth Operator `Ω_q^{twin}(D)` (`UNIF-TWIN-q` / `Conj BHG-TWIN`), Exact
  Block/Circulant-Blowup Equivalence, Unified All-`q` All-`k` All-`L ≥ kq+1`
  Linear-Ramp `MASTER-Q` Closure, 4-Line Uniform-Rayleigh `δ⁺ = 5` Non-Eulerian
  `CH(4)`, General-`δ⁺` Exact Twin–Codegree–TT–Variance Cancellation Laws, AND
  All-`δ⁺` (`d ≥ 5`) Regular-Hub Uniform-Rayleigh Closure of Unrestricted
  Non-Eulerian `CH(4)` (`V75` Thms 1–5):

  - **Part 1 — Foundational Operator Theory, Bridges, & Exact Block/Circulant-Blowup Equivalence (`V75` Thm 1):**
    `hasOutTwin`, `hasInTwin`, `omegaTwin`, `omegaPlus`, `UnifTwinQHolds`, `ConjBHGTwinEvenHolds`,
    `omegaTwin_bounds_rev_and_bhg_dom`, `omegaTwin_unif_and_evenQ_cs_bridge`,
    `blockBlowupDigraph`, `omegaTwin_blockBlowup_exact`, `circulantDigraph`,
    `unifTwinQ_iff_circUnifQ`.
  - **Part 2 — Row-Stochastic `MASTER-Q` Domination & Unified All-`q` All-`k` Linear-Ramp Closure (`V75` Thm 2):**
    `masterQ_domination_implies_circUnif_and_blowup`, `circHoleBase`,
    `linearRamp_masterQ_shiftedHole_cyclicBlowup_allQ`,
    `tightSawtooth_omegaTwin_eq_allOnes_and_closure`.
  - **Part 3 — General-`δ⁺` Exact Twin–Codegree–TT–Variance Cancellation Laws & `CLIQUE-TWIN-LB` (`V75` Thm 4):**
    `omegaTwin_variance_codegree_tt_cancellation_laws`,
    `omegaTwin_clique_twin_deficit_lb`.
  - **Part 4 — All-`δ⁺` (`d ≥ 5`) Regular-Hub Uniform-Rayleigh Closure & 4-Line `δ⁺ = 5` Collapse (`V75` Thms 3 & 5):**
    `omegaTwin_allDelta_regularHub_ch4_closure`,
    `omegaTwin_ch4_delta5_uniform_rayleigh`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.StrongConnThresholdAndFourRegAllQ

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Foundational Operator Theory, Bridges, & Exact Block/Circulant-
             Blowup Equivalence (`V75` Thm 1)
    ========================================================================== -/

/-- Out-twin predicate `(A Aᵀ)_{ij} > 0`: `i` and `j` share a common out-neighbor. -/
def hasOutTwin {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) : Prop :=
  ∃ w : Fin n, D.adj i w = true ∧ D.adj j w = true

/-- In-twin predicate `(Aᵀ A)_{ij} > 0`: `i` and `j` share a common in-neighbor. -/
def hasInTwin {n : ℕ} (D : OrientedDigraph n) (i j : Fin n) : Prop :=
  ∃ w : Fin n, D.adj w i = true ∧ D.adj w j = true

/-- **Twin-Completed Bilateral Half-Girth `0-1` Operator (`V75`):**
    `Ω_q^{twin}(D) := 1[I + H_{⌈q/2⌉}(D) + H_{⌊q/2⌋}(D)ᵀ + A Aᵀ + Aᵀ A > 0]`. -/
noncomputable def omegaTwin {n : ℕ} (D : OrientedDigraph n) (q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j ∨ D.cumBall ((q + 1) / 2) i j = true ∨ D.cumBall (q / 2) j i = true ∨
       hasOutTwin D i j ∨ hasInTwin D i j then 1 else 0

/-- **One-Sided Twin-Completed BHG `0-1` Operator (`V75`):**
    `Ω_q^+(D) := 1[I + H_{⌈q/2⌉}(D) + H_{⌊q/2⌋}(D)ᵀ + A Aᵀ > 0]`. -/
noncomputable def omegaPlus {n : ℕ} (D : OrientedDigraph n) (q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j ∨ D.cumBall ((q + 1) / 2) i j = true ∨ D.cumBall (q / 2) j i = true ∨
       hasOutTwin D i j then 1 else 0

/-- **Uniform Pair-Counting Twin-Completed BHG Conjecture (`UNIF-TWIN-q`):**
    For every finite nonempty `QFree(q)` oriented digraph `D` with `δ⁺(D) ≥ d`,
    `1ᵀ Ω_q^{twin}(D) 1 ≥ (q * d + 1) * n`. -/
def UnifTwinQHolds (q : ℕ) : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
    (∀ v : Fin n, d ≤ (D.outNbrs v).card) →
    (((q * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j

/-- **Even-`q` Rayleigh Form of `Conj BHG-TWIN` (Zero Spectral Imports!):**
    For every finite nonempty `QFree(2r)` oriented digraph `D` with `δ⁺(D) ≥ d`,
    there exists a nonzero nonnegative test vector `x : Fin n → ℝ` with
    `xᵀ Ω_{2r}^{twin}(D) x ≥ (2r * d + 1) * ‖x‖_2²`. -/
def ConjBHGTwinEvenHolds (r : ℕ) : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe (2 * r) →
    (∀ v : Fin n, d ≤ (D.outNbrs v).card) →
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧
      ((2 * r * d + 1 : ℕ) : ℝ) * (∑ i : Fin n, (x i) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, omegaTwin D (2 * r) i j * x i * x j

private lemma cumBall_mp' {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : D.cumBall r u v = true) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v :=
  (D.cumBall_eq_true_iff r u v).mp h

private lemma cumBall_mpr' {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v) : D.cumBall r u v = true :=
  (D.cumBall_eq_true_iff r u v).mpr h

private lemma rev_cumBall_iff' {n r : ℕ} (D : OrientedDigraph n) (i j : Fin n) :
    D.rev.cumBall r i j = true ↔ D.cumBall r j i = true := by
  simp only [OrientedDigraph.cumBall_eq_true_iff]
  have hwalk : ∀ (t : ℕ) (a b : Fin n), D.rev.hasWalk t a b ↔ D.hasWalk t b a := by
    intro t; induction t with
    | zero => intro a b; exact eq_comm
    | succ t ih =>
        intro a b; constructor
        · rintro ⟨z, haz, hzb⟩; exact D.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
        · intro hba
          have hlast : ∀ (s : ℕ) (x y : Fin n), D.hasWalk (s + 1) x y →
              ∃ z, D.hasWalk s x z ∧ D.adj z y = true := by
            intro s; induction s with
            | zero => intro x y ⟨z, hxz, hzy⟩; change z = y at hzy; subst hzy; exact ⟨x, rfl, hxz⟩
            | succ s ihs => intro x y ⟨u, hxu, huy⟩; obtain ⟨z, huz, hzy⟩ := ihs u y huy; exact ⟨z, ⟨u, hxu, huz⟩, hzy⟩
          obtain ⟨z, hbz, hza⟩ := hlast t b a hba
          exact ⟨z, hza, (ih z b).mpr hbz⟩
  exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (hwalk t i j).mp hw⟩,
         fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (hwalk t i j).mpr hw⟩⟩

/-- **Foundational Operator Bounds, Reversal Invariance, Symmetry, & BHG Domination (`V75` Thm 1(a),(b),(d)):**
    1. Entrywise binary ceiling `omegaTwin D q i j ∈ {0, 1}` (hence `0 ≤ Ω_q^{twin} ≤ J_n`).
    2. Exact reversal invariance `omegaTwin D.rev q = (omegaTwin D q)ᵀ` for ALL `q` (even & odd!).
    3. Exact symmetry `(omegaTwin D (2*r))ᵀ = omegaTwin D (2*r)` for ALL even `q = 2r`.
    4. Automatic inheritance of ALL `V68` closures: on `QFree(q)`, `bhgMat D q ≤ omegaPlus D q ≤ omegaTwin D q`! -/
theorem omegaTwin_bounds_rev_and_bhg_dom {n q : ℕ} (D : OrientedDigraph n) :
    (∀ i j : Fin n, (omegaTwin D q i j = 0 ∨ omegaTwin D q i j = 1) ∧
      0 ≤ omegaTwin D q i j ∧ omegaTwin D q i j ≤ 1) ∧
    omegaTwin D.rev q = (omegaTwin D q)ᵀ ∧
    (∀ r : ℕ, (omegaTwin D (2 * r))ᵀ = omegaTwin D (2 * r)) ∧
    (¬D.hasDirectedCycleLe q → ∀ i j : Fin n,
      bhgMat D q i j ≤ omegaPlus D q i j ∧ omegaPlus D q i j ≤ omegaTwin D q i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only [omegaTwin, Matrix.of_apply]; split_ifs
    · exact ⟨Or.inr rfl, by norm_num, le_rfl⟩
    · exact ⟨Or.inl rfl, le_rfl, by norm_num⟩
  · ext i j; simp only [omegaTwin, Matrix.transpose_apply, Matrix.of_apply]
    have h1 : D.rev.cumBall ((q + 1) / 2) i j = true ↔ D.cumBall ((q + 1) / 2) j i = true :=
      rev_cumBall_iff' D i j
    have h2 : D.rev.cumBall (q / 2) j i = true ↔ D.cumBall (q / 2) i j = true :=
      rev_cumBall_iff' D j i
    have h3 : hasOutTwin D.rev i j ↔ hasInTwin D j i := by
      simp only [hasOutTwin, hasInTwin, OrientedDigraph.rev]; exact exists_congr fun _ => and_comm
    have h4 : hasInTwin D.rev i j ↔ hasOutTwin D j i := by
      simp only [hasOutTwin, hasInTwin, OrientedDigraph.rev]; exact exists_congr fun _ => and_comm
    have heq : (i = j) ↔ (j = i) := eq_comm
    congr 1; exact propext (by tauto)
  · intro r; ext i j; simp only [omegaTwin, Matrix.transpose_apply, Matrix.of_apply]
    have hq1 : (2 * r + 1) / 2 = r := by omega
    have hq2 : (2 * r) / 2 = r := by omega
    rw [hq1, hq2]
    have h3 : hasOutTwin D j i ↔ hasOutTwin D i j := exists_congr fun _ => and_comm
    have h4 : hasInTwin D j i ↔ hasInTwin D i j := exists_congr fun _ => and_comm
    have heq : (j = i) ↔ (i = j) := eq_comm
    congr 1; exact propext (by tauto)
  · intro hfree i j
    have hbd := (bhg_support_disjoint_and_rev_invariance D hfree).1 i j
    constructor
    · dsimp only [omegaPlus, Matrix.of_apply]
      split_ifs with h
      · exact hbd.2.2
      · push Not at h
        have h1 : i ≠ j := h.1
        have h2 : ¬(D.cumBall ((q + 1) / 2) i j = true) := h.2.1
        have h3 : ¬(D.cumBall (q / 2) j i = true) := h.2.2.1
        simp [bhgMat, Matrix.of_apply, h1, h2, h3]
    · dsimp only [omegaPlus, omegaTwin, Matrix.of_apply]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by tauto)
      · norm_num
      · exact le_rfl

/-- **Master `UNIF-TWIN-q` & Even-`q` Cauchy–Schwarz Closure Bridges (`V75` Thm 1(b)–(c)):**
    1. **2-Line ALL-`q` (Even & Odd!) Bridge:** `UnifTwinQHolds q → LiteralAllQCH q`.
    2. **3-Line Zero-Spectral Even-`q` Cauchy–Schwarz Bridge:**
       For ANY `r`, ANY `D : OrientedDigraph n`, and ANY nonzero `x ≥ 0`:
       `c * ∑ (x i)^2 ≤ ∑ i, ∑ j, omegaTwin D (2*r) i j * x i * x j ⇒ c ≤ n`!
       Hence `ConjBHGTwinEvenHolds r → LiteralAllQCH (2 * r)`!
    3. **Direct Strengthening:** `UnifTwinQHolds (2 * r) → ConjBHGTwinEvenHolds r`.
    4. **Monotonicity under Subdigraph Inclusion:** if `∀ u v, D'.adj u v = true → D.adj u v = true`,
       then `omegaTwin D' q i j ≤ omegaTwin D q i j` entrywise! -/
theorem omegaTwin_unif_and_evenQ_cs_bridge :
    (∀ q : ℕ, UnifTwinQHolds q → LiteralAllQCH q) ∧
    (∀ {n r : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ),
      (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → ∀ c : ℝ,
      c * (∑ i : Fin n, (x i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D (2 * r) i j * x i * x j →
      c ≤ (n : ℝ)) ∧
    (∀ r : ℕ, ConjBHGTwinEvenHolds r → LiteralAllQCH (2 * r)) ∧
    (∀ r : ℕ, UnifTwinQHolds (2 * r) → ConjBHGTwinEvenHolds r) ∧
    (∀ {n q : ℕ} (D' D : OrientedDigraph n),
      (∀ u v, D'.adj u v = true → D.adj u v = true) →
      ∀ i j : Fin n, omegaTwin D' q i j ≤ omegaTwin D q i j) := by
  have hcs_bridge : ∀ {n r : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ),
      (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → ∀ c : ℝ,
      c * (∑ i : Fin n, (x i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D (2 * r) i j * x i * x j →
      c ≤ (n : ℝ) := by
    intro n r D x hx_nn hx_pos c hray
    have hnorm_pos : 0 < ∑ i : Fin n, (x i) ^ 2 := by
      obtain ⟨i0, hi0⟩ := hx_pos
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, sq_pos_of_pos hi0⟩
    have hquad_le : ∑ i : Fin n, ∑ j : Fin n, omegaTwin D (2 * r) i j * x i * x j ≤ (∑ i : Fin n, x i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hle1 : omegaTwin D (2 * r) i j ≤ 1 := ((omegaTwin_bounds_rev_and_bhg_dom D).1 i j).2.2
      have hnn : 0 ≤ x i * x j := mul_nonneg (hx_nn i) (hx_nn j)
      nlinarith
    have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
          2 * ((n : ℝ) * ∑ i : Fin n, (x i) ^ 2 - (∑ i : Fin n, x i) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : ∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j = 2 * (∑ i : Fin n, x i) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have h3 : ∑ i : Fin n, (n : ℝ) * (x i) ^ 2 = (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
          rw [← Finset.mul_sum]
        rw [h1, h3]; ring
      linarith
    nlinarith
  refine ⟨?_, hcs_bridge, ?_, ?_, ?_⟩
  · -- (1) 2-Line ALL-`q` bridge `UnifTwinQHolds q → LiteralAllQCH q`
    intro q hunif n hn D hdeg
    by_contra hfree
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ (fun v : Fin n => (D.outNbrs v).card) hne
    set d := (D.outNbrs v0).card
    have hlb := hunif n d hn D hfree (fun v => hv0_min v (Finset.mem_univ v))
    have hub : ∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j ≤ ((n * n : ℕ) : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ((omegaTwin_bounds_rev_and_bhg_dom D).1 i j).2.2
        _ = ((n * n : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
    have hnat : (q * d + 1) * n ≤ n * n := by exact_mod_cast hlb.trans hub
    have hqd : q * d + 1 ≤ n := Nat.le_of_mul_le_mul_right hnat hn
    have hdeg0 : n ≤ q * d := hdeg v0
    omega
  · -- (3) 3-Line even-`q` Cauchy–Schwarz bridge `ConjBHGTwinEvenHolds r → LiteralAllQCH (2 * r)`
    intro r hconj n hn D hdeg
    by_contra hfree
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ (fun v : Fin n => (D.outNbrs v).card) hne
    set d := (D.outNbrs v0).card
    obtain ⟨x, hx_nn, hx_pos, hray⟩ := hconj n d hn D hfree (fun v => hv0_min v (Finset.mem_univ v))
    have hle := hcs_bridge D x hx_nn hx_pos ((2 * r * d + 1 : ℕ) : ℝ) hray
    have hnat : 2 * r * d + 1 ≤ n := by exact_mod_cast hle
    have hdeg0 : n ≤ 2 * r * d := hdeg v0
    omega
  · -- (4) `UnifTwinQHolds (2 * r) → ConjBHGTwinEvenHolds r`
    intro r hunif n d hn D hfree hdeg
    refine ⟨fun _ => 1, fun _ => by norm_num, ⟨⟨0, hn⟩, by norm_num⟩, ?_⟩
    have hlb := hunif n d hn D hfree hdeg
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at hlb ⊢; linarith
  · -- (5) Monotonicity under spanning subdigraph inclusion
    intro n q D' D hsub i j
    have hwalk : ∀ (t : ℕ) (a b : Fin n), D'.hasWalk t a b → D.hasWalk t a b := fun t => by
      induction t with
      | zero => intro a b h; exact h
      | succ t ih => intro a b ⟨z, haz, hzb⟩; exact ⟨z, hsub a z haz, ih z b hzb⟩
    dsimp only [omegaTwin, Matrix.of_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rcases h1 with rfl | hcb1 | hcb2 | ⟨w, hw1, hw2⟩ | ⟨w, hw1, hw2⟩
      · exact Or.inl rfl
      · obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' hcb1
        exact Or.inr (Or.inl (cumBall_mpr' ⟨t, ht1, ht2, hwalk t i j hw⟩))
      · obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' hcb2
        exact Or.inr (Or.inr (Or.inl (cumBall_mpr' ⟨t, ht1, ht2, hwalk t j i hw⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hsub i w hw1, hsub j w hw2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hsub w i hw1, hsub w j hw2⟩)))
    · norm_num
    · exact le_rfl

/-- General lexicographic block blowup `H[F_0, ..., F_{m-1}]` on `Fin N` where
    `N := Fintype.card (Σ i : Fin m, Fin (s i))`. -/
noncomputable def blockBlowupDigraph {m : ℕ} (H : OrientedDigraph m) (s : Fin m → ℕ)
    (F : ∀ i : Fin m, OrientedDigraph (s i)) :
    OrientedDigraph (Fintype.card (Σ i : Fin m, Fin (s i))) :=
  let e := (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm
  { adj := fun u v =>
      if h : (e u).1 = (e v).1 then (F (e u).1).adj (e u).2 (h ▸ (e v).2)
      else H.adj (e u).1 (e v).1
    irrefl := fun u => by simp [(F (e u).1).irrefl]
    antisymm := fun u v huv => by
      by_cases h : (e u).1 = (e v).1
      · simp only [h, ↓reduceDIte] at huv
        have h' : (e v).1 = (e u).1 := h.symm
        simp only [h', ↓reduceDIte]
        generalize ha : e u = a at h h' huv ⊢
        generalize hb : e v = b at h h' huv ⊢
        rcases a with ⟨i, a2⟩; rcases b with ⟨j, b2⟩
        dsimp only at h h' huv ⊢; subst h
        exact (F i).antisymm _ _ huv
      · have h' : (e v).1 ≠ (e u).1 := Ne.symm h
        simp only [h, h', ↓reduceDIte] at huv ⊢
        exact H.antisymm _ _ huv }

private lemma sigma_cast_eq {α : Type*} {β : α → Type*} {x y : Σ i : α, β i} {k : α}
    (hx : k = x.1) (hy : k = y.1) (h2 : hx ▸ x.2 = hy ▸ y.2) : x = y := by
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
  dsimp only at hx hy h2; subst hx; subst hy; cases h2; rfl

private lemma sigma_cast_val {α : Type*} {β : α → Type*} {i : α} {a : β i} {x : Σ j : α, β j}
    (hx : x = ⟨i, a⟩) (h1 : i = x.1) : h1 ▸ x.2 = a := by
  subst hx; rfl

private lemma blowup_adj_same {m : ℕ} {s : Fin m → ℕ} {F : ∀ i : Fin m, OrientedDigraph (s i)}
    {x z : Σ i : Fin m, Fin (s i)} {k : Fin m} (hx : x.1 = k) (hz : z.1 = k) :
    (F x.1).adj x.2 ((hx.trans hz.symm) ▸ z.2) = (F k).adj (hx ▸ x.2) (hz ▸ z.2) := by
  rcases x with ⟨i, a⟩; rcases z with ⟨j, b⟩
  dsimp only at hx hz; subst hx; subst hz; rfl

/-- **Exact Block-Constancy of `Ω_q^{twin}` on ALL Lexicographic Block Blowups (`V75` Thm 1(e)):**
    For ANY base digraph `H` on `m` vertices with `δ⁺(H) ≥ 1`, ANY `q ≥ 2`, ANY positive block sizes
    `s_i ≥ 1`, and ANY internal fiber digraphs `F_i`:
    1. **Entrywise Block-Constancy:** `omegaTwin (H[F]) q u v = omegaTwin H q (block u) (block v)`!
    2. **Exact Quadratic Form Collapse:** `∑ u, ∑ v, omegaTwin (H[F]) q u v = ∑ i, ∑ j, s_i * s_j * omegaTwin H q i j`!
    3. **Exact Out-Degree Formula:** `|(H[F]).outNbrs u| = |(F i).outNbrs a| + ∑_{j ∈ O_H(i)} s_j`!
    4. **`QFree(q)` Preservation:** if `H ∈ QFree(q)` and every `F_i ∈ QFree(q)`, then `H[F] ∈ QFree(q)`! -/
theorem omegaTwin_blockBlowup_exact {m q : ℕ} (hq : 2 ≤ q) (H : OrientedDigraph m)
    (hminH : ∀ i : Fin m, (H.outNbrs i).Nonempty)
    (s : Fin m → ℕ) (hs : ∀ i : Fin m, 1 ≤ s i)
    (F : ∀ i : Fin m, OrientedDigraph (s i)) :
    let G := blockBlowupDigraph H s F
    let e := (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm
    (∀ u v, omegaTwin G q u v = omegaTwin H q (e u).1 (e v).1) ∧
    (∑ u, ∑ v, omegaTwin G q u v =
      ∑ i : Fin m, ∑ j : Fin m, (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j) ∧
    (∀ u, (G.outNbrs u).card =
      ((F (e u).1).outNbrs (e u).2).card + ∑ j ∈ H.outNbrs (e u).1, s j) ∧
    (¬H.hasDirectedCycleLe q → (∀ i, ¬(F i).hasDirectedCycleLe q) → ¬G.hasDirectedCycleLe q) := by
  intro G e
  have hwalk_proj : ∀ (t : ℕ) (u v : Fin (Fintype.card (Σ i : Fin m, Fin (s i)))),
      G.hasWalk t u v → (e u).1 ≠ (e v).1 →
      ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ t ∧ H.hasWalk t' (e u).1 (e v).1 := fun t => by
    induction t with
    | zero => intro u v hw hne; change u = v at hw; subst hw; exact absurd rfl hne
    | succ t ih =>
        intro u v ⟨z, huz, hzv⟩ hne
        by_cases h1 : (e u).1 = (e z).1
        · obtain ⟨t', ht1, ht2, hw'⟩ := ih z v hzv (h1 ▸ hne)
          exact ⟨t', ht1, by omega, h1 ▸ hw'⟩
        · have hadj : H.adj (e u).1 (e z).1 = true := by
            simpa only [G, blockBlowupDigraph, e, h1, ↓reduceDIte] using huz
          by_cases h2 : (e z).1 = (e v).1
          · exact ⟨1, le_rfl, by omega, (e z).1, hadj, h2⟩
          · obtain ⟨t', ht1, ht2, hw'⟩ := ih z v hzv h2
            exact ⟨t' + 1, by omega, by omega, (e z).1, hadj, hw'⟩
  have hwalk_lift : ∀ (t : ℕ) (u v : Fin (Fintype.card (Σ i : Fin m, Fin (s i)))),
      1 ≤ t → H.hasWalk t (e u).1 (e v).1 → G.hasWalk t u v := fun t => by
    induction t with
    | zero => intro _ _ ht; omega
    | succ t ih =>
        intro u v _ hw
        cases t with
        | zero =>
            obtain ⟨b, hub, hbv⟩ := hw; change b = (e v).1 at hbv; subst hbv
            have hne : (e u).1 ≠ (e v).1 := fun h => by rw [h, H.irrefl] at hub; cases hub
            refine ⟨v, ?_, rfl⟩
            simp only [G, blockBlowupDigraph, e, hne, ↓reduceDIte]; exact hub
        | succ t =>
            obtain ⟨b, hub, hbv⟩ := hw
            have hub_ne : (e u).1 ≠ b := fun h => by subst h; rw [H.irrefl] at hub; cases hub
            let z := e.symm ⟨b, ⟨0, hs b⟩⟩
            have hez : (e z).1 = b := by simp [z]
            have huz : G.adj u z = true := by
              simp only [G, blockBlowupDigraph, e, hez, hub_ne, ↓reduceDIte]; exact hub
            exact ⟨z, huz, ih z v (by omega) (hez.symm ▸ hbv)⟩
  have hentry : ∀ u v, omegaTwin G q u v = omegaTwin H q (e u).1 (e v).1 := fun u v => by
    by_cases hblk : (e u).1 = (e v).1
    · -- Intra-block: `δ⁺(H) ≥ 1` creates a common out-neighbor in another block!
      obtain ⟨k, hk⟩ := hminH (e u).1
      have huk : H.adj (e u).1 k = true := (Finset.mem_filter.mp hk).2
      have hne_uk : (e u).1 ≠ k := fun h => by rw [h, H.irrefl] at huk; cases huk
      let w := e.symm ⟨k, ⟨0, hs k⟩⟩
      have hew : (e w).1 = k := by simp [w]
      have huw : G.adj u w = true := by
        simp only [G, blockBlowupDigraph, e, hew, hne_uk, ↓reduceDIte]; exact huk
      have hvw : G.adj v w = true := by
        simp only [G, blockBlowupDigraph, e, hew, ← hblk, hne_uk, ↓reduceDIte]; exact huk
      have hL : omegaTwin G q u v = 1 := by
        dsimp only [omegaTwin, Matrix.of_apply]
        exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, huw, hvw⟩))))
      have hR : omegaTwin H q (e u).1 (e v).1 = 1 := by
        dsimp only [omegaTwin, Matrix.of_apply]
        exact ite_eq_left (Or.inl hblk)
      rw [hL, hR]
    · -- Inter-block: `(e u).1 ≠ (e v).1`!
      have hcb_fwd : ∀ r : ℕ, G.cumBall r u v = true ↔ H.cumBall r (e u).1 (e v).1 = true := fun r => by
        constructor
        · intro h; obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' h
          obtain ⟨t', ht'1, ht'2, hw'⟩ := hwalk_proj t u v hw hblk
          exact cumBall_mpr' ⟨t', ht'1, ht'2.trans ht2, hw'⟩
        · intro h; obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' h
          exact cumBall_mpr' ⟨t, ht1, ht2, hwalk_lift t u v ht1 hw⟩
      have hcb_bwd : ∀ r : ℕ, G.cumBall r v u = true ↔ H.cumBall r (e v).1 (e u).1 = true := fun r => by
        constructor
        · intro h; obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' h
          obtain ⟨t', ht'1, ht'2, hw'⟩ := hwalk_proj t v u hw (Ne.symm hblk)
          exact cumBall_mpr' ⟨t', ht'1, ht'2.trans ht2, hw'⟩
        · intro h; obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' h
          exact cumBall_mpr' ⟨t, ht1, ht2, hwalk_lift t v u ht1 hw⟩
      have hne_uv : u ≠ v := fun h => hblk (congrArg (fun x => (e x).1) h)
      have hiff : (u = v ∨ G.cumBall ((q + 1) / 2) u v = true ∨ G.cumBall (q / 2) v u = true ∨
            hasOutTwin G u v ∨ hasInTwin G u v) ↔
          ((e u).1 = (e v).1 ∨ H.cumBall ((q + 1) / 2) (e u).1 (e v).1 = true ∨
            H.cumBall (q / 2) (e v).1 (e u).1 = true ∨
            hasOutTwin H (e u).1 (e v).1 ∨ hasInTwin H (e u).1 (e v).1) := by
        constructor
        · rintro (h | h | h | ⟨w, huw, hvw⟩ | ⟨w, hwu, hwv⟩)
          · exact absurd h hne_uv
          · exact Or.inr (Or.inl ((hcb_fwd _).mp h))
          · exact Or.inr (Or.inr (Or.inl ((hcb_bwd _).mp h)))
          · by_cases hwi : (e u).1 = (e w).1
            · have hvw_ne : (e v).1 ≠ (e w).1 := fun h => hblk (hwi.trans h.symm)
              have hvu_H : H.adj (e v).1 (e u).1 = true := by
                simp only [G, blockBlowupDigraph, e, hvw_ne, ↓reduceDIte] at hvw; rwa [← hwi] at hvw
              exact Or.inr (Or.inr (Or.inl (cumBall_mpr' ⟨1, le_rfl, by omega, (e u).1, hvu_H, rfl⟩)))
            · by_cases hwj : (e v).1 = (e w).1
              · have huv_H : H.adj (e u).1 (e v).1 = true := by
                  simp only [G, blockBlowupDigraph, e, hwi, ↓reduceDIte] at huw; rwa [← hwj] at huw
                exact Or.inr (Or.inl (cumBall_mpr' ⟨1, le_rfl, by omega, (e v).1, huv_H, rfl⟩))
              · simp only [G, blockBlowupDigraph, e, hwi, hwj, ↓reduceDIte] at huw hvw
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(e w).1, huw, hvw⟩)))
          · by_cases hwi : (e w).1 = (e u).1
            · have hwv_ne : (e w).1 ≠ (e v).1 := fun h => hblk (hwi.symm.trans h)
              have huv_H : H.adj (e u).1 (e v).1 = true := by
                simp only [G, blockBlowupDigraph, e, hwv_ne, ↓reduceDIte] at hwv; rwa [hwi] at hwv
              exact Or.inr (Or.inl (cumBall_mpr' ⟨1, le_rfl, by omega, (e v).1, huv_H, rfl⟩))
            · by_cases hwj : (e w).1 = (e v).1
              · have hvu_H : H.adj (e v).1 (e u).1 = true := by
                  simp only [G, blockBlowupDigraph, e, hwi, ↓reduceDIte] at hwu; rwa [hwj] at hwu
                exact Or.inr (Or.inr (Or.inl (cumBall_mpr' ⟨1, le_rfl, by omega, (e u).1, hvu_H, rfl⟩)))
              · simp only [G, blockBlowupDigraph, e, hwi, hwj, ↓reduceDIte] at hwu hwv
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(e w).1, hwu, hwv⟩)))
        · rintro (h | h | h | ⟨k, hik, hjk⟩ | ⟨k, hki, hkj⟩)
          · exact absurd h hblk
          · exact Or.inr (Or.inl ((hcb_fwd _).mpr h))
          · exact Or.inr (Or.inr (Or.inl ((hcb_bwd _).mpr h)))
          · let w := e.symm ⟨k, ⟨0, hs k⟩⟩
            have hew : (e w).1 = k := by simp [w]
            have hne1 : (e u).1 ≠ k := fun h => by rw [h, H.irrefl] at hik; cases hik
            have hne2 : (e v).1 ≠ k := fun h => by rw [h, H.irrefl] at hjk; cases hjk
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w,
              by simp only [G, blockBlowupDigraph, e, hew, hne1, ↓reduceDIte]; exact hik,
              by simp only [G, blockBlowupDigraph, e, hew, hne2, ↓reduceDIte]; exact hjk⟩)))
          · let w := e.symm ⟨k, ⟨0, hs k⟩⟩
            have hew : (e w).1 = k := by simp [w]
            have hne1 : k ≠ (e u).1 := fun h => by rw [h, H.irrefl] at hki; cases hki
            have hne2 : k ≠ (e v).1 := fun h => by rw [h, H.irrefl] at hkj; cases hkj
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w,
              by simp only [G, blockBlowupDigraph, e, hew, hne1, ↓reduceDIte]; exact hki,
              by simp only [G, blockBlowupDigraph, e, hew, hne2, ↓reduceDIte]; exact hkj⟩)))
      dsimp only [omegaTwin, Matrix.of_apply]
      rw [if_congr hiff rfl rfl]
  refine ⟨hentry, ?_, ?_, ?_⟩
  · -- (2) Exact quadratic form collapse
    simp_rw [hentry]
    calc ∑ u, ∑ v, omegaTwin H q (e u).1 (e v).1
        = ∑ x : Σ i : Fin m, Fin (s i), ∑ y : Σ i : Fin m, Fin (s i), omegaTwin H q x.1 y.1 := by
            rw [Fintype.sum_equiv e _ (fun x => ∑ v, omegaTwin H q x.1 (e v).1) (fun _ => rfl)]
            exact Finset.sum_congr rfl fun x _ => Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ i : Fin m, ∑ _a : Fin (s i), ∑ j : Fin m, ∑ _b : Fin (s j), omegaTwin H q i j := by
            rw [Fintype.sum_sigma]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _
      _ = ∑ i : Fin m, ∑ j : Fin m, (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  · -- (3) Exact out-degree formula
    intro u
    let S1 : Finset (Fin (Fintype.card (Σ i : Fin m, Fin (s i)))) :=
      (G.outNbrs u).filter fun v => (e u).1 = (e v).1
    let S2 : Finset (Fin (Fintype.card (Σ i : Fin m, Fin (s i)))) :=
      (G.outNbrs u).filter fun v => (e u).1 ≠ (e v).1
    have hsplit : (G.outNbrs u).card = S1.card + S2.card := by
      have hun : S1 ∪ S2 = G.outNbrs u := by
        ext v; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        by_cases h : (e u).1 = (e v).1 <;> simp [h]
      have hdj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← hun, Finset.card_union_of_disjoint hdj]
    have hS1 : S1.card = ((F (e u).1).outNbrs (e u).2).card :=
      Finset.card_bij (fun v hv => ((Finset.mem_filter.mp hv).2 ▸ (e v).2 : Fin (s (e u).1)))
        (fun v hv => by
          obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hv
          have hadj := (Finset.mem_filter.mp hmem).2
          simp only [G, blockBlowupDigraph, e, heq, ↓reduceDIte] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        (fun v1 hv1 v2 hv2 h => by
          have heq1 := (Finset.mem_filter.mp hv1).2
          have heq2 := (Finset.mem_filter.mp hv2).2
          exact e.injective (sigma_cast_eq heq1 heq2 h))
        (fun a ha => by
          let v := e.symm ⟨(e u).1, a⟩
          have hev : e v = ⟨(e u).1, a⟩ := by simp [v]
          have heq : (e u).1 = (e v).1 := by rw [hev]
          have hval : heq ▸ (e v).2 = a := sigma_cast_val hev heq
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩, hval⟩
          simp only [G, blockBlowupDigraph, e, heq, ↓reduceDIte]
          rw [hval]; exact (Finset.mem_filter.mp ha).2)
    have hS2 : S2.card = ∑ j ∈ H.outNbrs (e u).1, s j := by
      have hcard_sig : ((H.outNbrs (e u).1).sigma fun j => (Finset.univ : Finset (Fin (s j)))).card =
          ∑ j ∈ H.outNbrs (e u).1, s j := by
        rw [Finset.card_sigma]; simp
      rw [← hcard_sig]
      exact Finset.card_bij (fun v _ => e v)
        (fun v hv => by
          obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hv
          have hadj := (Finset.mem_filter.mp hmem).2
          simp only [G, blockBlowupDigraph, e, hne, ↓reduceDIte] at hadj
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Finset.mem_univ _⟩)
        (fun v1 _ v2 _ h => e.injective h)
        (fun ⟨j, a⟩ hja => by
          have hj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hja).1).2
          have hne : (e u).1 ≠ j := fun h => by rw [h, H.irrefl] at hj; cases hj
          let v := e.symm ⟨j, a⟩
          have hev : e v = ⟨j, a⟩ := by simp [v]
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hev]; exact hne⟩, hev⟩
          simp only [G, blockBlowupDigraph, e, hev, hne, ↓reduceDIte]; exact hj)
    rw [hsplit, hS1, hS2]
  · -- (4) `QFree(q)` preservation
    intro hHfree hFfree ⟨t, ht1, ht2, u, hw⟩
    -- Either the walk stays inside block `(e u).1` (giving a cycle in `F (e u).1`), or leaves it (giving a cycle in `H`)!
    have hcase : (∀ k ≤ t, ∀ v, G.hasWalk k u v → G.hasWalk (t - k) v u → (e v).1 = (e u).1) ∨
        (∃ k ≤ t, ∃ v, G.hasWalk k u v ∧ G.hasWalk (t - k) v u ∧ (e v).1 ≠ (e u).1) := by
      by_cases h : ∃ k ≤ t, ∃ v, G.hasWalk k u v ∧ G.hasWalk (t - k) v u ∧ (e v).1 ≠ (e u).1
      · exact Or.inr h
      · push Not at h; exact Or.inl h
    rcases hcase with hall | ⟨k, hkt, v, hw1, hw2, hne⟩
    · -- Purely intra-block cycle in `F (e u).1`!
      have hliftF' : ∀ (r : ℕ) (x y : Fin (Fintype.card (Σ i : Fin m, Fin (s i)))),
          (hx : (e x).1 = (e u).1) → (hy : (e y).1 = (e u).1) →
          (∀ j ≤ r, ∀ z, G.hasWalk j x z → G.hasWalk (r - j) z y → (e z).1 = (e u).1) →
          G.hasWalk r x y → (F (e u).1).hasWalk r (hx ▸ (e x).2) (hy ▸ (e y).2) := fun r => by
        induction r with
        | zero => intro x y hx hy _ hxy; change x = y at hxy; subst hxy; rfl
        | succ r ih =>
            intro x y hx hy hall' ⟨z, hxz_orig, hzy⟩
            have hz : (e z).1 = (e u).1 := hall' 1 (by omega) z ⟨z, hxz_orig, rfl⟩ (by simpa using hzy)
            have hxz_blk : (e x).1 = (e z).1 := hx.trans hz.symm
            have hxz := hxz_orig
            simp only [G, blockBlowupDigraph, e, hxz_blk, ↓reduceDIte] at hxz
            have hadjF : (F (e u).1).adj (hx ▸ (e x).2) (hz ▸ (e z).2) = true := by
              rw [← blowup_adj_same hx hz]; exact hxz
            exact ⟨hz ▸ (e z).2, hadjF, ih z y hz hy (fun j hj w hzw hwy =>
              hall' (j + 1) (by omega) w ⟨z, hxz_orig, hzw⟩ (by simpa [show r + 1 - (j + 1) = r - j by omega] using hwy)) hzy⟩
      exact hFfree (e u).1 ⟨t, ht1, ht2, (e u).2, hliftF' t u u rfl rfl hall hw⟩
    · -- Escapes block `(e u).1` to `(e v).1 ≠ (e u).1`: compose projected walks in `H`!
      obtain ⟨t1, ht1a, ht1b, hw1'⟩ := hwalk_proj k u v hw1 (Ne.symm hne)
      obtain ⟨t2, ht2a, ht2b, hw2'⟩ := hwalk_proj (t - k) v u hw2 hne
      exact hHfree ⟨t1 + t2, by omega, by omega, (e u).1, H.hasWalk_trans hw1' hw2'⟩

/-- Oriented circulant digraph `C_s^{1..a}` on `Fin s` (`2 * a < s`). -/
noncomputable def circulantDigraph (s a : ℕ) (hsa : 2 * a < s) : OrientedDigraph s where
  adj := fun i j => decide (∃ t : ℕ, 1 ≤ t ∧ t ≤ a ∧ (i.val + t) % s = j.val)
  irrefl := fun i => by
    simp only [decide_eq_false_iff_not]; rintro ⟨t, ht1, ht2, hm⟩
    have hi := i.isLt
    have hlt : i.val + t < s + i.val := by omega
    by_cases h : i.val + t < s
    · rw [Nat.mod_eq_of_lt h] at hm; omega
    · have hsub : (i.val + t) % s = i.val + t - s := by
        have h1 : i.val + t = (i.val + t - s) + s := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]
    rintro ⟨t2, ht2a, ht2b, hm2⟩
    obtain ⟨t1, ht1a, ht1b, hm1⟩ := hij
    have hi := i.isLt; have hj := j.isLt
    have htot : (i.val + (t1 + t2)) % s = i.val := by
      rw [← add_assoc, ← Nat.mod_add_mod, hm1]; exact hm2
    have hsum : (t1 + t2) % s = 0 := by
      have h1 : (i.val + (t1 + t2)) % s = (i.val + 0) % s := by rw [htot, add_zero, Nat.mod_eq_of_lt hi]
      have hlt : t1 + t2 < s := by omega
      by_cases h : i.val + (t1 + t2) < s
      · rw [Nat.mod_eq_of_lt h] at htot; omega
      · have hsub : (i.val + (t1 + t2)) % s = i.val + (t1 + t2) - s := by
          have hq : i.val + (t1 + t2) = (i.val + (t1 + t2) - s) + s := by omega
          conv_lhs => rw [hq, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    rw [Nat.mod_eq_of_lt (by omega)] at hsum; omega

private lemma circulantDigraph_props {s a q : ℕ} (hq : 2 ≤ q) (hqa : q * a < s) :
    ¬(circulantDigraph s a (by nlinarith)).hasDirectedCycleLe q ∧
    ∀ v : Fin s, ((circulantDigraph s a (by nlinarith)).outNbrs v).card = a := by
  have hsa : 2 * a < s := by nlinarith
  set C := circulantDigraph s a hsa
  constructor
  · rintro ⟨t, ht1, ht2, v, hw⟩
    have hwalk_shift : ∀ (r : ℕ) (x y : Fin s), C.hasWalk r x y →
        ∃ d : ℕ, r ≤ d ∧ d ≤ r * a ∧ (x.val + d) % s = y.val := fun r => by
      induction r with
      | zero => intro x y h; change x = y at h; subst h; exact ⟨0, le_rfl, by simp, by simp [Nat.mod_eq_of_lt x.isLt]⟩
      | succ r ih =>
          intro x y ⟨z, hxz, hzy⟩
          obtain ⟨d1, hd1a, hd1b, hm1⟩ := decide_eq_true_eq.mp hxz
          obtain ⟨d2, hd2a, hd2b, hm2⟩ := ih z y hzy
          refine ⟨d1 + d2, by omega, by nlinarith, ?_⟩
          rw [← add_assoc, ← Nat.mod_add_mod, hm1]; exact hm2
    obtain ⟨d, hd1, hd2, hmod⟩ := hwalk_shift t v v hw
    have hv := v.isLt
    have hd_lt : d < s := by nlinarith
    by_cases h : v.val + d < s
    · rw [Nat.mod_eq_of_lt h] at hmod; omega
    · have hsub : (v.val + d) % s = v.val + d - s := by
        have h1 : v.val + d = (v.val + d - s) + s := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  · intro v
    have hs_pos : 0 < s := by omega
    have hcard : (Finset.Icc 1 a).card = a := by simp
    rw [← hcard]
    refine Finset.card_bij (fun u _ => (u.val + s - v.val) % s) ?_ ?_ ?_
    · intro u hu
      obtain ⟨t, ht1, ht2, hm⟩ := decide_eq_true_eq.mp (Finset.mem_filter.mp hu).2
      have hval : (u.val + s - v.val) % s = t := by
        have hv := v.isLt; have hu' := u.isLt
        by_cases h : v.val + t < s
        · rw [Nat.mod_eq_of_lt h] at hm; rw [← hm, show v.val + t + s - v.val = t + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (v.val + t) % s = v.val + t - s := by
            have h1 : v.val + t = (v.val + t - s) + s := by omega
            conv_lhs => rw [h1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at hm; rw [← hm, show v.val + t - s + s - v.val = t by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hval]; exact Finset.mem_Icc.mpr ⟨ht1, ht2⟩
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨t1, ht1a, ht1b, hm1⟩ := decide_eq_true_eq.mp (Finset.mem_filter.mp hu1).2
      obtain ⟨t2, ht2a, ht2b, hm2⟩ := decide_eq_true_eq.mp (Finset.mem_filter.mp hu2).2
      have hv := v.isLt
      have hv1 : (u1.val + s - v.val) % s = t1 := by
        by_cases h : v.val + t1 < s
        · rw [Nat.mod_eq_of_lt h] at hm1; rw [← hm1, show v.val + t1 + s - v.val = t1 + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (v.val + t1) % s = v.val + t1 - s := by
            have h1 : v.val + t1 = (v.val + t1 - s) + s := by omega
            conv_lhs => rw [h1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at hm1; rw [← hm1, show v.val + t1 - s + s - v.val = t1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hv2 : (u2.val + s - v.val) % s = t2 := by
        by_cases h : v.val + t2 < s
        · rw [Nat.mod_eq_of_lt h] at hm2; rw [← hm2, show v.val + t2 + s - v.val = t2 + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (v.val + t2) % s = v.val + t2 - s := by
            have h1 : v.val + t2 = (v.val + t2 - s) + s := by omega
            conv_lhs => rw [h1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at hm2; rw [← hm2, show v.val + t2 - s + s - v.val = t2 by omega, Nat.mod_eq_of_lt (by omega)]
      have ht : t1 = t2 := by omega
      exact Fin.ext (hm1.symm.trans (ht ▸ hm2))
    · intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      let u : Fin s := ⟨(v.val + t) % s, Nat.mod_lt _ hs_pos⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true_eq.mpr ⟨t, ht1, ht2, rfl⟩⟩, ?_⟩
      have hv := v.isLt
      by_cases h : v.val + t < s
      · dsimp only [u]; rw [Nat.mod_eq_of_lt h, show v.val + t + s - v.val = t + s by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hsub : (v.val + t) % s = v.val + t - s := by
          have h1 : v.val + t = (v.val + t - s) + s := by omega
          conv_lhs => rw [h1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        dsimp only [u]; rw [hsub, show v.val + t - s + s - v.val = t by omega, Nat.mod_eq_of_lt (by omega)]

/-- **Exact Discrete-to-Continuous Circulant-Blowup Equivalence (`CIRC-UNIF-q ↔ UNIF-TWIN-q`, `V75` Thm 1(e)):**
    For EVERY `q ≥ 2`, discrete `UnifTwinQHolds q` across all finite `QFree(q)` digraphs is
    STRICTLY EQUIVALENT (`↔`) to the continuous quadratic inequality on all `δ⁺ ≥ 1` base digraphs:
    `∀ H ∈ QFree(q) (δ⁺(H) ≥ 1), ∀ w ∈ Δ_m, min_i (w_i + q (A(H) w)_i) ≤ wᵀ Ω_q^{twin}(H) w`! -/
theorem unifTwinQ_iff_circUnifQ {q : ℕ} (hq : 2 ≤ q) :
    UnifTwinQHolds q ↔
      ∀ (m : ℕ) (H : OrientedDigraph m), ¬H.hasDirectedCycleLe q →
        (∀ i : Fin m, (H.outNbrs i).Nonempty) →
        ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → (∑ i : Fin m, w i = 1) →
        ∀ c : ℝ, (∀ i : Fin m, c ≤ w i + (q : ℝ) * ∑ j ∈ H.outNbrs i, w j) →
        c ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
  constructor
  · intro hunif m H hHfree hHmin w hw_nn hw_sum c hc
    by_cases hm0 : m = 0
    · subst hm0; simp at hw_sum
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    by_contra hlt; push Not at hlt
    set Qw := ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j
    set ε := c - Qw
    have hε : 0 < ε := by dsimp [ε]; linarith
    -- For large integer `M`, set `s i := Nat.floor (M * w i) + 1 ≥ 1`, `a i := (s i - 1) / q`,
    -- `F i := circulantDigraph (s i) (a i)`, and apply `hunif` to `G = H[F]`!
    have hM_bound : ∀ M : ℕ, 1 ≤ M →
        (M : ℝ) ^ 2 * c - (M : ℝ) * (2 * (q : ℝ) + (m : ℝ) * (q : ℝ) + 1) ≤
          (M : ℝ) ^ 2 * Qw + 2 * (M : ℝ) * (m : ℝ) + (m : ℝ) ^ 2 := fun M hM1 => by
      let s : Fin m → ℕ := fun i => Nat.floor ((M : ℝ) * w i) + 1
      have hs1 : ∀ i, 1 ≤ s i := fun i => by dsimp [s]; omega
      let a : Fin m → ℕ := fun i => (s i - 1) / q
      have hqa : ∀ i, q * a i < s i := fun i => by
        dsimp only [a]; have hle := Nat.mul_div_le (s i - 1) q; have := hs1 i; omega
      let F : ∀ i : Fin m, OrientedDigraph (s i) := fun i => circulantDigraph (s i) (a i) (by have := hqa i; nlinarith)
      let G := blockBlowupDigraph H s F
      let N := Fintype.card (Σ i : Fin m, Fin (s i))
      have hN_eq : N = ∑ i : Fin m, s i := by simp [N, Fintype.card_sigma]
      have hN_pos : 0 < N := by
        rw [hN_eq]; exact Finset.sum_pos (fun i _ => hs1 i) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      have hB := omegaTwin_blockBlowup_exact hq H hHmin s hs1 F
      have hGfree : ¬G.hasDirectedCycleLe q :=
        hB.2.2.2 hHfree (fun i => (circulantDigraph_props hq (hqa i)).1)
      have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      obtain ⟨u0, _, hu0_min⟩ := Finset.exists_min_image Finset.univ (fun u : Fin N => (G.outNbrs u).card) hneN
      set d := (G.outNbrs u0).card
      have hlb := hunif N d hN_pos G hGfree (fun u => hu0_min u (Finset.mem_univ u))
      rw [hB.2.1] at hlb
      -- Bound `s i`: `M * w i ≤ s i ≤ M * w i + 1`!
      have hs_lo : ∀ i : Fin m, (M : ℝ) * w i ≤ (s i : ℝ) := fun i => by
        dsimp only [s]; push_cast; linarith [Nat.lt_floor_add_one ((M : ℝ) * w i)]
      have hs_hi : ∀ i : Fin m, (s i : ℝ) ≤ (M : ℝ) * w i + 1 := fun i => by
        dsimp only [s]; push_cast
        linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hw_nn i))]
      -- Lower bound `N ≥ M`!
      have hN_lo : (M : ℝ) ≤ (N : ℝ) := by
        rw [hN_eq, Nat.cast_sum]
        calc (M : ℝ) = ∑ i : Fin m, (M : ℝ) * w i := by rw [← Finset.mul_sum, hw_sum, mul_one]
          _ ≤ ∑ i : Fin m, (s i : ℝ) := Finset.sum_le_sum fun i _ => hs_lo i
      -- Lower bound `q * d + 1 ≥ M * c - 2 * q`!
      have hqd_lo : (M : ℝ) * c - 2 * (q : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) := by
        set i0 := ((Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm u0).1
        have hd_eq : d = a i0 + ∑ j ∈ H.outNbrs i0, s j := by
          dsimp only [d]; rw [hB.2.2.1 u0]; congr 1
          exact (circulantDigraph_props hq (hqa i0)).2 _
        have ha_lo : (s i0 : ℝ) - (q : ℝ) ≤ (q : ℝ) * (a i0 : ℝ) := by
          have h1 : s i0 - 1 < q * a i0 + q := by
            dsimp only [a]
            have hdm := Nat.div_add_mod (s i0 - 1) q
            have hmod := Nat.mod_lt (s i0 - 1) (by omega : 0 < q)
            omega
          have h2 : s i0 ≤ q * a i0 + q := by omega
          have h3 : (s i0 : ℝ) ≤ ((q * a i0 + q : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at h3; linarith
        have hsum_lo : ∑ j ∈ H.outNbrs i0, (M : ℝ) * w j ≤ ∑ j ∈ H.outNbrs i0, (s j : ℝ) :=
          Finset.sum_le_sum fun j _ => hs_lo j
        have hci0 := hc i0
        have hcast : ((q * d + 1 : ℕ) : ℝ) = (q : ℝ) * (a i0 : ℝ) + (q : ℝ) * ∑ j ∈ H.outNbrs i0, (s j : ℝ) + 1 := by
          rw [hd_eq]; push_cast; ring
        rw [hcast]
        have hMw : (M : ℝ) * w i0 + (q : ℝ) * ∑ j ∈ H.outNbrs i0, (M : ℝ) * w j =
            (M : ℝ) * (w i0 + (q : ℝ) * ∑ j ∈ H.outNbrs i0, w j) := by
          rw [← Finset.mul_sum]; ring
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith [hs_lo i0]
      -- Upper bound `∑ i, ∑ j, s_i * s_j * omegaTwin H q i j ≤ M^2 * Qw + 2 * M * m + m^2`!
      have hquad_hi : ∑ i : Fin m, ∑ j : Fin m, (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j ≤
          (M : ℝ) ^ 2 * Qw + 2 * (M : ℝ) * (m : ℝ) + (m : ℝ) ^ 2 := by
        have hpt : ∀ i j : Fin m, (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j ≤
            (M : ℝ) ^ 2 * (w i * omegaTwin H q i j * w j) +
            (M : ℝ) * w i + (M : ℝ) * w j + 1 := fun i j => by
          have h01 := (omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 i j
          have h1 : (s i : ℝ) * (s j : ℝ) ≤ ((M : ℝ) * w i + 1) * ((M : ℝ) * w j + 1) :=
            mul_le_mul (hs_hi i) (hs_hi j) (Nat.cast_nonneg _) (by have := hw_nn i; positivity)
          have h2 : ((M : ℝ) * w i + 1) * ((M : ℝ) * w j + 1) =
              (M : ℝ) ^ 2 * (w i * w j) + ((M : ℝ) * w i + (M : ℝ) * w j + 1) := by ring
          have h3 : 0 ≤ (M : ℝ) * w i + (M : ℝ) * w j + 1 := by
            have := hw_nn i; have := hw_nn j; positivity
          have h4 : (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j ≤
              ((M : ℝ) ^ 2 * (w i * w j) + ((M : ℝ) * w i + (M : ℝ) * w j + 1)) * omegaTwin H q i j :=
            mul_le_mul_of_nonneg_right (by linarith) h01.2.1
          have h5 : ((M : ℝ) ^ 2 * (w i * w j) + ((M : ℝ) * w i + (M : ℝ) * w j + 1)) * omegaTwin H q i j ≤
              (M : ℝ) ^ 2 * (w i * omegaTwin H q i j * w j) + ((M : ℝ) * w i + (M : ℝ) * w j + 1) := by
            nlinarith [h01.2.2, h3]
          linarith
        calc ∑ i : Fin m, ∑ j : Fin m, (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j
            ≤ ∑ i : Fin m, ∑ j : Fin m, ((M : ℝ) ^ 2 * (w i * omegaTwin H q i j * w j) +
                (M : ℝ) * w i + (M : ℝ) * w j + 1) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
          _ = (M : ℝ) ^ 2 * Qw + 2 * (M : ℝ) * (m : ℝ) + (m : ℝ) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
              rw [show ∑ i : Fin m, ∑ j : Fin m, (M : ℝ) ^ 2 * (w i * omegaTwin H q i j * w j) =
                (M : ℝ) ^ 2 * Qw by
                dsimp only [Qw]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm]
              have hA : ∑ i : Fin m, (m : ℝ) * ((M : ℝ) * w i) = (M : ℝ) * (m : ℝ) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, hw_sum]; ring
              rw [hA, ← Finset.mul_sum, hw_sum]; ring
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hprod_lo : (M : ℝ) * ((M : ℝ) * c - 2 * (q : ℝ)) ≤ (((q * d + 1) * N : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have hqd_nn : (0 : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        by_cases hneg : (M : ℝ) * c - 2 * (q : ℝ) ≤ 0
        · have : (M : ℝ) * ((M : ℝ) * c - 2 * (q : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMnn hneg
          have hnn : (0 : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) * (N : ℝ) := mul_nonneg hqd_nn (Nat.cast_nonneg _)
          linarith
        · push Not at hneg
          calc (M : ℝ) * ((M : ℝ) * c - 2 * (q : ℝ))
              = ((M : ℝ) * c - 2 * (q : ℝ)) * (M : ℝ) := by ring
            _ ≤ ((q * d + 1 : ℕ) : ℝ) * (N : ℝ) := mul_le_mul hqd_lo hN_lo hMnn hqd_nn
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hMq : 0 ≤ (M : ℝ) * ((m : ℝ) * (q : ℝ) + 1) := by positivity
      linarith
    -- Pick `M` large enough that `M^2 * ε > M * (2q + mq + 1 + 2m) + m^2`!
    obtain ⟨M0, hM0⟩ := exists_nat_gt ((2 * (q : ℝ) + (m : ℝ) * (q : ℝ) + 1 + 2 * (m : ℝ) + (m : ℝ) ^ 2) / ε)
    set M := M0 + 1
    have hM1 : 1 ≤ M := by omega
    have hbd := hM_bound M hM1
    have hM_gt : (2 * (q : ℝ) + (m : ℝ) * (q : ℝ) + 1 + 2 * (m : ℝ) + (m : ℝ) ^ 2) / ε < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    rw [div_lt_iff₀ hε] at hM_gt
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    nlinarith
  · -- (`⇐`) Specialize `w := fun _ => 1 / n` on `H = D`!
    intro hcirc n d hn D hfree hdeg
    by_cases hd0 : d = 0
    · subst hd0; simp only [mul_zero, zero_add, one_mul]
      have hdiag : (n : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j := by
        have hrow : ∀ i : Fin n, (1 : ℝ) ≤ ∑ j : Fin n, omegaTwin D q i j := fun i => by
          have hii : omegaTwin D q i i = 1 := by dsimp [omegaTwin, Matrix.of_apply]; simp
          calc (1 : ℝ) = omegaTwin D q i i := hii.symm
            _ ≤ ∑ j : Fin n, omegaTwin D q i j :=
              Finset.single_le_sum (fun j _ => ((omegaTwin_bounds_rev_and_bhg_dom D).1 i j).2.1) (Finset.mem_univ i)
        calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j := Finset.sum_le_sum fun i _ => hrow i
      exact hdiag
    have hHmin : ∀ i : Fin n, (D.outNbrs i).Nonempty := fun i => Finset.card_pos.mp (by have := hdeg i; omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hres := hcirc n D hfree hHmin (fun _ => 1 / (n : ℝ)) (fun _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hn_pos])
      (((q * d + 1 : ℕ) : ℝ) / (n : ℝ))
      (fun i => by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hdi : (d : ℝ) ≤ ((D.outNbrs i).card : ℝ) := by exact_mod_cast hdeg i
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        rw [div_le_iff₀ hn_pos]; push_cast
        have h1 : (1 / (n : ℝ) + (q : ℝ) * (((D.outNbrs i).card : ℝ) * (1 / (n : ℝ)))) * (n : ℝ) =
            1 + (q : ℝ) * ((D.outNbrs i).card : ℝ) := by field_simp [ne_of_gt hn_pos]
        rw [h1]; nlinarith)
    have hfactor : ∑ i : Fin n, ∑ j : Fin n, (1 / (n : ℝ)) * omegaTwin D q i j * (1 / (n : ℝ)) =
        (∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j) / ((n : ℝ) ^ 2) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor] at hres
    have hmul := mul_le_mul_of_nonneg_right hres (sq_nonneg (n : ℝ))
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hL : (((q * d + 1 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 = (((q * d + 1) * n : ℕ) : ℝ) := by
      push_cast; field_simp [hn_ne]
    have hR : ((∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, omegaTwin D q i j := by field_simp [hn_ne]
    linarith

/-! ==========================================================================
    Part 2 — Row-Stochastic `MASTER-Q` Domination & Unified All-`q` All-`k`
             All-`L ≥ kq + 1` Linear-Ramp Closure (`V75` Thm 2)
    ========================================================================== -/

/-- **2-Line Row-Stochastic `MASTER-Q` Domination Criterion (`V75` Thm 2(b)):**
    If `Q : Matrix (Fin m) (Fin m) ℝ` is row-stochastic (`Q ≥ 0`, `Q 1 = 1`) and satisfies
    `Sym(Q (I + q A(H))) ≤ Sym(Ω_q^{twin}(H))` entrywise, then:
    1. For EVERY `w ≥ 0` and EVERY `c` with `∀ i, c ≤ w i + q * ∑_{j ∈ O_H(i)} w j`:
       `(∑ i, w i) * c ≤ ∑ i, ∑ j, w i * omegaTwin H q i j * w j`!
    2. For EVERY unequal block blowup `G = H[F_0, ..., F_{m-1}]` (`δ⁺(H) ≥ 1`, `q ≥ 2`, `s_i ≥ 1`)
       whose fiber blocks satisfy `q * δ⁺(F_i) + 1 ≤ s_i`:
       `UNIF-TWIN-q` holds on `G` (`((q * δ⁺(G) + 1) * N : ℝ) ≤ ∑ u, ∑ v, omegaTwin G q u v`)
       AND `q * δ⁺(G) + 1 ≤ N`! -/
theorem masterQ_domination_implies_circUnif_and_blowup {m q : ℕ} (hq : 2 ≤ q)
    (H : OrientedDigraph m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQnn : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j : Fin m, Q i j = 1)
    (hdom : ∀ i j : Fin m,
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i ≤
      omegaTwin H q i j + omegaTwin H q j i) :
    (∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∀ c : ℝ,
      (∀ i : Fin m, c ≤ w i + (q : ℝ) * ∑ j ∈ H.outNbrs i, w j) →
      (∑ i : Fin m, w i) * c ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j) ∧
    (0 < m → (∀ i : Fin m, (H.outNbrs i).Nonempty) →
      ∀ (s : Fin m → ℕ), (∀ i, 1 ≤ s i) →
      ∀ (F : ∀ i : Fin m, OrientedDigraph (s i)),
      (∀ i : Fin m, ∃ a : Fin (s i), q * ((F i).outNbrs a).card + 1 ≤ s i) →
      let G := blockBlowupDigraph H s F
      let N := Fintype.card (Σ i : Fin m, Fin (s i))
      ∀ d : ℕ, (∀ u : Fin N, d ≤ (G.outNbrs u).card) →
        (((q * d + 1) * N : ℕ) : ℝ) ≤ ∑ u : Fin N, ∑ v : Fin N, omegaTwin G q u v ∧
        q * d + 1 ≤ N) := by
  have hcirc : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∀ c : ℝ,
      (∀ i : Fin m, c ≤ w i + (q : ℝ) * ∑ j ∈ H.outNbrs i, w j) →
      (∑ i : Fin m, w i) * c ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
    intro w hw c hc
    let M := Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)
    have hsym_le : ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j ≤
        ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
      have hswapM : ∑ i : Fin m, ∑ j : Fin m, w i * M j i * w j =
          ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hswapO : ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q j i * w j =
          ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i : Fin m, ∑ j : Fin m, w i * (M i j + M j i) * w j ≤
          ∑ i : Fin m, ∑ j : Fin m, w i * (omegaTwin H q i j + omegaTwin H q j i) * w j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have hnn : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
          nlinarith [hdom i j]
      have hL : ∑ i : Fin m, ∑ j : Fin m, w i * (M i j + M j i) * w j =
          2 * ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
        have h1 : ∀ i j, w i * (M i j + M j i) * w j = w i * M i j * w j + w i * M j i * w j := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, hswapM]; ring
      have hR : ∑ i : Fin m, ∑ j : Fin m, w i * (omegaTwin H q i j + omegaTwin H q j i) * w j =
          2 * ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
        have h1 : ∀ i j, w i * (omegaTwin H q i j + omegaTwin H q j i) * w j =
            w i * omegaTwin H q i j * w j + w i * omegaTwin H q j i * w j := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, hswapO]; ring
      linarith
    have hM_eval : ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j =
        ∑ k : Fin m, (∑ i : Fin m, w i * Q i k) * (w k + (q : ℝ) * ∑ j ∈ H.outNbrs k, w j) := by
      have h1 : ∀ i j : Fin m, M i j = ∑ k : Fin m, Q i k * ((if k = j then (1 : ℝ) else 0) + (q : ℝ) * H.adjMat k j) := fun i j => by
        dsimp only [M]; rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
        simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [h1]
      calc ∑ i : Fin m, ∑ j : Fin m, w i * (∑ k : Fin m, Q i k * ((if k = j then (1 : ℝ) else 0) + (q : ℝ) * H.adjMat k j)) * w j
          = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (w i * Q i k) * (((if k = j then (1 : ℝ) else 0) + (q : ℝ) * H.adjMat k j) * w j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, (w i * Q i k) * (((if k = j then (1 : ℝ) else 0) + (q : ℝ) * H.adjMat k j) * w j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, (w i * Q i k) * (((if k = j then (1 : ℝ) else 0) + (q : ℝ) * H.adjMat k j) * w j) :=
              Finset.sum_comm
        _ = ∑ k : Fin m, (∑ i : Fin m, w i * Q i k) *
              (∑ j : Fin m, ((if k = j then (1 : ℝ) else 0) + (q : ℝ) * H.adjMat k j) * w j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ k : Fin m, (∑ i : Fin m, w i * Q i k) * (w k + (q : ℝ) * ∑ j ∈ H.outNbrs k, w j) := by
              refine Finset.sum_congr rfl fun k _ => ?_; congr 1
              simp_rw [add_mul, Finset.sum_add_distrib]
              have hI : ∑ j : Fin m, (if k = j then (1 : ℝ) else 0) * w j = w k := by
                rw [Finset.sum_eq_single k]
                · simp
                · intro j _ hjk; simp [Ne.symm hjk]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              have hA : ∑ j : Fin m, (q : ℝ) * H.adjMat k j * w j = (q : ℝ) * ∑ j ∈ H.outNbrs k, w j := by
                unfold OrientedDigraph.outNbrs
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
              rw [hI, hA]
    have hQt_sum : ∑ k : Fin m, ∑ i : Fin m, w i * Q i k = ∑ i : Fin m, w i := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hQrow i, mul_one]
    calc (∑ i : Fin m, w i) * c
        = (∑ k : Fin m, ∑ i : Fin m, w i * Q i k) * c := by rw [hQt_sum]
      _ = ∑ k : Fin m, (∑ i : Fin m, w i * Q i k) * c := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin m, (∑ i : Fin m, w i * Q i k) * (w k + (q : ℝ) * ∑ j ∈ H.outNbrs k, w j) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k)
              (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hQnn i k))
      _ = ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := hM_eval.symm
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := hsym_le
  refine ⟨hcirc, ?_⟩
  intro hm hHmin s hs F hFvalid G N d hdeg
  have hB := omegaTwin_blockBlowup_exact hq H hHmin s hs F
  have hN_eq : (N : ℝ) = ∑ i : Fin m, (s i : ℝ) := by
    dsimp only [N]; simp [Fintype.card_sigma]
  have hc_le : ∀ i : Fin m, ((q * d + 1 : ℕ) : ℝ) ≤ (s i : ℝ) + (q : ℝ) * ∑ j ∈ H.outNbrs i, (s j : ℝ) := fun i => by
    obtain ⟨a, ha⟩ := hFvalid i
    let u := (Fintype.equivFin (Σ i : Fin m, Fin (s i))) ⟨i, a⟩
    have heu : (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm u = ⟨i, a⟩ := by simp [u]
    have hdu := hdeg u
    have hdu_eq := hB.2.2.1 u
    have hcard_a : ((F i).outNbrs a).card + ∑ j ∈ H.outNbrs i, s j = (G.outNbrs u).card := by
      change (G.outNbrs u).card = _ at hdu_eq
      generalize hp : (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm u = p at heu hdu_eq
      subst heu; exact hdu_eq.symm
    have hnat : q * d + 1 ≤ s i + q * ∑ j ∈ H.outNbrs i, s j := by
      have h1 : q * d ≤ q * ((F i).outNbrs a).card + q * ∑ j ∈ H.outNbrs i, s j := by
        have := Nat.mul_le_mul_left q (by omega : d ≤ ((F i).outNbrs a).card + ∑ j ∈ H.outNbrs i, s j)
        linarith
      omega
    have hcast : ((q * d + 1 : ℕ) : ℝ) ≤ ((s i + q * ∑ j ∈ H.outNbrs i, s j : ℕ) : ℝ) := by exact_mod_cast hnat
    conv_rhs at hcast => rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    exact hcast
  have hres := hcirc (fun i => (s i : ℝ)) (fun i => Nat.cast_nonneg _) ((q * d + 1 : ℕ) : ℝ) hc_le
  have hunif_G : (((q * d + 1) * N : ℕ) : ℝ) ≤ ∑ u : Fin N, ∑ v : Fin N, omegaTwin G q u v := by
    rw [hB.2.1]
    have h1 : (((q * d + 1) * N : ℕ) : ℝ) = (∑ i : Fin m, (s i : ℝ)) * ((q * d + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hN_eq, mul_comm]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, (s i : ℝ) * omegaTwin H q i j * (s j : ℝ) =
        ∑ i : Fin m, ∑ j : Fin m, (s i : ℝ) * (s j : ℝ) * omegaTwin H q i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  refine ⟨hunif_G, ?_⟩
  have hN_pos : 0 < N := by
    have : N = ∑ i : Fin m, s i := by simp [N, Fintype.card_sigma]
    rw [this]; exact Finset.sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hub : ∑ u : Fin N, ∑ v : Fin N, omegaTwin G q u v ≤ ((N * N : ℕ) : ℝ) := by
    calc ∑ u : Fin N, ∑ v : Fin N, omegaTwin G q u v
        ≤ ∑ _u : Fin N, ∑ _v : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ((omegaTwin_bounds_rev_and_bhg_dom G).1 u v).2.2
      _ = ((N * N : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have hnat : (q * d + 1) * N ≤ N * N := by exact_mod_cast hunif_G.trans hub
  exact Nat.le_of_mul_le_mul_right hnat hN_pos

private def circDelta {L : ℕ} (i j : Fin L) : ℕ := (j.val + L - i.val) % L

private lemma circDelta_props {L : ℕ} (hL_pos : 0 < L) :
    (∀ i j : Fin L, circDelta i j < L) ∧
    (∀ i j : Fin L, (i.val + circDelta i j) % L = j.val) ∧
    (∀ (i j : Fin L) (t : ℕ), t < L → (i.val + t) % L = j.val → circDelta i j = t) ∧
    (∀ i j : Fin L, circDelta i j = 0 ↔ i = j) ∧
    (∀ i j : Fin L, i ≠ j → circDelta i j + circDelta j i = L) := by
  let δ := @circDelta L
  have hδ_lt : ∀ i j : Fin L, δ i j < L := fun i j => Nat.mod_lt _ hL_pos
  have hδ_eq : ∀ i j : Fin L, (i.val + δ i j) % L = j.val := fun i j => by
    dsimp only [δ, circDelta]; have hi := i.isLt; have hj := j.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + (j.val + L - i.val) = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hδ_unique : ∀ (i j : Fin L) (t : ℕ), t < L → (i.val + t) % L = j.val → δ i j = t := fun i j t ht hm => by
    dsimp only [δ, circDelta]; have hi := i.isLt
    by_cases h : i.val + t < L
    · rw [Nat.mod_eq_of_lt h] at hm; rw [← hm, show i.val + t + L - i.val = t + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hsub : (i.val + t) % L = i.val + t - L := by
        have h1 : i.val + t = (i.val + t - L) + L := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hm; rw [← hm, show i.val + t - L + L - i.val = t by omega, Nat.mod_eq_of_lt ht]
  have hδ_zero : ∀ i j : Fin L, δ i j = 0 ↔ i = j := fun i j => by
    constructor
    · intro h0; apply Fin.ext; have := hδ_eq i j; rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at this; exact this
    · rintro rfl; exact hδ_unique i i 0 hL_pos (by simp [Nat.mod_eq_of_lt i.isLt])
  have hδ_symm : ∀ i j : Fin L, i ≠ j → δ i j + δ j i = L := fun i j hne => by
    have h1 := hδ_lt i j; have h2 := hδ_lt j i
    have hne1 : δ i j ≠ 0 := fun h => hne ((hδ_zero i j).mp h)
    have hsum : (i.val + (δ i j + δ j i)) % L = i.val := by
      rw [← add_assoc, ← Nat.mod_add_mod, hδ_eq i j]; exact hδ_eq j i
    have h0 : (δ i j + δ j i) % L = 0 := by
      have hi := i.isLt
      by_cases hlt : δ i j + δ j i < L
      · have := hδ_unique i i (δ i j + δ j i) hlt hsum
        have := (hδ_zero i i).mpr rfl; omega
      · have hsub : (δ i j + δ j i) % L = δ i j + δ j i - L := by
          have hq1 : δ i j + δ j i = (δ i j + δ j i - L) + L := by omega
          conv_lhs => rw [hq1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hsum' : (i.val + (δ i j + δ j i - L)) % L = i.val := by
          rw [← hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum
        have := hδ_unique i i (δ i j + δ j i - L) (by omega) hsum'
        have := (hδ_zero i i).mpr rfl; omega
    by_cases hlt : δ i j + δ j i < L
    · rw [Nat.mod_eq_of_lt hlt] at h0; omega
    · have hsub : (δ i j + δ j i) % L = δ i j + δ j i - L := by
        have hq1 : δ i j + δ j i = (δ i j + δ j i - L) + L := by omega
        conv_lhs => rw [hq1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  exact ⟨hδ_lt, hδ_eq, hδ_unique, hδ_zero, hδ_symm⟩

private lemma circulant_omegaTwin_char {q k L : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : k * q + 1 ≤ L) :
    let H := circulantDigraph L k (by nlinarith)
    ∀ i j : Fin L, omegaTwin H q i j =
      if circDelta i j ≤ ((q + 1) / 2) * k ∨ (i ≠ j ∧ circDelta j i ≤ (q / 2) * k) then 1 else 0 := by
  intro H
  have hL_pos : 0 < L := by nlinarith
  obtain ⟨hδ_lt, hδ_eq, hδ_unique, hδ_zero, _⟩ := circDelta_props hL_pos
  let δ := @circDelta L
  have hcum_iff : ∀ (r : ℕ) (hr : 1 ≤ r) (hrk : r * k < L) (i j : Fin L),
      H.cumBall r i j = true ↔ 1 ≤ δ i j ∧ δ i j ≤ r * k := by
    intro r hr hrk i j
    rw [OrientedDigraph.cumBall_eq_true_iff]
    constructor
    · rintro ⟨t, ht1, ht2, hw⟩
      have hws : ∀ (s : ℕ) (a b : Fin L), H.hasWalk s a b →
          ∃ d, s ≤ d ∧ d ≤ s * k ∧ (a.val + d) % L = b.val := fun s => by
        induction s with
        | zero => intro a b h; change a = b at h; subst h; exact ⟨0, le_rfl, by simp, by simp [Nat.mod_eq_of_lt a.isLt]⟩
        | succ s ih =>
            intro a b ⟨z, haz, hzb⟩
            obtain ⟨d1, hd1a, hd1b, hm1⟩ := decide_eq_true_eq.mp haz
            obtain ⟨d2, hd2a, hd2b, hm2⟩ := ih z b hzb
            refine ⟨d1 + d2, by omega, by nlinarith, ?_⟩
            rw [← add_assoc, ← Nat.mod_add_mod, hm1]; exact hm2
      obtain ⟨d, hd1, hd2, hm⟩ := hws t i j hw
      have hd_lt : d < L := by nlinarith
      have hdeq := hδ_unique i j d hd_lt hm
      change 1 ≤ circDelta i j ∧ circDelta i j ≤ r * k
      rw [hdeq]; exact ⟨by omega, by nlinarith⟩
    · rintro ⟨hd1, hd2⟩
      -- Decompose `d := δ i j ∈ [1, r * k]` into a walk of length `t ≤ r` with steps in `[1, k]`!
      have hbuild : ∀ (r0 d : ℕ) (a : Fin L), 1 ≤ d → d ≤ r0 * k →
          ∃ t, 1 ≤ t ∧ t ≤ r0 ∧ H.hasWalk t a ⟨(a.val + d) % L, Nat.mod_lt _ hL_pos⟩ := fun r0 => by
        induction r0 with
        | zero => intro d _ hd1' hd2'; simp at hd2'; omega
        | succ r' ih =>
            intro d a hd1' hd2'
            by_cases hdk : d ≤ k
            · refine ⟨1, le_rfl, by omega, ⟨(a.val + d) % L, Nat.mod_lt _ hL_pos⟩,
                decide_eq_true_eq.mpr ⟨d, hd1', hdk, rfl⟩, rfl⟩
            · let z : Fin L := ⟨(a.val + k) % L, Nat.mod_lt _ hL_pos⟩
              have haz : H.adj a z = true := decide_eq_true_eq.mpr ⟨k, hk, le_rfl, rfl⟩
              obtain ⟨t, ht1, ht2, hw⟩ := ih (d - k) z (by omega) (by have : (r' + 1) * k = r' * k + k := (by ring); omega)
              have hfin : (⟨(z.val + (d - k)) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
                  ⟨(a.val + d) % L, Nat.mod_lt _ hL_pos⟩ := by
                apply Fin.ext; dsimp only [z]
                rw [Nat.mod_add_mod, show a.val + k + (d - k) = a.val + d by omega]
              exact ⟨t + 1, by omega, by omega, z, haz, hfin ▸ hw⟩
      obtain ⟨t, ht1, ht2, hw⟩ := hbuild r (δ i j) i hd1 hd2
      have hfin : (⟨(i.val + δ i j) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = j := Fin.ext (hδ_eq i j)
      exact ⟨t, ht1, ht2, hfin ▸ hw⟩
  have htwin_sub : ∀ i j : Fin L, hasOutTwin H i j ∨ hasInTwin H i j →
      i = j ∨ H.cumBall ((q + 1) / 2) i j = true ∨ H.cumBall (q / 2) j i = true := by
    intro i j htw
    by_cases hij : i = j
    · exact Or.inl hij
    -- Clean 4-line sign-checked cancellation mod `L`:
    have hmod_cancel : ∀ (a b c : Fin L) (t : ℕ), t < L → (a.val + t) % L = b.val →
        (c.val + t) % L = b.val → a = c := fun a b c t ht h1 h2 => by
      have hinv : ∀ x : Fin L, (x.val + t) % L = b.val → x.val = (b.val + (L - t)) % L := fun x hx => by
        rw [← hx, Nat.mod_add_mod, show x.val + t + (L - t) = x.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      exact Fin.ext ((hinv a h1).trans (hinv c h2).symm)
    have hdiff_imp : ∀ (a b : Fin L) (s1 s2 : ℕ), 1 ≤ s1 → s1 ≤ k → 1 ≤ s2 → s2 ≤ k →
        (a.val + s1) % L = (b.val + s2) % L →
        a = b ∨ (1 ≤ δ a b ∧ δ a b ≤ k) ∨ (1 ≤ δ b a ∧ δ b a ≤ k) := fun a b s1 s2 hs1a hs1b hs2a hs2b hm => by
      have hkL : k < L := by nlinarith
      by_cases h12 : s1 = s2
      · subst h12; exact Or.inl (hmod_cancel a ⟨(a.val + s1) % L, Nat.mod_lt _ hL_pos⟩ b s1 (by omega) rfl hm.symm)
      · by_cases hlt : s2 < s1
        · right; left
          have hab : (a.val + (s1 - s2)) % L = b.val := by
            have h1 : ((a.val + (s1 - s2)) % L + s2) % L = (b.val + s2) % L := by
              rw [Nat.mod_add_mod, show a.val + (s1 - s2) + s2 = a.val + s1 by omega]; exact hm
            have hfin := hmod_cancel ⟨(a.val + (s1 - s2)) % L, Nat.mod_lt _ hL_pos⟩
              ⟨(b.val + s2) % L, Nat.mod_lt _ hL_pos⟩ b s2 (by omega) h1 rfl
            exact congrArg Fin.val hfin
          change 1 ≤ circDelta a b ∧ circDelta a b ≤ k
          rw [hδ_unique a b (s1 - s2) (by omega) hab]; omega
        · right; right
          have hba : (b.val + (s2 - s1)) % L = a.val := by
            have h1 : ((b.val + (s2 - s1)) % L + s1) % L = (a.val + s1) % L := by
              rw [Nat.mod_add_mod, show b.val + (s2 - s1) + s1 = b.val + s2 by omega]; exact hm.symm
            have hfin := hmod_cancel ⟨(b.val + (s2 - s1)) % L, Nat.mod_lt _ hL_pos⟩
              ⟨(a.val + s1) % L, Nat.mod_lt _ hL_pos⟩ a s1 (by omega) h1 rfl
            exact congrArg Fin.val hfin
          change 1 ≤ circDelta b a ∧ circDelta b a ≤ k
          rw [hδ_unique b a (s2 - s1) (by omega) hba]; omega
    have hr1 : 1 ≤ (q + 1) / 2 := by omega
    have hr2 : 1 ≤ q / 2 := by omega
    have hrk1 : ((q + 1) / 2) * k < L := by
      have : (q + 1) / 2 ≤ q := by omega
      nlinarith
    have hrk2 : (q / 2) * k < L := by
      have : q / 2 ≤ q := by omega
      nlinarith
    rcases htw with ⟨w, hiw, hjw⟩ | ⟨w, hwi, hwj⟩
    · obtain ⟨s1, hs1a, hs1b, hm1⟩ := decide_eq_true_eq.mp hiw
      obtain ⟨s2, hs2a, hs2b, hm2⟩ := decide_eq_true_eq.mp hjw
      rcases hdiff_imp i j s1 s2 hs1a hs1b hs2a hs2b (hm1.trans hm2.symm) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ((hcum_iff _ hr1 hrk1 i j).mpr ⟨h.1, by nlinarith⟩))
      · exact Or.inr (Or.inr ((hcum_iff _ hr2 hrk2 j i).mpr ⟨h.1, by nlinarith⟩))
    · obtain ⟨s1, hs1a, hs1b, hm1⟩ := decide_eq_true_eq.mp hwi
      obtain ⟨s2, hs2a, hs2b, hm2⟩ := decide_eq_true_eq.mp hwj
      -- `w + s1 ≡ i`, `w + s2 ≡ j` ⇒ `i + s2 ≡ j + s1`!
      have hcross : (i.val + s2) % L = (j.val + s1) % L := by
        rw [← hm1, ← hm2, Nat.mod_add_mod, Nat.mod_add_mod, show w.val + s1 + s2 = w.val + s2 + s1 by omega]
      rcases hdiff_imp i j s2 s1 hs2a hs2b hs1a hs1b hcross with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ((hcum_iff _ hr1 hrk1 i j).mpr ⟨h.1, by nlinarith⟩))
      · exact Or.inr (Or.inr ((hcum_iff _ hr2 hrk2 j i).mpr ⟨h.1, by nlinarith⟩))
  have homega_val : ∀ i j : Fin L, omegaTwin H q i j =
      if δ i j ≤ ((q + 1) / 2) * k ∨ (i ≠ j ∧ δ j i ≤ (q / 2) * k) then 1 else 0 := fun i j => by
    have hr1 : 1 ≤ (q + 1) / 2 := by omega
    have hr2 : 1 ≤ q / 2 := by omega
    have hrk1 : ((q + 1) / 2) * k < L := by have : (q + 1) / 2 ≤ q := (by omega); nlinarith
    have hrk2 : (q / 2) * k < L := by have : q / 2 ≤ q := (by omega); nlinarith
    dsimp only [omegaTwin, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      have hcore : i = j ∨ H.cumBall ((q + 1) / 2) i j = true ∨ H.cumBall (q / 2) j i = true := by
        rcases h with h1 | h2 | h3 | h4 | h5
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
        · exact htwin_sub i j (Or.inl h4)
        · exact htwin_sub i j (Or.inr h5)
      rcases hcore with rfl | hf | hb
      · left; change circDelta i i ≤ _; rw [(hδ_zero i i).mpr rfl]; omega
      · left; exact ((hcum_iff _ hr1 hrk1 i j).mp hf).2
      · have hne : i ≠ j := fun h => by
          subst h; have hge : 1 ≤ circDelta i i := ((hcum_iff _ hr2 hrk2 i i).mp hb).1
          rw [(hδ_zero i i).mpr rfl] at hge; omega
        right; exact ⟨hne, ((hcum_iff _ hr2 hrk2 j i).mp hb).2⟩
    · rintro (hf | ⟨hne, hb⟩)
      · by_cases hij : i = j
        · exact Or.inl hij
        · have hd1 : 1 ≤ δ i j := by
            have h0 : δ i j ≠ 0 := fun h => hij ((hδ_zero i j).mp h); omega
          exact Or.inr (Or.inl ((hcum_iff _ hr1 hrk1 i j).mpr ⟨hd1, hf⟩))
      · have hd1 : 1 ≤ δ j i := by
          have h0 : δ j i ≠ 0 := fun h => hne ((hδ_zero j i).mp h).symm; omega
        exact Or.inr (Or.inr (Or.inl ((hcum_iff _ hr2 hrk2 j i).mpr ⟨hd1, hb⟩)))
  exact homega_val

private lemma circulant_masterQ_evalZ {q k L : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : k * q + 1 ≤ L)
    (R off : ℕ) (c : Fin R → ℝ)
    (hoff_le : off ≤ R) (hRk : R * k < L) (hcnn : ∀ u : Fin R, 0 ≤ c u) (hcsum : ∑ u : Fin R, c u = 1) :
    let H := circulantDigraph L k (by nlinarith)
    let cExt : ℤ → ℝ := fun z => if h : 0 ≤ z ∧ z < (R : ℤ) then c ⟨z.toNat, by omega⟩ else 0
    let Wval (x : ℤ) : ℝ :=
      (if (k : ℤ) ∣ x then cExt ((off : ℤ) + x / (k : ℤ)) else 0) +
      (q : ℝ) * cExt ((off : ℤ) + (x - 1) / (k : ℤ))
    ∃ Q : Matrix (Fin L) (Fin L) ℝ,
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin L, Q i j = 1) ∧
      ∀ i j : Fin L,
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j =
          if circDelta i j ≤ (R - off) * k then Wval (circDelta i j : ℤ)
          else if L - off * k ≤ circDelta i j then Wval (-((L - circDelta i j : ℕ) : ℤ))
          else 0 := by
  intro H cExt Wval
  have hL_pos : 0 < L := by nlinarith
  obtain ⟨hδ_lt, hδ_eq, hδ_unique, _, _⟩ := circDelta_props hL_pos
  let δ := @circDelta L
  have hoff_lt : off * k < L := by nlinarith
  let sh (i : Fin L) (u : Fin R) : Fin L := ⟨(i.val + u.val * k + (L - off * k)) % L, Nat.mod_lt _ hL_pos⟩
  let Q : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i x => ∑ u : Fin R, if sh i u = x then c u else 0
  have hQnn : ∀ i j, 0 ≤ Q i j := fun i j => by
    dsimp only [Q, Matrix.of_apply]
    exact Finset.sum_nonneg fun u _ => by split_ifs; exact hcnn u; exact le_rfl
  have hQrow : ∀ i, ∑ j : Fin L, Q i j = 1 := fun i => by
    dsimp only [Q, Matrix.of_apply]; rw [Finset.sum_comm]
    calc ∑ u : Fin R, ∑ j : Fin L, (if sh i u = j then c u else 0)
        = ∑ u : Fin R, c u := Finset.sum_congr rfl fun u _ => by simp
      _ = 1 := hcsum
  have hQeval : ∀ i j : Fin L,
      (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j =
        (∑ u : Fin R, if (u.val * k + (L - off * k)) % L = δ i j then c u else 0) +
        (q : ℝ) * ∑ u : Fin R,
          if ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ (u.val * k + s + (L - off * k)) % L = δ i j then c u else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    have h1 : ∀ x : Fin L, Q i x * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat) x j =
        ∑ u : Fin R, if sh i u = x then c u * ((if x = j then (1 : ℝ) else 0) + (q : ℝ) * (if H.adj x j = true then 1 else 0)) else 0 := fun x => by
      dsimp only [Q, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, OrientedDigraph.adjMat, smul_eq_mul]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_comm]
    have hcoll : ∀ u : Fin R,
        (∑ x : Fin L, if sh i u = x then c u * ((if x = j then (1 : ℝ) else 0) + (q : ℝ) * (if H.adj x j = true then 1 else 0)) else 0) =
        (if sh i u = j then c u else 0) + (q : ℝ) * (if H.adj (sh i u) j = true then c u else 0) := fun u => by
      rw [Finset.sum_eq_single (sh i u)]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro x _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcoll, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsh_eq : ∀ u : Fin R, (sh i u = j) ↔ (u.val * k + (L - off * k)) % L = δ i j := fun u => by
      constructor
      · intro heq
        have hval : (i.val + (u.val * k + (L - off * k)) % L) % L = j.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← add_assoc]; exact congrArg Fin.val heq
        exact (hδ_unique i j _ (Nat.mod_lt _ hL_pos) hval).symm
      · intro hmod; apply Fin.ext; dsimp only [sh]
        rw [add_assoc, ← Nat.add_mod_mod, hmod]; exact hδ_eq i j
    have hsh_adj : ∀ u : Fin R, (H.adj (sh i u) j = true) ↔
        ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ (u.val * k + s + (L - off * k)) % L = δ i j := fun u => by
      simp only [H, circulantDigraph, decide_eq_true_eq]
      refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro hm
        have hval : (i.val + (u.val * k + s + (L - off * k)) % L) % L = j.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1' : (i.val + (u.val * k + s + (L - off * k))) % L =
              ((i.val + u.val * k + (L - off * k)) % L + s) % L := by
            rw [Nat.mod_add_mod]; congr 1; omega
          rw [h1']; exact hm
        exact (hδ_unique i j _ (Nat.mod_lt _ hL_pos) hval).symm
      · intro hm; dsimp only [sh]
        rw [Nat.mod_add_mod, show i.val + u.val * k + (L - off * k) + s =
          i.val + (u.val * k + s + (L - off * k)) by omega, ← Nat.add_mod_mod, hm]
        exact hδ_eq i j
    congr 1
    · exact Finset.sum_congr rfl fun u _ => if_congr (hsh_eq u) rfl rfl
    · congr 1; exact Finset.sum_congr rfl fun u _ => if_congr (hsh_adj u) rfl rfl
  refine ⟨Q, hQnn, hQrow, fun i j => ?_⟩
  rw [hQeval i j]
  set d := δ i j
  have hd_lt : d < L := hδ_lt i j
  have hspan : (R - off) * k + off * k = R * k := by rw [← Nat.add_mul, Nat.sub_add_cancel hoff_le]
  have hshift_iff : ∀ y : ℕ, y ≤ R * k →
      ((y + (L - off * k)) % L = d ↔
        (d ≤ (R - off) * k ∧ y = d + off * k) ∨ (L - off * k ≤ d ∧ y + (L - d) = off * k)) := fun y hy => by
    by_cases hlt : y < off * k
    · have hmod : (y + (L - off * k)) % L = L - (off * k - y) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod]; constructor
      · intro heq; right; omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    · have hmod : (y + (L - off * k)) % L = y - off * k := by
        have h1 : y + (L - off * k) = (y - off * k) + L := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]; constructor
      · intro heq; left; omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
  have hu_le : ∀ (u : Fin R) (s : ℕ), s ≤ k → u.val * k + s ≤ R * k := fun u s hs => by
    have h1 : (u.val + 1) * k ≤ R * k := Nat.mul_le_mul_right k u.isLt
    have h2 : u.val * k + k = (u.val + 1) * k := by ring
    omega
  have hS1Z : ∀ x : ℤ, (∑ u : Fin R, if ((u.val : ℤ) * (k : ℤ) = (off : ℤ) * (k : ℤ) + x) then c u else 0) =
      if (k : ℤ) ∣ x then cExt ((off : ℤ) + x / (k : ℤ)) else 0 := fun x => by
    have hk_posZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    by_cases hdiv : (k : ℤ) ∣ x
    · rw [ite_eq_left hdiv]
      obtain ⟨q0, rfl⟩ := hdiv
      have hq0 : (k : ℤ) * q0 / (k : ℤ) = q0 := Int.mul_ediv_cancel_left q0 (ne_of_gt hk_posZ)
      rw [hq0]; dsimp only [cExt]
      by_cases hrg : 0 ≤ (off : ℤ) + q0 ∧ (off : ℤ) + q0 < (R : ℤ)
      · rw [dite_eq_left hrg]
        let u0 : Fin R := ⟨((off : ℤ) + q0).toNat, by omega⟩
        rw [Finset.sum_eq_single u0]
        · have hu0 : (u0.val : ℤ) = (off : ℤ) + q0 := by dsimp [u0]; omega
          rw [ite_eq_left (by rw [hu0]; ring)]
        · intro u _ hne; rw [ite_eq_right]; intro h
          have : (u.val : ℤ) * (k : ℤ) = ((off : ℤ) + q0) * (k : ℤ) := by linarith
          have huq : (u.val : ℤ) = (off : ℤ) + q0 := Int.eq_of_mul_eq_mul_right (ne_of_gt hk_posZ) this
          exact hne (Fin.ext (by dsimp [u0]; omega))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dite_eq_right hrg]; refine Finset.sum_eq_zero fun u _ => ite_eq_right fun h => ?_
        have : (u.val : ℤ) * (k : ℤ) = ((off : ℤ) + q0) * (k : ℤ) := by linarith
        have huq : (u.val : ℤ) = (off : ℤ) + q0 := Int.eq_of_mul_eq_mul_right (ne_of_gt hk_posZ) this
        have := u.isLt; exact hrg ⟨by omega, by omega⟩
    · rw [ite_eq_right hdiv]; refine Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hdiv ?_
      exact ⟨(u.val : ℤ) - (off : ℤ), by linarith⟩
  have hS2Z : ∀ x : ℤ, (∑ u : Fin R, if (∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ (u.val : ℤ) * (k : ℤ) + (s : ℤ) = (off : ℤ) * (k : ℤ) + x) then c u else 0) =
      cExt ((off : ℤ) + (x - 1) / (k : ℤ)) := fun x => by
    have hk_posZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    set q0 := (x - 1) / (k : ℤ)
    set r0 := (x - 1) % (k : ℤ)
    have hdm : (k : ℤ) * q0 + r0 = x - 1 := by dsimp only [q0, r0]; rw [Int.emod_def]; ring
    have hr0_lo : 0 ≤ r0 := Int.emod_nonneg _ (ne_of_gt hk_posZ)
    have hr0_hi : r0 < (k : ℤ) := Int.emod_lt_of_pos _ hk_posZ
    dsimp only [cExt]
    by_cases hrg : 0 ≤ (off : ℤ) + q0 ∧ (off : ℤ) + q0 < (R : ℤ)
    · rw [dite_eq_left hrg]
      let u0 : Fin R := ⟨((off : ℤ) + q0).toNat, by omega⟩
      rw [Finset.sum_eq_single u0]
      · rw [ite_eq_left ⟨r0.toNat + 1, by omega, by omega, by
          have hu0 : (u0.val : ℤ) = (off : ℤ) + q0 := by dsimp [u0]; omega
          have hr0' : ((r0.toNat + 1 : ℕ) : ℤ) = r0 + 1 := by omega
          rw [hu0, hr0']; linarith⟩]
      · intro u _ hne; rw [ite_eq_right]; rintro ⟨s, hs1, hs2, heq⟩
        have h1 : (k : ℤ) * ((u.val : ℤ) - (off : ℤ)) + ((s : ℤ) - 1) = (k : ℤ) * q0 + r0 := by linarith
        have hs_lo : (0 : ℤ) ≤ (s : ℤ) - 1 := by omega
        have hs_hi : (s : ℤ) - 1 < (k : ℤ) := by omega
        have huq : (u.val : ℤ) - (off : ℤ) = q0 := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have := mul_le_mul_of_nonneg_left (show (u.val : ℤ) - (off : ℤ) + 1 ≤ q0 by omega) hk_posZ.le; linarith
          · have := mul_le_mul_of_nonneg_left (show q0 + 1 ≤ (u.val : ℤ) - (off : ℤ) by omega) hk_posZ.le; linarith
        exact hne (Fin.ext (by dsimp [u0]; omega))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right hrg]; refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
      rintro ⟨s, hs1, hs2, heq⟩
      have h1 : (k : ℤ) * ((u.val : ℤ) - (off : ℤ)) + ((s : ℤ) - 1) = (k : ℤ) * q0 + r0 := by linarith
      have hs_lo : (0 : ℤ) ≤ (s : ℤ) - 1 := by omega
      have hs_hi : (s : ℤ) - 1 < (k : ℤ) := by omega
      have huq : (u.val : ℤ) - (off : ℤ) = q0 := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have := mul_le_mul_of_nonneg_left (show (u.val : ℤ) - (off : ℤ) + 1 ≤ q0 by omega) hk_posZ.le; linarith
        · have := mul_le_mul_of_nonneg_left (show q0 + 1 ≤ (u.val : ℤ) - (off : ℤ) by omega) hk_posZ.le; linarith
      have := u.isLt; exact hrg ⟨by omega, by omega⟩
  by_cases hd_lo : d ≤ (R - off) * k
  · rw [ite_eq_left hd_lo]; dsimp only [Wval]; rw [← hS1Z (d : ℤ), ← hS2Z (d : ℤ)]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl
      rw [hshift_iff (u.val * k) (by have := hu_le u 0 (by omega); omega)]
      constructor
      · rintro (⟨_, h⟩ | ⟨hge, _⟩)
        · have : ((u.val * k : ℕ) : ℤ) = ((d + off * k : ℕ) : ℤ) := by exact_mod_cast h
          push_cast at this; linarith
        · omega
      · intro h; left; exact ⟨hd_lo, by
          have : ((u.val * k : ℕ) : ℤ) = ((d + off * k : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this⟩
    · congr 1; refine Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl
      refine exists_congr fun s => and_congr_right fun hs1 => and_congr_right fun hs2 => ?_
      rw [hshift_iff (u.val * k + s) (hu_le u s hs2)]
      constructor
      · rintro (⟨_, h⟩ | ⟨hge, _⟩)
        · have : ((u.val * k + s : ℕ) : ℤ) = ((d + off * k : ℕ) : ℤ) := by exact_mod_cast h
          push_cast at this; linarith
        · omega
      · intro h; left; exact ⟨hd_lo, by
          have : ((u.val * k + s : ℕ) : ℤ) = ((d + off * k : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this⟩
  · rw [ite_eq_right hd_lo]
    by_cases hd_hi : L - off * k ≤ d
    · rw [ite_eq_left hd_hi]; dsimp only [Wval]; rw [← hS1Z (-((L - d : ℕ) : ℤ)), ← hS2Z (-((L - d : ℕ) : ℤ))]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl
        rw [hshift_iff (u.val * k) (by have := hu_le u 0 (by omega); omega)]
        constructor
        · rintro (⟨hle, _⟩ | ⟨_, h⟩)
          · exact absurd hle hd_lo
          · have : ((u.val * k + (L - d) : ℕ) : ℤ) = ((off * k : ℕ) : ℤ) := by exact_mod_cast h
            push_cast at this; linarith
        · intro h; right; exact ⟨hd_hi, by
            have : ((u.val * k + (L - d) : ℕ) : ℤ) = ((off * k : ℕ) : ℤ) := by push_cast; linarith
            exact_mod_cast this⟩
      · congr 1; refine Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl
        refine exists_congr fun s => and_congr_right fun hs1 => and_congr_right fun hs2 => ?_
        rw [hshift_iff (u.val * k + s) (hu_le u s hs2)]
        constructor
        · rintro (⟨hle, _⟩ | ⟨_, h⟩)
          · exact absurd hle hd_lo
          · have : ((u.val * k + s + (L - d) : ℕ) : ℤ) = ((off * k : ℕ) : ℤ) := by exact_mod_cast h
            push_cast at this; linarith
        · intro h; right; exact ⟨hd_hi, by
            have : ((u.val * k + s + (L - d) : ℕ) : ℤ) = ((off * k : ℕ) : ℤ) := by push_cast; linarith
            exact_mod_cast this⟩
    · rw [ite_eq_right hd_hi]
      have h1 : (∑ u : Fin R, if (u.val * k + (L - off * k)) % L = d then c u else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => ite_eq_right fun h => by
          rcases (hshift_iff (u.val * k) (by have := hu_le u 0 (by omega); omega)).mp h with ⟨hle, _⟩ | ⟨hge, _⟩
          · exact hd_lo hle
          · exact hd_hi hge
      have h2 : (∑ u : Fin R, if ∃ s, 1 ≤ s ∧ s ≤ k ∧ (u.val * k + s + (L - off * k)) % L = d then c u else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => ite_eq_right fun ⟨s, hs1, hs2, h⟩ => by
          rcases (hshift_iff (u.val * k + s) (hu_le u s hs2)).mp h with ⟨hle, _⟩ | ⟨hge, _⟩
          · exact hd_lo hle
          · exact hd_hi hge
      rw [h1, h2]; ring

private lemma linearRamp_masterQ_even {q k L : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : k * q + 1 ≤ L)
    (hpar : q % 2 = 0) :
    let H := circulantDigraph L k (by nlinarith)
    ∃ Q : Matrix (Fin L) (Fin L) ℝ,
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin L, Q i j = 1) ∧
      ∀ i j : Fin L,
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) j i =
        omegaTwin H q i j + omegaTwin H q j i := by
  intro H
  have hL_pos : 0 < L := by nlinarith
  obtain ⟨_, _, _, hδ_zero, hδ_symm⟩ := circDelta_props hL_pos
  have homega_val := circulant_omegaTwin_char hq hk hL
  let δ := @circDelta L
  set m := q / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  -- **EVEN `q = 2 * m`:** `R = 2 * m - 1`, `off = m - 1`, `c(u) = (u + 1) / (m * (2 * m - 1))`!
  have hq_eq : q = 2 * m := by dsimp [m]; omega
  set R := 2 * m - 1
  set off := m - 1
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 * m - 1 := by omega
    positivity
  let c : Fin R → ℝ := fun u => ((u.val + 1 : ℕ) : ℝ) / ((m : ℝ) * ((2 * m - 1 : ℕ) : ℝ))
  have hcnn : ∀ u : Fin R, 0 ≤ c u := fun u => by dsimp [c]; positivity
  have hcsum : ∑ u : Fin R, c u = 1 := by
    dsimp only [c]; rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt hden_pos)]
    have hnat : 2 * ∑ u : Fin R, (u.val + 1) = R * (R + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) R]
      have hind : ∀ t : ℕ, 2 * ∑ i ∈ Finset.range t, (i + 1) = t * (t + 1) := fun t => by
        induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ]; linarith
      exact hind R
    have hR1 : R + 1 = 2 * m := by dsimp [R]; omega
    rw [hR1] at hnat
    have hcast : 2 * ∑ u : Fin R, ((u.val + 1 : ℕ) : ℝ) = ((R * (2 * m) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hcast
    dsimp only [R] at hcast ⊢; linarith
  have hRk : R * k < L := by
    have h1 : R ≤ q := by dsimp [R]; omega
    have h2 : R * k ≤ k * q := by rw [mul_comm k q]; exact Nat.mul_le_mul_right k h1
    omega
  obtain ⟨Q, hQnn, hQrow, hQeval⟩ := circulant_masterQ_evalZ hq hk hL R off c (by dsimp [R, off]; omega) hRk hcnn hcsum
  refine ⟨Q, hQnn, hQrow, fun i j => ?_⟩
  rw [hQeval i j, hQeval j i, homega_val i j, homega_val j i]
  set cExt : ℤ → ℝ := fun z => if h : 0 ≤ z ∧ z < (R : ℤ) then c ⟨z.toNat, by omega⟩ else 0
  have h2m1R : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h2m1_ne : 2 * (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hdenE_ne : (m : ℝ) * (2 * (m : ℝ) - 1) ≠ 0 := mul_ne_zero hm_ne h2m1_ne
  have hcExt_eq : ∀ z : ℤ, -1 ≤ z → z < (R : ℤ) → cExt z = ((z : ℝ) + 1) / ((m : ℝ) * (2 * (m : ℝ) - 1)) := fun z hlo hhi => by
    dsimp only [cExt]
    by_cases h0 : 0 ≤ z
    · rw [dite_eq_left ⟨h0, hhi⟩]; dsimp only [c]; rw [h2m1R]; congr 1
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h0
      have : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast this
      push_cast; linarith
    · have hz1 : z = -1 := by omega
      rw [dite_eq_right (fun h => h0 h.1), hz1]; norm_num
  have hRoff : R - off = m := by dsimp [R, off]; omega
  have hq1 : (q + 1) / 2 = m := by omega
  have hm1_Z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  have hoff_Z : (off : ℤ) = (m : ℤ) - 1 := by dsimp [off]; omega
  have hR_Z : (R : ℤ) = 2 * (m : ℤ) - 1 := by dsimp [R]; omega
  have hoffR : (off : ℝ) = (m : ℝ) - 1 := by dsimp [off]; rw [Nat.cast_sub (by omega)]; simp
  have hqR : (q : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hq_eq
  -- Helper: for ANY `1 ≤ d ≤ m * k`, check `Wval(d) + Wval(-d) = 2`!
  have hsym_pair : ∀ d : ℕ, 1 ≤ d → d ≤ m * k →
      ((if (k : ℤ) ∣ (d : ℤ) then cExt ((off : ℤ) + (d : ℤ) / (k : ℤ)) else 0) +
        (q : ℝ) * cExt ((off : ℤ) + ((d : ℤ) - 1) / (k : ℤ))) +
      (if d ≤ off * k then
        (if (k : ℤ) ∣ -(d : ℤ) then cExt ((off : ℤ) + -(d : ℤ) / (k : ℤ)) else 0) +
        (q : ℝ) * cExt ((off : ℤ) + (-(d : ℤ) - 1) / (k : ℤ))
      else 0) = 2 := by
    intro d hd1 hdm
    have hk_posZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    let p := (d - 1) / k
    have hp_lt : p < m := Nat.div_lt_of_lt_mul (by have : k * m = m * k := mul_comm _ _; omega)
    have hp_lt_Z : (p : ℤ) < (m : ℤ) := by exact_mod_cast hp_lt
    have hdm_n : d - 1 = k * p + (d - 1) % k := (Nat.div_add_mod (d - 1) k).symm
    have hrem_lt : (d - 1) % k < k := Nat.mod_lt _ hk
    have hdm_Z : (d : ℤ) - 1 = (k : ℤ) * (p : ℤ) + (((d - 1) % k : ℕ) : ℤ) := by
      have h1 : ((d - 1 : ℕ) : ℤ) = ((k * p + (d - 1) % k : ℕ) : ℤ) := by exact_mod_cast hdm_n
      rw [Nat.cast_sub hd1, Nat.cast_one, Nat.cast_add, Nat.cast_mul] at h1; exact h1
    have hdiv_pos : ((d : ℤ) - 1) / (k : ℤ) = (p : ℤ) := by
      rw [hdm_Z, Int.mul_add_ediv_left _ _ (ne_of_gt hk_posZ),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hrem_lt), add_zero]
    by_cases hdk : (k : ℤ) ∣ (d : ℤ)
    · have hdk_neg : (k : ℤ) ∣ -(d : ℤ) := dvd_neg.mpr hdk
      have hd_eq : d = (p + 1) * k := by
        obtain ⟨t, ht⟩ := Int.ofNat_dvd.mp hdk
        have ht_eq : t = p + 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : k * t ≤ k * p := Nat.mul_le_mul_left k (by omega); omega
          · have h1 : k * (p + 2) ≤ k * t := Nat.mul_le_mul_left k (by omega)
            have h2 : k * (p + 2) = k * p + k + k := by ring
            omega
        rw [ht, ht_eq, mul_comm]
      have hq_pos : (d : ℤ) / (k : ℤ) = (p : ℤ) + 1 := by
        have : (d : ℤ) = (k : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast (by rw [hd_eq, mul_comm])
        rw [this, Int.mul_ediv_cancel_left _ (ne_of_gt hk_posZ)]
      have hq_neg : -(d : ℤ) / (k : ℤ) = -((p : ℤ) + 1) := by
        have : -(d : ℤ) = (k : ℤ) * (-((p : ℤ) + 1)) := by
          have : (d : ℤ) = (k : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast (by rw [hd_eq, mul_comm])
          linarith
        rw [this, Int.mul_ediv_cancel_left _ (ne_of_gt hk_posZ)]
      have hq_neg2 : (-(d : ℤ) - 1) / (k : ℤ) = -((p : ℤ) + 2) := by
        have : -(d : ℤ) - 1 = (k : ℤ) * (-((p : ℤ) + 2)) + ((k : ℤ) - 1) := by
          have : (d : ℤ) = (k : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast (by rw [hd_eq, mul_comm])
          linarith
        rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hk_posZ),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      by_cases hpm : p + 1 = m
      · -- Top multiple `d = m * k`: `d > off * k`!
        have hgt : ¬(d ≤ off * k) := by
          have h1 : off * k + k = m * k := by
            dsimp only [off]; rw [show (m - 1) * k + k = (m - 1) * k + 1 * k by ring,
              ← Nat.add_mul, Nat.sub_add_cancel hm1]
          rw [hd_eq, hpm]; omega
        rw [ite_eq_left hdk, ite_eq_right hgt, hq_pos, hdiv_pos]
        have h0 : cExt ((off : ℤ) + ((p : ℤ) + 1)) = 0 := dite_eq_right (by omega)
        rw [h0, hcExt_eq ((off : ℤ) + (p : ℤ)) (by omega) (by omega)]
        have hpR : (p : ℝ) = (m : ℝ) - 1 := by
          have : ((p + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hpm
          push_cast at this; linarith
        push_cast; rw [hoffR, hpR, hqR]
        apply mul_right_cancel₀ hdenE_ne
        simp only [add_mul, zero_mul, mul_assoc, div_mul_cancel₀ _ hdenE_ne]; ring
      · -- Interior multiple `1 ≤ p + 1 ≤ m - 1 = off`: `d ≤ off * k`!
        have hp1 : p + 1 ≤ off := by dsimp [off]; omega
        have hp0_Z : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
        have hp1_le_Z : (p : ℤ) + 2 ≤ (m : ℤ) := by
          have : p + 2 ≤ m := by dsimp [off] at hp1; omega
          exact_mod_cast this
        have hle : d ≤ off * k := by rw [hd_eq]; exact Nat.mul_le_mul_right k hp1
        rw [ite_eq_left hdk, ite_eq_left hle, ite_eq_left hdk_neg, hq_pos, hdiv_pos, hq_neg, hq_neg2]
        rw [hcExt_eq ((off : ℤ) + ((p : ℤ) + 1)) (by linarith [hoff_Z, hm1_Z, hp0_Z]) (by linarith [hoff_Z, hR_Z, hp1_le_Z]),
            hcExt_eq ((off : ℤ) + (p : ℤ)) (by linarith [hoff_Z, hm1_Z, hp0_Z]) (by linarith [hoff_Z, hR_Z, hp1_le_Z]),
            hcExt_eq ((off : ℤ) + -((p : ℤ) + 1)) (by linarith [hoff_Z, hp1_le_Z]) (by linarith [hoff_Z, hR_Z, hm1_Z, hp0_Z]),
            hcExt_eq ((off : ℤ) + -((p : ℤ) + 2)) (by linarith [hoff_Z, hp1_le_Z]) (by linarith [hoff_Z, hR_Z, hm1_Z, hp0_Z])]
        push_cast; rw [hoffR, hqR]
        apply mul_right_cancel₀ hdenE_ne
        simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hdenE_ne]; ring
    · -- Non-multiple `d = k * p + r` (`1 ≤ r ≤ k - 1`), so `p ≤ m - 1` and `d < m * k`!
      have hdk_neg : ¬((k : ℤ) ∣ -(d : ℤ)) := fun h => hdk (dvd_neg.mp h)
      have hq_neg2 : (-(d : ℤ) - 1) / (k : ℤ) = -((p : ℤ) + 1) := by
        have hrem_ne : (d - 1) % k ≠ k - 1 := fun h => hdk ⟨(p : ℤ) + 1, by
          have hk1 : k * (p + 1) = k * p + k := by ring
          have hd_eq : d = k * (p + 1) := by omega
          exact_mod_cast hd_eq⟩
        have h1 : -(d : ℤ) - 1 = (k : ℤ) * (-((p : ℤ) + 1)) + ((k : ℤ) - (((d - 1) % k : ℕ) : ℤ) - 2) := by
          linarith [hdm_Z]
        rw [h1, Int.mul_add_ediv_left _ _ (ne_of_gt hk_posZ),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      rw [ite_eq_right hdk, hdiv_pos]
      by_cases hle : d ≤ off * k
      · have hp_lt_off : p < off := Nat.div_lt_of_lt_mul (by have : k * off = off * k := mul_comm _ _; omega)
        have hp0_Z : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
        have hp_le_Z : (p : ℤ) + 2 ≤ (m : ℤ) := by
          have : p + 2 ≤ m := by dsimp [off] at hp_lt_off; omega
          exact_mod_cast this
        rw [ite_eq_left hle, ite_eq_right hdk_neg, hq_neg2]
        rw [hcExt_eq ((off : ℤ) + (p : ℤ)) (by linarith [hoff_Z, hm1_Z, hp0_Z]) (by linarith [hoff_Z, hR_Z, hp_le_Z]),
            hcExt_eq ((off : ℤ) + -((p : ℤ) + 1)) (by linarith [hoff_Z, hp_le_Z]) (by linarith [hoff_Z, hR_Z, hm1_Z, hp0_Z])]
        push_cast; rw [hoffR, hqR]
        apply mul_right_cancel₀ hdenE_ne
        simp only [add_mul, zero_mul, mul_assoc, div_mul_cancel₀ _ hdenE_ne]; ring
      · -- `off * k < d < m * k`, i.e., `p = off = m - 1`, so `off - (p + 1) = -1` (where `cExt(-1) = 0` anyway!)
        have hp_eq : p = off := by
          by_contra hne
          have hple : p + 1 ≤ off := by dsimp [off]; omega
          have h1 : k * (p + 1) ≤ k * off := Nat.mul_le_mul_left k hple
          have h2 : k * (p + 1) = k * p + k := by ring
          rw [mul_comm k off] at h1; omega
        rw [ite_eq_right hle, hcExt_eq ((off : ℤ) + (p : ℤ)) (by omega) (by omega)]
        have hpR : (p : ℝ) = (m : ℝ) - 1 := by
          have : (p : ℝ) = (off : ℝ) := by exact_mod_cast hp_eq
          linarith [hoffR]
        push_cast; rw [hoffR, hpR, hqR]
        apply mul_right_cancel₀ hdenE_ne
        simp only [add_mul, zero_mul, mul_assoc, div_mul_cancel₀ _ hdenE_ne]; ring
  -- Now evaluate `i = j` vs `i ≠ j`!
  by_cases hij : i = j
  · subst hij
    have hd0 : circDelta i i = 0 := (hδ_zero i i).mpr rfl
    rw [hd0, ite_eq_left (by omega), ite_eq_left (Or.inl (by omega))]
    have hdiv0 : (k : ℤ) ∣ (0 : ℤ) := dvd_zero _
    have h0k : (0 : ℤ) / (k : ℤ) = 0 := Int.zero_ediv _
    have hm1k : ((0 : ℤ) - 1) / (k : ℤ) = -1 := by
      have : (0 : ℤ) - 1 = (k : ℤ) * (-1) + ((k : ℤ) - 1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (by exact_mod_cast Nat.ne_of_gt hk),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    simp only [Nat.cast_zero, hdiv0, ↓reduceIte, h0k, add_zero, hm1k]
    rw [hcExt_eq (off : ℤ) (by omega) (by omega),
        hcExt_eq ((off : ℤ) + -1) (by omega) (by omega)]
    push_cast; rw [hoffR, hqR]
    apply mul_right_cancel₀ hdenE_ne
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hdenE_ne]; ring
  · have hsym := hδ_symm i j hij
    have hd1_pos : 1 ≤ circDelta i j := by have : circDelta i j ≠ 0 := fun h => hij ((hδ_zero i j).mp h); omega
    have hd2_pos : 1 ≤ circDelta j i := by have : circDelta j i ≠ 0 := fun h => hij ((hδ_zero j i).mp h).symm; omega
    have hno_both : ¬(circDelta i j ≤ m * k ∧ circDelta j i ≤ m * k) := by
      intro ⟨h1, h2⟩; have : m * k + m * k = k * q := by rw [hq_eq]; ring
      omega
    by_cases h1 : circDelta i j ≤ m * k
    · have h2 : ¬(circDelta j i ≤ m * k) := fun h => hno_both ⟨h1, h⟩
      rw [hRoff, hq1, ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1), ite_eq_left (Or.inr ⟨Ne.symm hij, h1⟩)]
      have heq_sub : L - circDelta j i = circDelta i j := by omega
      have hcond : (L - off * k ≤ circDelta j i) ↔ (circDelta i j ≤ off * k) := by omega
      rw [if_congr hcond (by rw [heq_sub]) rfl]
      exact (hsym_pair (circDelta i j) hd1_pos h1).trans (by norm_num)
    · by_cases h2 : circDelta j i ≤ m * k
      · rw [hRoff, hq1, ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr ⟨hij, h2⟩), ite_eq_left (Or.inl h2)]
        have heq_sub : L - circDelta i j = circDelta j i := by omega
        have hcond : (L - off * k ≤ circDelta i j) ↔ (circDelta j i ≤ off * k) := by omega
        rw [if_congr hcond (by rw [heq_sub]) rfl, add_comm]
        exact (hsym_pair (circDelta j i) hd2_pos h2).trans (by norm_num)
      · have hoff_le_mk : off * k ≤ m * k := Nat.mul_le_mul_right k (by dsimp [off]; omega)
        have hn1 : ¬(L - off * k ≤ circDelta i j) := by omega
        have hn2 : ¬(L - off * k ≤ circDelta j i) := by omega
        rw [hRoff, hq1, ite_eq_right h1, ite_eq_right hn1, ite_eq_right h2, ite_eq_right hn2,
            ite_eq_right (by tauto), ite_eq_right (by tauto)]

private lemma linearRamp_masterQ_odd {q k L : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : k * q + 1 ≤ L)
    (hpar : q % 2 ≠ 0) :
    let H := circulantDigraph L k (by nlinarith)
    ∃ Q : Matrix (Fin L) (Fin L) ℝ,
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin L, Q i j = 1) ∧
      ∀ i j : Fin L,
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) j i =
        omegaTwin H q i j + omegaTwin H q j i := by
  intro H
  have hL_pos : 0 < L := by nlinarith
  obtain ⟨_, _, _, hδ_zero, hδ_symm⟩ := circDelta_props hL_pos
  have homega_val := circulant_omegaTwin_char hq hk hL
  let m := q / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  -- **ODD `q = 2 * m + 1`:** `R = 2 * m + 1`, `off = m`,
  -- `c(u) = if u < 2 * m then (2 * u + 1) / (2 * m * (2 * m + 1)) else 1 / (2 * m + 1)`!
  have hq_eq : q = 2 * m + 1 := by dsimp [m]; omega
  let R := 2 * m + 1
  let off := m
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hdenO_ne : 2 * (m : ℝ) * (2 * (m : ℝ) + 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm_ne) h2m1_ne
  have hqR : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hq_eq
  let c : Fin R → ℝ := fun u =>
    if u.val < 2 * m then ((2 * u.val + 1 : ℕ) : ℝ) / (2 * (m : ℝ) * (2 * (m : ℝ) + 1))
    else 1 / (2 * (m : ℝ) + 1)
  have hcnn : ∀ u : Fin R, 0 ≤ c u := fun u => by dsimp [c]; split_ifs <;> positivity
  have hcsum : ∑ u : Fin R, c u = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : c (Fin.last (2 * m)) = 1 / (2 * (m : ℝ) + 1) := by dsimp [c]; simp
    have hinit : ∑ i : Fin (2 * m), c i.castSucc = (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) := by
      have h1 : ∀ i : Fin (2 * m), c i.castSucc = ((2 * i.val + 1 : ℕ) : ℝ) / (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) := fun i => by
        dsimp [c]; rw [ite_eq_left i.isLt]
      simp_rw [h1, ← Finset.sum_div]
      have hodd : ∑ i : Fin (2 * m), (2 * i.val + 1) = (2 * m) * (2 * m) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 * i + 1) (2 * m)]
        have hind : ∀ t : ℕ, ∑ i ∈ Finset.range t, (2 * i + 1) = t * t := fun t => by
          induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ, ih]; ring
        exact hind (2 * m)
      have hcast : ∑ i : Fin (2 * m), ((2 * i.val + 1 : ℕ) : ℝ) = ((2 * m * (2 * m) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hodd
      rw [hcast]; push_cast; field_simp [hm_ne, h2m1_ne]
    rw [hlast, hinit]; field_simp [hm_ne, h2m1_ne]
  have hRk : R * k < L := by
    have h1 : R = q := by dsimp [R]; omega
    rw [h1, mul_comm]; omega
  obtain ⟨Q, hQnn, hQrow, hQeval⟩ := circulant_masterQ_evalZ hq hk hL R off c (by dsimp [R, off]; omega) hRk hcnn hcsum
  refine ⟨Q, hQnn, hQrow, fun i j => ?_⟩
  rw [hQeval i j, hQeval j i, homega_val i j, homega_val j i]
  set cExt : ℤ → ℝ := fun z => if h : 0 ≤ z ∧ z < (R : ℤ) then c ⟨z.toNat, by omega⟩ else 0
  have hcExt_lt : ∀ z : ℤ, 0 ≤ z → z < (2 * m : ℤ) →
      cExt z = (2 * (z : ℝ) + 1) / (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) := fun z hlo hhi => by
    dsimp only [cExt]; rw [dite_eq_left ⟨hlo, by dsimp [R]; omega⟩]; dsimp only [c]
    rw [ite_eq_left (by omega)]
    have : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlo
    push_cast; rw [this]
  have hcExt_top : cExt (2 * m : ℤ) = (2 * (m : ℝ)) / (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by
    dsimp only [cExt]; rw [dite_eq_left (by dsimp [R]; omega)]; dsimp only [c]
    rw [ite_eq_right (by omega)]
    apply mul_right_cancel₀ hdenO_ne
    rw [div_mul_cancel₀ _ hdenO_ne]
    have : (1 / (2 * (m : ℝ) + 1)) * (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) = 2 * (m : ℝ) := by
      field_simp [h2m1_ne]
    exact this
  have hcExt_out : ∀ z : ℤ, (z < 0 ∨ (R : ℤ) ≤ z) → cExt z = 0 := fun z hz => by
    dsimp only [cExt]; rw [dite_eq_right (by omega)]
  have hRoff : R - off = m + 1 := by dsimp [R, off]; omega
  have hq1 : (q + 1) / 2 = m + 1 := by dsimp [m]; omega
  have hq2 : q / 2 = m := rfl
  have hm1_Z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  have hoff_Z : (off : ℤ) = (m : ℤ) := rfl
  have hR_Z : (R : ℤ) = 2 * (m : ℤ) + 1 := by dsimp only [R]; push_cast; rfl
  -- Helper: for ANY `1 ≤ d ≤ (m + 1) * k`, check `Wval(d) + (if d ≤ m * k then Wval(-d) else 0) = if d ≤ m * k then 2 else 1`!
  have hsym_pair : ∀ d : ℕ, 1 ≤ d → d ≤ (m + 1) * k →
      ((if (k : ℤ) ∣ (d : ℤ) then cExt ((off : ℤ) + (d : ℤ) / (k : ℤ)) else 0) +
        (q : ℝ) * cExt ((off : ℤ) + ((d : ℤ) - 1) / (k : ℤ))) +
      (if d ≤ off * k then
        (if (k : ℤ) ∣ -(d : ℤ) then cExt ((off : ℤ) + -(d : ℤ) / (k : ℤ)) else 0) +
        (q : ℝ) * cExt ((off : ℤ) + (-(d : ℤ) - 1) / (k : ℤ))
      else 0) = if d ≤ m * k then 2 else 1 := by
    intro d hd1 hdm1
    have hk_posZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    let p := (d - 1) / k
    have hp_le : p ≤ m := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.succ_eq_add_one, mul_comm]; omega))
    have hp0_Z : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
    have hdm_n : d - 1 = k * p + (d - 1) % k := (Nat.div_add_mod (d - 1) k).symm
    have hrem_lt : (d - 1) % k < k := Nat.mod_lt _ hk
    have hdm_Z : (d : ℤ) - 1 = (k : ℤ) * (p : ℤ) + (((d - 1) % k : ℕ) : ℤ) := by
      have h1 : ((d - 1 : ℕ) : ℤ) = ((k * p + (d - 1) % k : ℕ) : ℤ) := by exact_mod_cast hdm_n
      rw [Nat.cast_sub hd1, Nat.cast_one, Nat.cast_add, Nat.cast_mul] at h1; exact h1
    have hdiv_pos : ((d : ℤ) - 1) / (k : ℤ) = (p : ℤ) := by
      rw [hdm_Z, Int.mul_add_ediv_left _ _ (ne_of_gt hk_posZ),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hrem_lt), add_zero]
    by_cases hdm : d ≤ m * k
    · rw [ite_eq_left hdm, ite_eq_left hdm]
      have hp_lt : p < m := Nat.div_lt_of_lt_mul (by have : k * m = m * k := mul_comm _ _; omega)
      have hp_lt_Z : (p : ℤ) < (m : ℤ) := by exact_mod_cast hp_lt
      by_cases hdk : (k : ℤ) ∣ (d : ℤ)
      · have hdk_neg : (k : ℤ) ∣ -(d : ℤ) := dvd_neg.mpr hdk
        have hd_eq : d = (p + 1) * k := by
          obtain ⟨t, ht⟩ := Int.ofNat_dvd.mp hdk
          have ht_eq : t = p + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : k * t ≤ k * p := Nat.mul_le_mul_left k (by omega); omega
            · have h1 : k * (p + 2) ≤ k * t := Nat.mul_le_mul_left k (by omega)
              have h2 : k * (p + 2) = k * p + k + k := by ring
              omega
          rw [ht, ht_eq, mul_comm]
        have hq_pos : (d : ℤ) / (k : ℤ) = (p : ℤ) + 1 := by
          have : (d : ℤ) = (k : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast (by rw [hd_eq, mul_comm])
          rw [this, Int.mul_ediv_cancel_left _ (ne_of_gt hk_posZ)]
        have hq_neg : -(d : ℤ) / (k : ℤ) = -((p : ℤ) + 1) := by
          have : -(d : ℤ) = (k : ℤ) * (-((p : ℤ) + 1)) := by
            have : (d : ℤ) = (k : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast (by rw [hd_eq, mul_comm])
            linarith
          rw [this, Int.mul_ediv_cancel_left _ (ne_of_gt hk_posZ)]
        have hq_neg2 : (-(d : ℤ) - 1) / (k : ℤ) = -((p : ℤ) + 2) := by
          have : -(d : ℤ) - 1 = (k : ℤ) * (-((p : ℤ) + 2)) + ((k : ℤ) - 1) := by
            have : (d : ℤ) = (k : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast (by rw [hd_eq, mul_comm])
            linarith
          rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hk_posZ),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        rw [ite_eq_left hdk, ite_eq_left hdk_neg, hq_pos, hdiv_pos, hq_neg, hq_neg2]
        by_cases hpm : p + 1 = m
        · -- `d = m * k`: `off + p + 1 = 2m`, `off - (p + 1) = 0`, `off + p = 2m - 1`, `off - (p + 2) = -1`!
          have hpm_Z : (p : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hpm
          have h1 : (off : ℤ) + ((p : ℤ) + 1) = (2 * m : ℤ) := by linarith [hoff_Z, hpm_Z]
          have h2 : (off : ℤ) + -((p : ℤ) + 1) = 0 := by linarith [hoff_Z, hpm_Z]
          have h3 : (off : ℤ) + (p : ℤ) = (2 * m : ℤ) - 1 := by linarith [hoff_Z, hpm_Z]
          have h4 : (off : ℤ) + -((p : ℤ) + 2) = -1 := by linarith [hoff_Z, hpm_Z]
          rw [h1, h2, h3, h4, hcExt_top, hcExt_lt 0 le_rfl (by linarith [hm1_Z]),
              hcExt_lt ((2 * m : ℤ) - 1) (by linarith [hm1_Z]) (by linarith [hm1_Z]),
              hcExt_out (-1) (Or.inl (by norm_num))]
          push_cast; rw [hqR]; field_simp [hm_ne, h2m1_ne]; ring
        · -- `1 ≤ p + 1 < m`: all 4 indices in `[0, 2m - 1]`!
          have hp1_le_Z : (p : ℤ) + 2 ≤ (m : ℤ) := by
            have : p + 2 ≤ m := by omega
            exact_mod_cast this
          rw [hcExt_lt ((off : ℤ) + ((p : ℤ) + 1)) (by linarith [hoff_Z, hm1_Z, hp0_Z]) (by linarith [hoff_Z, hp1_le_Z]),
              hcExt_lt ((off : ℤ) + (p : ℤ)) (by linarith [hoff_Z, hm1_Z, hp0_Z]) (by linarith [hoff_Z, hp1_le_Z]),
              hcExt_lt ((off : ℤ) + -((p : ℤ) + 1)) (by linarith [hoff_Z, hp1_le_Z]) (by linarith [hoff_Z, hm1_Z, hp0_Z]),
              hcExt_lt ((off : ℤ) + -((p : ℤ) + 2)) (by linarith [hoff_Z, hp1_le_Z]) (by linarith [hoff_Z, hm1_Z, hp0_Z])]
          push_cast; dsimp only [off]; rw [hqR]; field_simp [hm_ne, h2m1_ne]; ring
      · -- Non-multiple `d = k * p + r` (`0 ≤ p < m`, `1 ≤ r < k`)
        have hdk_neg : ¬((k : ℤ) ∣ -(d : ℤ)) := fun h => hdk (dvd_neg.mp h)
        have hq_neg2 : (-(d : ℤ) - 1) / (k : ℤ) = -((p : ℤ) + 1) := by
          have hrem_ne : (d - 1) % k ≠ k - 1 := fun h => hdk ⟨(p : ℤ) + 1, by
            have hk1 : k * (p + 1) = k * p + k := by ring
            have hd_eq : d = k * (p + 1) := by omega
            exact_mod_cast hd_eq⟩
          have h1 : -(d : ℤ) - 1 = (k : ℤ) * (-((p : ℤ) + 1)) + ((k : ℤ) - (((d - 1) % k : ℕ) : ℤ) - 2) := by
            linarith [hdm_Z]
          rw [h1, Int.mul_add_ediv_left _ _ (ne_of_gt hk_posZ),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        have hp_le_Z : (p : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hp_lt
        rw [ite_eq_right hdk, ite_eq_right hdk_neg, hdiv_pos, hq_neg2]
        rw [hcExt_lt ((off : ℤ) + (p : ℤ)) (by linarith [hoff_Z, hm1_Z, hp0_Z]) (by linarith [hoff_Z, hp_le_Z]),
            hcExt_lt ((off : ℤ) + -((p : ℤ) + 1)) (by linarith [hoff_Z, hp_le_Z]) (by linarith [hoff_Z, hm1_Z, hp0_Z])]
        push_cast; dsimp only [off]; rw [hqR]; field_simp [hm_ne, h2m1_ne]; ring
    · -- Top band `m * k < d ≤ (m + 1) * k` (`p = m`): `Wval(d) = q * cExt(2m) = 1`!
      rw [ite_eq_right hdm, ite_eq_right hdm, add_zero, hdiv_pos]
      have hp_eq : p = m := by
        by_contra hne
        have hple : p + 1 ≤ m := by omega
        have h1 : k * (p + 1) ≤ k * m := Nat.mul_le_mul_left k hple
        have h2 : k * (p + 1) = k * p + k := by ring
        rw [mul_comm k m] at h1; omega
      have h1 : (off : ℤ) + (p : ℤ) = (2 * m : ℤ) := by
        have hp_Z : (p : ℤ) = (m : ℤ) := by exact_mod_cast hp_eq
        linarith [hoff_Z]
      rw [h1, hcExt_top]
      have hS1_0 : (if (k : ℤ) ∣ (d : ℤ) then cExt ((off : ℤ) + (d : ℤ) / (k : ℤ)) else 0) = 0 := by
        split_ifs with hdk
        · apply hcExt_out; right
          have hdiv_ge : (m : ℤ) + 1 ≤ (d : ℤ) / (k : ℤ) := by
            obtain ⟨t, ht⟩ := Int.ofNat_dvd.mp hdk
            have htm : m + 1 ≤ t := by
              by_contra hlt
              have : k * t ≤ k * m := Nat.mul_le_mul_left k (by omega)
              rw [mul_comm k m] at this; omega
            have htZ : (d : ℤ) = (k : ℤ) * (t : ℤ) := by exact_mod_cast ht
            rw [htZ, Int.mul_ediv_cancel_left _ (ne_of_gt hk_posZ)]; exact_mod_cast htm
          linarith [hoff_Z, hR_Z]
        · rfl
      rw [hS1_0, zero_add, hqR]; field_simp [hm_ne, h2m1_ne]
  -- Now evaluate `i = j` vs `i ≠ j`!
  by_cases hij : i = j
  · subst hij
    have hd0 : circDelta i i = 0 := (hδ_zero i i).mpr rfl
    rw [hd0, ite_eq_left (by omega), ite_eq_left (Or.inl (by omega))]
    have hdiv0 : (k : ℤ) ∣ (0 : ℤ) := dvd_zero _
    have h0k : (0 : ℤ) / (k : ℤ) = 0 := Int.zero_ediv _
    have hm1k : ((0 : ℤ) - 1) / (k : ℤ) = -1 := by
      have : (0 : ℤ) - 1 = (k : ℤ) * (-1) + ((k : ℤ) - 1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (by exact_mod_cast Nat.ne_of_gt hk),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    simp only [Nat.cast_zero, hdiv0, ↓reduceIte, h0k, add_zero, hm1k]
    rw [hcExt_lt (off : ℤ) (by linarith [hoff_Z, hm1_Z]) (by linarith [hoff_Z, hm1_Z]),
        hcExt_lt ((off : ℤ) + -1) (by linarith [hoff_Z, hm1_Z]) (by linarith [hoff_Z, hm1_Z])]
    push_cast; dsimp only [off]; rw [hqR]; field_simp [hm_ne, h2m1_ne]; ring
  · have hsym := hδ_symm i j hij
    have hd1_pos : 1 ≤ circDelta i j := by have : circDelta i j ≠ 0 := fun h => hij ((hδ_zero i j).mp h); omega
    have hd2_pos : 1 ≤ circDelta j i := by have : circDelta j i ≠ 0 := fun h => hij ((hδ_zero j i).mp h).symm; omega
    have hno_both : ¬(circDelta i j ≤ (m + 1) * k ∧ circDelta j i ≤ m * k) := by
      intro ⟨h1, h2⟩; have : (m + 1) * k + m * k = k * q := by rw [hq_eq]; ring
      omega
    have hno_both' : ¬(circDelta j i ≤ (m + 1) * k ∧ circDelta i j ≤ m * k) := by
      intro ⟨h1, h2⟩; have : (m + 1) * k + m * k = k * q := by rw [hq_eq]; ring
      omega
    by_cases h1 : circDelta i j ≤ (m + 1) * k
    · have h2_m : ¬(circDelta j i ≤ m * k) := fun h => hno_both ⟨h1, h⟩
      by_cases h2 : circDelta j i ≤ (m + 1) * k
      · -- BOTH `circDelta i j` and `circDelta j i` lie in `(m * k, (m + 1) * k]`!
        have h1_notm : ¬(circDelta i j ≤ m * k) := fun h => hno_both' ⟨h2, h⟩
        rw [hRoff, hq1, hq2, ite_eq_left h1, ite_eq_left h2, ite_eq_left (Or.inl h1), ite_eq_left (Or.inl h2)]
        have hW1 := hsym_pair (circDelta i j) hd1_pos h1; dsimp only [off] at hW1 ⊢; rw [ite_eq_right h1_notm, ite_eq_right h1_notm, add_zero] at hW1
        have hW2 := hsym_pair (circDelta j i) hd2_pos h2; dsimp only [off] at hW2 ⊢; rw [ite_eq_right h2_m, ite_eq_right h2_m, add_zero] at hW2
        linarith
      · -- `circDelta i j ≤ (m + 1) * k` and `circDelta j i > (m + 1) * k`!
        rw [hRoff, hq1, hq2, ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
        have heq_sub : L - circDelta j i = circDelta i j := by omega
        have hcond : (L - off * k ≤ circDelta j i) ↔ (circDelta i j ≤ off * k) := by omega
        rw [if_congr hcond (by rw [heq_sub]) rfl]
        have hsym_eq := hsym_pair (circDelta i j) hd1_pos h1
        dsimp only [off] at hsym_eq ⊢
        by_cases h1m : circDelta i j ≤ m * k
        · rw [ite_eq_left h1m] at hsym_eq ⊢; rw [ite_eq_left h1m] at hsym_eq; rw [ite_eq_left (Or.inr ⟨Ne.symm hij, h1m⟩)]; linarith
        · rw [ite_eq_right h1m] at hsym_eq ⊢; rw [ite_eq_right h1m] at hsym_eq
          have hnot : ¬(circDelta j i ≤ (m + 1) * k ∨ j ≠ i ∧ circDelta i j ≤ m * k) := by
            rintro (h | ⟨_, h⟩); exact h2 h; exact h1m h
          rw [ite_eq_right hnot]; linarith
    · by_cases h2 : circDelta j i ≤ (m + 1) * k
      · rw [hRoff, hq1, hq2, ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inl h2)]
        have heq_sub : L - circDelta i j = circDelta j i := by omega
        have hcond : (L - off * k ≤ circDelta i j) ↔ (circDelta j i ≤ off * k) := by omega
        rw [if_congr hcond (by rw [heq_sub]) rfl, add_comm]
        have hsym_eq := hsym_pair (circDelta j i) hd2_pos h2
        dsimp only [off] at hsym_eq ⊢
        by_cases h2m : circDelta j i ≤ m * k
        · rw [ite_eq_left h2m] at hsym_eq ⊢; rw [ite_eq_left h2m] at hsym_eq; rw [ite_eq_left (Or.inr ⟨hij, h2m⟩)]; linarith
        · rw [ite_eq_right h2m] at hsym_eq ⊢; rw [ite_eq_right h2m] at hsym_eq
          have hnot : ¬(circDelta i j ≤ (m + 1) * k ∨ i ≠ j ∧ circDelta j i ≤ m * k) := by
            rintro (h | ⟨_, h⟩); exact h1 h; exact h2m h
          rw [ite_eq_right hnot]; linarith
      · have hoff_le_mk : off * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by dsimp [off]; omega)
        have hn1 : ¬(L - off * k ≤ circDelta i j) := by omega
        have hn2 : ¬(L - off * k ≤ circDelta j i) := by omega
        have h1m : ¬(circDelta i j ≤ m * k) := by
          have : m * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega); omega
        have h2m : ¬(circDelta j i ≤ m * k) := by
          have : m * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega); omega
        rw [hRoff, hq1, hq2, ite_eq_right h1, ite_eq_right hn1, ite_eq_right h2, ite_eq_right hn2,
            ite_eq_right (by rintro (h | ⟨_, h⟩); exact h1 h; exact h2m h),
            ite_eq_right (by rintro (h | ⟨_, h⟩); exact h2 h; exact h1m h)]

/-- **Unified All-`q`, All-`k`, All-`L ≥ k*q + 1` Linear-Ramp `MASTER-Q` Theorem (`V75` Thm 2(c)):**
    For EVERY `q ≥ 2` (BOTH even AND odd!), EVERY `k ≥ 1`, and EVERY `L ≥ k * q + 1`, letting
    `H := C_L^{1..k}`, there exists an explicit linear-ramp row-stochastic circulant matrix `Q`
    satisfying **EXACT ENTRYWISE SYMMETRIC EQUALITY**
    `Sym(Q (I + q A(H))) = Sym(Ω_q^{twin}(H))`,
    closing `UNIF-TWIN-q` AND `q * δ⁺(G) + 1 ≤ N` on **EVERY** unequal block blowup
    `G = C_L^{1..k}[F_0, ..., F_{L-1}]` with `s_r ≥ 1` and `q * δ⁺(F_r) + 1 ≤ s_r`! -/
theorem linearRamp_masterQ_shiftedHole_cyclicBlowup_allQ {q k L : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : k * q + 1 ≤ L) :
    let H := circulantDigraph L k (by nlinarith)
    (∃ Q : Matrix (Fin L) (Fin L) ℝ,
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin L, Q i j = 1) ∧
      ∀ i j : Fin L,
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) j i =
        omegaTwin H q i j + omegaTwin H q j i) ∧
    (∀ (s : Fin L → ℕ), (∀ i, 1 ≤ s i) →
      ∀ (F : ∀ i : Fin L, OrientedDigraph (s i)),
      (∀ i : Fin L, ∃ a : Fin (s i), q * ((F i).outNbrs a).card + 1 ≤ s i) →
      let G := blockBlowupDigraph H s F
      let N := Fintype.card (Σ i : Fin L, Fin (s i))
      ∀ d : ℕ, (∀ u : Fin N, d ≤ (G.outNbrs u).card) →
        (((q * d + 1) * N : ℕ) : ℝ) ≤ ∑ u : Fin N, ∑ v : Fin N, omegaTwin G q u v ∧
        q * d + 1 ≤ N) := by
  intro H
  have hL_pos : 0 < L := by nlinarith
  have hHmin : ∀ i : Fin L, (H.outNbrs i).Nonempty := fun i => by
    have hc := (circulantDigraph_props hq (by nlinarith : q * k < L)).2 i
    exact Finset.card_pos.mp (by rw [hc]; omega)
  have hQ_exists : ∃ Q : Matrix (Fin L) (Fin L) ℝ,
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin L, Q i j = 1) ∧
      ∀ i j : Fin L,
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) j i =
        omegaTwin H q i j + omegaTwin H q j i := by
    by_cases hpar : q % 2 = 0
    · exact linearRamp_masterQ_even hq hk hL hpar
    · exact linearRamp_masterQ_odd hq hk hL hpar
  obtain ⟨Q, hQnn, hQrow, hQeq⟩ := hQ_exists
  refine ⟨⟨Q, hQnn, hQrow, hQeq⟩, ?_⟩
  exact (masterQ_domination_implies_circUnif_and_blowup hq H Q hQnn hQrow (fun i j => (hQeq i j).le)).2 hL_pos hHmin

/-- **All-`q`, All-`k` Tight Sawtooth `L = k*q + 1` Exact All-Ones Collapse (`V75` Thm 2(a)):**
    At `L = k * q + 1`, EVERY cyclic-block blowup `G = C_{kq+1}^{1..k}[F_0, ..., F_{kq}]`
    satisfies `omegaTwin G q u v = 1` IDENTICALLY on EVERY pair `(u, v)` (`Ω_q^{twin}(G) = J_N`)! -/
theorem tightSawtooth_omegaTwin_eq_allOnes_and_closure {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (s : Fin (k * q + 1) → ℕ) (hs : ∀ i, 1 ≤ s i)
    (F : ∀ i : Fin (k * q + 1), OrientedDigraph (s i))
    (hFvalid : ∀ i : Fin (k * q + 1), ∃ a : Fin (s i), q * ((F i).outNbrs a).card + 1 ≤ s i) :
    let H := circulantDigraph (k * q + 1) k (by nlinarith)
    let G := blockBlowupDigraph H s F
    let N := Fintype.card (Σ i : Fin (k * q + 1), Fin (s i))
    (∀ u v : Fin N, omegaTwin G q u v = 1) ∧
    (∀ d : ℕ, (∀ u : Fin N, d ≤ (G.outNbrs u).card) → q * d + 1 ≤ N) := by
  intro H G N
  have hL : k * q + 1 ≤ k * q + 1 := le_rfl
  have hHmin : ∀ i : Fin (k * q + 1), (H.outNbrs i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [(circulantDigraph_props hq (by nlinarith : q * k < k * q + 1)).2 i]; omega)
  have hB := omegaTwin_blockBlowup_exact hq H hHmin s hs F
  have hall_H : ∀ i j : Fin (k * q + 1), omegaTwin H q i j = 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; dsimp [omegaTwin, Matrix.of_apply]; simp
    · let L := k * q + 1
      have hL_pos : 0 < L := by positivity
      set d1 := (j.val + L - i.val) % L
      set d2 := (i.val + L - j.val) % L
      have hd1_lt : d1 < L := Nat.mod_lt _ hL_pos
      have hd2_lt : d2 < L := Nat.mod_lt _ hL_pos
      have hsum : d1 + d2 = L := by
        have hi := i.isLt; have hj := j.isLt
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hlt : i.val < j.val
        · have h1 : d1 = j.val - i.val := by
            dsimp [d1]; rw [show j.val + L - i.val = (j.val - i.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : d2 = L - (j.val - i.val) := by
            dsimp [d2]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          omega
        · have h1 : d1 = L - (i.val - j.val) := by
            dsimp [d1]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : d2 = i.val - j.val := by
            dsimp [d2]; rw [show i.val + L - j.val = (i.val - j.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hbuild : ∀ (r : ℕ) (a : Fin L) (d : ℕ), 1 ≤ d → d ≤ r * k →
          H.cumBall r a ⟨(a.val + d) % L, Nat.mod_lt _ hL_pos⟩ = true := by
        intro r; induction r with
        | zero => intro _ _ hd1 hd2; simp at hd2; omega
        | succ r' ih =>
            intro a d hd1 hd2
            by_cases hdk : d ≤ k
            · exact cumBall_mpr' ⟨1, le_rfl, by omega, ⟨(a.val + d) % L, Nat.mod_lt _ hL_pos⟩,
                decide_eq_true_eq.mpr ⟨d, hd1, hdk, rfl⟩, rfl⟩
            · let z : Fin L := ⟨(a.val + k) % L, Nat.mod_lt _ hL_pos⟩
              have haz : H.adj a z = true := decide_eq_true_eq.mpr ⟨k, hk, le_rfl, rfl⟩
              obtain ⟨t, ht1, ht2, hw⟩ := cumBall_mp' (ih z (d - k) (by omega) (by have : (r' + 1) * k = r' * k + k := (by ring); omega))
              have hfin : (⟨(z.val + (d - k)) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
                  ⟨(a.val + d) % L, Nat.mod_lt _ hL_pos⟩ := by
                apply Fin.ext; dsimp only [z]
                rw [Nat.mod_add_mod, show a.val + k + (d - k) = a.val + d by omega]
              exact cumBall_mpr' ⟨t + 1, by omega, by omega, z, haz, hfin ▸ hw⟩
      have hd1_pos : 1 ≤ d1 := by
        by_contra h0; push Not at h0
        have : (j.val + L - i.val) % L = 0 := by omega
        have hi := i.isLt; have hj := j.isLt
        by_cases hlt : i.val ≤ j.val
        · rw [show j.val + L - i.val = (j.val - i.val) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at this
          exact hij (Fin.ext (by omega))
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have hd2_pos : 1 ≤ d2 := by omega
      have hcov : d1 ≤ ((q + 1) / 2) * k ∨ d2 ≤ (q / 2) * k := by
        have hqsp : (q + 1) / 2 + q / 2 = q := by omega
        have hmul : ((q + 1) / 2) * k + (q / 2) * k = k * q := by
          rw [← Nat.add_mul, hqsp, mul_comm]
        omega
      dsimp only [omegaTwin, Matrix.of_apply]
      rcases hcov with h1 | h2
      · have hcb := hbuild ((q + 1) / 2) i d1 hd1_pos h1
        have hfin : (⟨(i.val + d1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = j := by
          apply Fin.ext; dsimp only [d1]; have hi := i.isLt; have hj := j.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + (j.val + L - i.val) = j.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        rw [hfin] at hcb; exact ite_eq_left (Or.inr (Or.inl hcb))
      · have hcb := hbuild (q / 2) j d2 hd2_pos h2
        have hfin : (⟨(j.val + d2) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = i := by
          apply Fin.ext; dsimp only [d2]; have hi := i.isLt; have hj := j.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.val + (i.val + L - j.val) = i.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        rw [hfin] at hcb; exact ite_eq_left (Or.inr (Or.inr (Or.inl hcb)))
  refine ⟨fun u v => (hB.1 u v).trans (hall_H _ _), fun d hdeg => ?_⟩
  exact ((linearRamp_masterQ_shiftedHole_cyclicBlowup_allQ hq hk hL).2 s hs F hFvalid d hdeg).2


/-! ==========================================================================
    Part 3 — General-`δ⁺` Exact Twin–Codegree–TT–Variance Cancellation Laws
             & `CLIQUE-TWIN-LB` (`V75` Thm 4)
    ========================================================================== -/

/-- **General-`δ⁺` Exact Twin–Codegree–TT–Variance Cancellation Laws (`V75` Thm 4(a)–(b)):**
    For EVERY finite nonempty `d`-out-regular `QFree(q)` digraph `D` (`d ≥ 1`, arbitrarily non-Eulerian!),
    let:
    - `sumVar := ∑ w : Fin n, (((D.inNbrs w).card : ℝ) - (d : ℝ)) ^ 2` (`= n * Var(d⁻)`),
    - `T3 := ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ)` (number of transitive triangles),
    - `lamOut ≥ max_{u ≠ v} |O(u) ∩ O(v)|` and `lamIn ≥ max_{u ≠ v} |I(u) ∩ I(v)|` (`lamOut, lamIn > 0`).
    Then:
    1. **Universal High-Variance & Low-Codegree Closures (ALL `q ≥ 2`, ALL `d ≥ 1`):**
       - `(n * d * (d - 1) + sumVar) ≤ lamOut * (∑ u, ∑ v, omegaTwin D q u v - n)`
       - `n * d * (d - 1) ≤ lamIn * (∑ u, ∑ v, omegaTwin D q u v - n)`
       - Corollaries: `sumVar ≥ n * ((q - 1) * d^2 + d)` OR `q * lamOut ≤ d - 1` OR `q * lamIn ≤ d - 1`
         ⇒ `UNIF-TWIN-q` AND `q * d + 1 ≤ n`!
    2. **Exact `q = 4` Twin–TT–Codegree–Variance Cancellation Laws (ALL `d ≥ 1`):**
       - `n * d * (d - 1) + sumVar - 2 * T3 ≤ lamOut * (∑ u, ∑ v, omegaTwin D 4 u v - n * (2 * d + 1))`
       - `n * d * (d - 1) - 2 * T3 ≤ lamIn * (∑ u, ∑ v, omegaTwin D 4 u v - n * (2 * d + 1))`
       - Corollaries: `2 * lamOut * n * d ≤ n * d * (d - 1) - 2 * T3 + sumVar` OR
         `2 * lamIn * n * d ≤ n * d * (d - 1) - 2 * T3` ⇒ `UNIF-TWIN-4` AND `4 * d + 1 ≤ n`! -/
theorem omegaTwin_variance_codegree_tt_cancellation_laws {n d q : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d)
    (lamOut lamIn : ℝ) (hlo_pos : 0 < lamOut) (hli_pos : 0 < lamIn)
    (hlo : ∀ u v : Fin n, u ≠ v → ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) ≤ lamOut)
    (hli : ∀ u v : Fin n, u ≠ v → ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) ≤ lamIn) :
    let sumVar : ℝ := ∑ w : Fin n, (((D.inNbrs w).card : ℝ) - (d : ℝ)) ^ 2
    let T3 : ℝ := ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ)
    let omSum : ℝ := ∑ u : Fin n, ∑ v : Fin n, omegaTwin D q u v
    -- (1) Universal all-`q` variance & codegree laws `(4.1)`
    (((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar ≤ lamOut * (omSum - (n : ℝ))) ∧
     ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) ≤ lamIn * (omSum - (n : ℝ))) ∧
     (((n : ℝ) * (((q : ℝ) - 1) * (d : ℝ) ^ 2 + (d : ℝ)) ≤ sumVar ∨
       (q : ℝ) * lamOut ≤ (d : ℝ) - 1 ∨ (q : ℝ) * lamIn ≤ (d : ℝ) - 1) →
       (((q * d + 1) * n : ℕ) : ℝ) ≤ omSum ∧ q * d + 1 ≤ n)) ∧
    -- (2) Exact `q = 4` TT-cancellation laws `(4.2)`
    (q = 4 →
      ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar - 2 * T3 ≤ lamOut * (omSum - (n : ℝ) * (2 * (d : ℝ) + 1))) ∧
      ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3 ≤ lamIn * (omSum - (n : ℝ) * (2 * (d : ℝ) + 1))) ∧
      ((2 * lamOut * (n : ℝ) * (d : ℝ) ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3 + sumVar ∨
        2 * lamIn * (n : ℝ) * (d : ℝ) ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3) →
        (((4 * d + 1) * n : ℕ) : ℝ) ≤ omSum ∧ 4 * d + 1 ≤ n)) := by
  intro sumVar T3 omSum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Double-count `∑_w d⁻(w) = n * d`!
  have hsum_in : ∑ w : Fin n, ((D.inNbrs w).card : ℝ) = (n : ℝ) * (d : ℝ) := by
    have h1 : ∀ w : Fin n, ((D.inNbrs w).card : ℝ) = ∑ u : Fin n, if D.adj u w = true then (1 : ℝ) else 0 := fun w => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have h2 : ∀ u : Fin n, ∑ w : Fin n, (if D.adj u w = true then (1 : ℝ) else 0) = (d : ℝ) := fun u => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hreg u
    simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Exact identity: `∑_{u ≠ v} |O(u) ∩ O(v)| = n * d * (d - 1) + sumVar`!
  have hsum_outCodeg : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar := by
    have hpt : ∀ u v : Fin n, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) =
        ∑ w : Fin n, if D.adj u w = true ∧ D.adj v w = true then (1 : ℝ) else 0 := fun u v => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [OrientedDigraph.outNbrs]
    have htot : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) =
        ∑ w : Fin n, ((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1) := by
      have h1 : ∀ u v : Fin n, (if u ≠ v then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) =
          ∑ w : Fin n, if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then (1 : ℝ) else 0 := fun u v => by
        by_cases hne : u ≠ v
        · rw [ite_eq_left hne, hpt u v]; exact Finset.sum_congr rfl fun w _ => by simp [hne]
        · simp [hne]
      simp_rw [h1]
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then (1 : ℝ) else 0)
          = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, (if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then (1 : ℝ) else 0) :=
              Finset.sum_comm
        _ = ∑ w : Fin n, ((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              have hinner : ∀ u : Fin n, ∑ v : Fin n, (if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then (1 : ℝ) else 0) =
                  if u ∈ D.inNbrs w then (((D.inNbrs w).card : ℝ) - 1) else 0 := fun u => by
                by_cases hu : u ∈ D.inNbrs w
                · rw [ite_eq_left hu]
                  have huw : D.adj u w = true := (Finset.mem_filter.mp hu).2
                  have hf : (Finset.univ.filter fun v : Fin n => u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true) =
                      (D.inNbrs w).erase u := by
                    ext v; simp [OrientedDigraph.inNbrs, huw, ne_comm]
                  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu]
                  have hpos : 1 ≤ (D.inNbrs w).card := Finset.card_pos.mpr ⟨u, hu⟩
                  rw [Nat.cast_sub hpos, Nat.cast_one]
                · rw [ite_eq_right hu]
                  have huw : ¬(D.adj u w = true) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => huw h.2.1)
              simp_rw [hinner, ← Finset.sum_filter]
              have hfilt : (Finset.univ.filter fun u : Fin n => u ∈ D.inNbrs w) = D.inNbrs w := by ext u; simp
              rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [htot]
    have hvar_exp : sumVar = (∑ w : Fin n, ((D.inNbrs w).card : ℝ) ^ 2) - (n : ℝ) * (d : ℝ) ^ 2 := by
      dsimp only [sumVar]; simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ w : Fin n, 2 * ((D.inNbrs w).card : ℝ) * (d : ℝ) = 2 * (n : ℝ) * (d : ℝ) ^ 2 := by
        have h1 : ∀ w : Fin n, 2 * ((D.inNbrs w).card : ℝ) * (d : ℝ) = (2 * (d : ℝ)) * ((D.inNbrs w).card : ℝ) := fun _ => by ring
        simp_rw [h1, ← Finset.mul_sum, hsum_in]; ring
      rw [hmid]; ring
    have hsq : ∑ w : Fin n, ((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1) =
        (∑ w : Fin n, ((D.inNbrs w).card : ℝ) ^ 2) - (n : ℝ) * (d : ℝ) := by
      have h1 : ∀ w : Fin n, ((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1) =
          ((D.inNbrs w).card : ℝ) ^ 2 - ((D.inNbrs w).card : ℝ) := fun _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, hsum_in]
    linarith
  -- Exact identity: `∑_{u ≠ v} |I(u) ∩ I(v)| = n * d * (d - 1)`!
  have hsum_inCodeg : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    have h1 : ∀ u v : Fin n, (if u ≠ v then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) =
        ∑ w : Fin n, if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then (1 : ℝ) else 0 := fun u v => by
      by_cases hne : u ≠ v
      · rw [ite_eq_left hne, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext w; simp [OrientedDigraph.inNbrs, hne]
      · simp [hne]
    simp_rw [h1]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then (1 : ℝ) else 0)
        = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, (if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ w : Fin n, (d : ℝ) * ((d : ℝ) - 1) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            have hinner : ∀ u : Fin n, ∑ v : Fin n, (if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then (1 : ℝ) else 0) =
                if u ∈ D.outNbrs w then ((d : ℝ) - 1) else 0 := fun u => by
              by_cases hu : u ∈ D.outNbrs w
              · rw [ite_eq_left hu]
                have hwu : D.adj w u = true := (Finset.mem_filter.mp hu).2
                have hf : (Finset.univ.filter fun v : Fin n => u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true) =
                    (D.outNbrs w).erase u := by ext v; simp [OrientedDigraph.outNbrs, hwu, ne_comm]
                rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one,
                  Finset.card_erase_of_mem hu, hreg w, Nat.cast_sub hd, Nat.cast_one]
              · rw [ite_eq_right hu]
                have hwu : ¬(D.adj w u = true) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hwu h.2.1)
            simp_rw [hinner, ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun u : Fin n => u ∈ D.outNbrs w) = D.outNbrs w := by ext u; simp
            rw [hfilt, Finset.sum_const, hreg w, nsmul_eq_mul]
      _ = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Helper: `omSum - n = ∑_{u ≠ v} omegaTwin D q u v`!
  have hom_offDiag : omSum - (n : ℝ) = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then omegaTwin D q u v else 0 := by
    have hdiag : ∑ u : Fin n, ∑ v : Fin n, (if u = v then omegaTwin D q u v else 0) = (n : ℝ) := by
      have h1 : ∀ u : Fin n, ∑ v : Fin n, (if u = v then omegaTwin D q u v else 0) = 1 := fun u => by
        rw [Finset.sum_eq_single u]
        · dsimp [omegaTwin, Matrix.of_apply]; simp
        · intro v _ hvu; exact ite_eq_right (Ne.symm hvu)
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsp : omSum = (∑ u : Fin n, ∑ v : Fin n, if u = v then omegaTwin D q u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then omegaTwin D q u v else 0) := by
      dsimp only [omSum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by by_cases huv : u = v <;> simp [huv]
    linarith
  have h1a : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar ≤ lamOut * (omSum - (n : ℝ)) := by
    rw [← hsum_outCodeg, hom_offDiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    by_cases hne : u ≠ v
    · rw [ite_eq_left hne, ite_eq_left hne]
      by_cases htw : hasOutTwin D u v
      · have hom1 : omegaTwin D q u v = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl htw))))
        rw [hom1, mul_one]; exact hlo u v hne
      · have h0 : (D.outNbrs u ∩ D.outNbrs v).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
          htw ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩)
        rw [h0, Nat.cast_zero]; exact mul_nonneg hlo_pos.le ((omegaTwin_bounds_rev_and_bhg_dom D).1 u v).2.1
    · rw [ite_eq_right hne, ite_eq_right hne, mul_zero]
  have h1b : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) ≤ lamIn * (omSum - (n : ℝ)) := by
    rw [← hsum_inCodeg, hom_offDiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    by_cases hne : u ≠ v
    · rw [ite_eq_left hne, ite_eq_left hne]
      by_cases htw : hasInTwin D u v
      · have hom1 : omegaTwin D q u v = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr htw))))
        rw [hom1, mul_one]; exact hli u v hne
      · have h0 : (D.inNbrs u ∩ D.inNbrs v).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
          htw ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩)
        rw [h0, Nat.cast_zero]; exact mul_nonneg hli_pos.le ((omegaTwin_bounds_rev_and_bhg_dom D).1 u v).2.1
    · rw [ite_eq_right hne, ite_eq_right hne, mul_zero]
  have hclose_from_om : (((q * d + 1) * n : ℕ) : ℝ) ≤ omSum → q * d + 1 ≤ n := fun hunif => by
    have hub : omSum ≤ ((n * n : ℕ) : ℝ) := by
      calc omSum ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ((omegaTwin_bounds_rev_and_bhg_dom D).1 u v).2.2
        _ = ((n * n : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    have hnat : (q * d + 1) * n ≤ n * n := by exact_mod_cast hunif.trans hub
    exact Nat.le_of_mul_le_mul_right hnat hn
  refine ⟨⟨h1a, h1b, fun hcond => ?_⟩, fun hq4 => ?_⟩
  · have hunif : (((q * d + 1) * n : ℕ) : ℝ) ≤ omSum := by
      push_cast
      have hlamOut_le_d : ∀ u v : Fin n, u ≠ v → ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) ≤ (d : ℝ) := fun u v _ => by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (hreg u).le
      rcases hcond with hvar | hlo_le | hli_le
      · -- Use `lamOut' := d` (`d ≥ 1`) directly!
        have h1a_d : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar ≤ (d : ℝ) * (omSum - (n : ℝ)) := by
          rw [← hsum_outCodeg, hom_offDiag, Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
          by_cases hne : u ≠ v
          · rw [ite_eq_left hne, ite_eq_left hne]
            by_cases htw : hasOutTwin D u v
            · have hom1 : omegaTwin D q u v = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl htw))))
              rw [hom1, mul_one]; exact hlamOut_le_d u v hne
            · have h0 : (D.outNbrs u ∩ D.outNbrs v).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
                htw ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩)
              rw [h0, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) ((omegaTwin_bounds_rev_and_bhg_dom D).1 u v).2.1
          · rw [ite_eq_right hne, ite_eq_right hne, mul_zero]
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        nlinarith
      · have hvar_nn : 0 ≤ sumVar := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd_gt1 : (0 : ℝ) < (d : ℝ) - 1 := by nlinarith
        have hom_nn : (0 : ℝ) ≤ omSum - (n : ℝ) := by
          rw [hom_offDiag]
          exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
            split_ifs; exact ((omegaTwin_bounds_rev_and_bhg_dom (q := q) D).1 u v).2.1; exact le_rfl
        have hmul := mul_le_mul_of_nonneg_right hlo_le hom_nn
        nlinarith
      · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd_gt1 : (0 : ℝ) < (d : ℝ) - 1 := by nlinarith
        have hom_nn : (0 : ℝ) ≤ omSum - (n : ℝ) := by
          rw [hom_offDiag]
          exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
            split_ifs; exact ((omegaTwin_bounds_rev_and_bhg_dom (q := q) D).1 u v).2.1; exact le_rfl
        have hmul := mul_le_mul_of_nonneg_right hli_le hom_nn
        nlinarith
    exact ⟨hunif, hclose_from_om hunif⟩
  · -- Part (2): Exact `q = 4` TT-cancellation laws `(4.2)`!
    subst hq4
    -- `omSum - n * (2 * d + 1) = ∑_{u ≠ v, ¬adj u v, ¬adj v u} omegaTwin D 4 u v`!
    have hom_nonAdj : omSum - (n : ℝ) * (2 * (d : ℝ) + 1) =
        ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then omegaTwin D 4 u v else 0 := by
      have hadj_sum : ∑ u : Fin n, ∑ v : Fin n,
          (if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then omegaTwin D 4 u v else 0) =
          2 * (n : ℝ) * (d : ℝ) := by
        have hpt : ∀ u v : Fin n, (if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then omegaTwin D 4 u v else 0) =
            (if D.adj u v = true then (1 : ℝ) else 0) + (if D.adj v u = true then 1 else 0) := fun u v => by
          by_cases huv : D.adj u v = true
          · have hne : u ≠ v := fun h => by subst h; rw [D.irrefl] at huv; cases huv
            have hvu : D.adj v u = false := D.antisymm u v huv
            have hom1 : omegaTwin D 4 u v = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl (cumBall_mpr' ⟨1, le_rfl, by omega, v, huv, rfl⟩)))
            simp [hne, huv, hvu, hom1]
          · by_cases hvu : D.adj v u = true
            · have hne : u ≠ v := fun h => by subst h; rw [D.irrefl] at hvu; cases hvu
              have hom1 : omegaTwin D 4 u v = 1 := by
                dsimp [omegaTwin, Matrix.of_apply]
                exact ite_eq_left (Or.inr (Or.inr (Or.inl (cumBall_mpr' ⟨1, le_rfl, by omega, u, hvu, rfl⟩))))
              simp [hne, huv, hvu, hom1]
            · simp [huv, hvu]
        simp_rw [hpt, Finset.sum_add_distrib]
        have hA : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then (1 : ℝ) else 0) = (n : ℝ) * (d : ℝ) := by
          have hrow : ∀ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then (1 : ℝ) else 0) = (d : ℝ) := fun u => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hreg u
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hB : ∑ u : Fin n, ∑ v : Fin n, (if D.adj v u = true then (1 : ℝ) else 0) = (n : ℝ) * (d : ℝ) := by
          rw [Finset.sum_comm]; exact hA
        linarith
      have hsp : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then omegaTwin D 4 u v else 0) =
          (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then omegaTwin D 4 u v else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then omegaTwin D 4 u v else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
        cases h1 : D.adj u v <;> cases h2 : D.adj v u <;> by_cases hne : u ≠ v <;> simp [hne]
      linarith
    -- Exact identity: `∑_{u → v or v → u} |O(u) ∩ O(v)| = 2 * T3` AND `∑_{u → v or v → u} |I(u) ∩ I(v)| = 2 * T3`!
    have hT3_out : ∑ u : Fin n, ∑ v : Fin n,
        (if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) = 2 * T3 := by
      have hpt : ∀ u v : Fin n, (if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) =
          (if D.adj u v = true then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) +
          (if D.adj v u = true then ((D.outNbrs v ∩ D.outNbrs u).card : ℝ) else 0) := fun u v => by
        by_cases huv : D.adj u v = true
        · have hne : u ≠ v := fun h => by subst h; rw [D.irrefl] at huv; cases huv
          simp [hne, huv, D.antisymm u v huv]
        · by_cases hvu : D.adj v u = true
          · have hne : u ≠ v := fun h => by subst h; rw [D.irrefl] at hvu; cases hvu
            simp [hne, huv, hvu, Finset.inter_comm]
          · simp [huv, hvu]
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) = T3 := by
        dsimp only [T3]; refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter]; rfl
      have h2 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj v u = true then ((D.outNbrs v ∩ D.outNbrs u).card : ℝ) else 0) = T3 := by
        rw [Finset.sum_comm]; exact h1
      linarith
    have hT3_in : ∑ u : Fin n, ∑ v : Fin n,
        (if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) = 2 * T3 := by
      have hT3_eq_in : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) = T3 := by
        -- Both sides count ordered transitive triangles `(a, b, c)` with `a → b, b → c, a → c`!
        have hL : ∀ u v : Fin n, (if D.adj u v = true then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) =
            ∑ w : Fin n, if D.adj w u = true ∧ D.adj u v = true ∧ D.adj w v = true then (1 : ℝ) else 0 := fun u v => by
          by_cases huv : D.adj u v = true
          · rw [ite_eq_left huv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext w; simp [OrientedDigraph.inNbrs, huv]
          · rw [ite_eq_right huv]; exact (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => huv h.2.1).symm
        have hR : T3 = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            if D.adj w u = true ∧ D.adj u v = true ∧ D.adj w v = true then (1 : ℝ) else 0 := by
          dsimp only [T3]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [OrientedDigraph.outNbrs, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hwu : D.adj w u = true
          · rw [ite_eq_left hwu, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext v; simp [OrientedDigraph.outNbrs, hwu, and_comm]
          · rw [ite_eq_right hwu]; exact (Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hwu h.1).symm
        simp_rw [hL]; rw [hR]
        calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if D.adj w u = true ∧ D.adj u v = true ∧ D.adj w v = true then (1 : ℝ) else 0)
            = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, (if D.adj w u = true ∧ D.adj u v = true ∧ D.adj w v = true then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if D.adj w u = true ∧ D.adj u v = true ∧ D.adj w v = true then (1 : ℝ) else 0) :=
                Finset.sum_comm
      have hpt : ∀ u v : Fin n, (if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) =
          (if D.adj u v = true then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) +
          (if D.adj v u = true then ((D.inNbrs v ∩ D.inNbrs u).card : ℝ) else 0) := fun u v => by
        by_cases huv : D.adj u v = true
        · have hne : u ≠ v := fun h => by subst h; rw [D.irrefl] at huv; cases huv
          simp [hne, huv, D.antisymm u v huv]
        · by_cases hvu : D.adj v u = true
          · have hne : u ≠ v := fun h => by subst h; rw [D.irrefl] at hvu; cases hvu
            simp [hne, huv, hvu, Finset.inter_comm]
          · simp [huv, hvu]
      simp_rw [hpt, Finset.sum_add_distrib]
      have h2 : ∑ u : Fin n, ∑ v : Fin n, (if D.adj v u = true then ((D.inNbrs v ∩ D.inNbrs u).card : ℝ) else 0) = T3 := by
        rw [Finset.sum_comm]; exact hT3_eq_in
      linarith
    have h2a : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar - 2 * T3 ≤ lamOut * (omSum - (n : ℝ) * (2 * (d : ℝ) + 1)) := by
      have hrem : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + sumVar - 2 * T3 =
          ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0 := by
        have hsp : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) =
            (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
          cases h1 : D.adj u v <;> cases h2 : D.adj v u <;> by_cases hne : u ≠ v <;> simp [hne]
        linarith
      rw [hrem, hom_nonAdj, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
      by_cases hc : u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases htw : hasOutTwin D u v
        · have hom1 : omegaTwin D 4 u v = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl htw))))
          rw [hom1, mul_one]; exact hlo u v hc.1
        · have h0 : (D.outNbrs u ∩ D.outNbrs v).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
            htw ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩)
          rw [h0, Nat.cast_zero]; exact mul_nonneg hlo_pos.le ((omegaTwin_bounds_rev_and_bhg_dom D).1 u v).2.1
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    have h2b : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3 ≤ lamIn * (omSum - (n : ℝ) * (2 * (d : ℝ) + 1)) := by
      have hrem : (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3 =
          ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0 := by
        have hsp : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) =
            (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ (D.adj u v = true ∨ D.adj v u = true) then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
          cases h1 : D.adj u v <;> cases h2 : D.adj v u <;> by_cases hne : u ≠ v <;> simp [hne]
        linarith
      rw [hrem, hom_nonAdj, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
      by_cases hc : u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases htw : hasInTwin D u v
        · have hom1 : omegaTwin D 4 u v = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr htw))))
          rw [hom1, mul_one]; exact hli u v hc.1
        · have h0 : (D.inNbrs u ∩ D.inNbrs v).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
            htw ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩)
          rw [h0, Nat.cast_zero]; exact mul_nonneg hli_pos.le ((omegaTwin_bounds_rev_and_bhg_dom D).1 u v).2.1
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    refine ⟨h2a, h2b, fun hcond => ?_⟩
    have hunif : (((4 * d + 1) * n : ℕ) : ℝ) ≤ omSum := by
      push_cast; rcases hcond with h1 | h2 <;> nlinarith
    exact ⟨hunif, hclose_from_om hunif⟩

/-- **Exact Clique-Twin Deficit Lower Bound (`CLIQUE-TWIN-LB`, `V75` Thm 4(c)):**
    On EVERY `d`-out-regular `QFree(4)` digraph `D` and EVERY vertex `u : Fin n`,
    every `v ∈ I(u)` has `{u} ∪ O(u) ⊆ H_2(v) \ I(u)` (size `d + 1`), so the number of
    strictly new twin pairs inside `I(u)` (`v ≠ w ∈ I(u)` with `¬cumBall 2 v w ∧ ¬cumBall 2 w v`)
    satisfies:
    `|I(u)| * (|I(u)| - 1) ≤ T_new(I(u)) + 2 * ∑_{v ∈ I(u)} (|H_2(v)| - (d + 1))`! -/
theorem omegaTwin_clique_twin_deficit_lb {n d : ℕ} (D : OrientedDigraph n)
    (_hfree : ¬D.hasDirectedCycleLe 4) (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) (u : Fin n) :
    let Iu := D.inNbrs u
    let TnewIu := ∑ v ∈ Iu, ∑ w ∈ Iu,
      if v ≠ w ∧ D.cumBall 2 v w = false ∧ D.cumBall 2 w v = false then (1 : ℕ) else 0
    (∀ v ∈ Iu, d + 1 ≤ (D.kOutBall 2 v).card) ∧
    Iu.card * (Iu.card - 1) ≤ TnewIu + 2 * ∑ v ∈ Iu, ((D.kOutBall 2 v).card - (d + 1)) := by
  intro Iu TnewIu
  have hdisj_uO : Disjoint (insert u (D.outNbrs u)) Iu := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    have hxu : D.adj x u = true := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_insert.mp hx1 with rfl | hxO
    · rw [D.irrefl] at hxu; cases hxu
    · have hux : D.adj u x = true := (Finset.mem_filter.mp hxO).2
      rw [D.antisymm u x hux] at hxu; cases hxu
  have hsub_H2 : ∀ v ∈ Iu, insert u (D.outNbrs u) ⊆ D.kOutBall 2 v := fun v hv x hx => by
    have hvu : D.adj v u = true := (Finset.mem_filter.mp hv).2
    rcases Finset.mem_insert.mp hx with hxu | hxO
    · subst hxu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr' ⟨1, le_rfl, by omega, x, hvu, rfl⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr'
        ⟨2, by omega, le_rfl, u, hvu, x, (Finset.mem_filter.mp hxO).2, rfl⟩⟩
  have hcard_uO : (insert u (D.outNbrs u)).card = d + 1 := by
    have hnot : u ∉ D.outNbrs u := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    rw [Finset.card_insert_of_notMem hnot, hreg u]
  have hge_d1 : ∀ v ∈ Iu, d + 1 ≤ (D.kOutBall 2 v).card := fun v hv => by
    rw [← hcard_uO]; exact Finset.card_le_card (hsub_H2 v hv)
  have hinter_le : ∀ v ∈ Iu, (D.kOutBall 2 v ∩ Iu).card ≤ (D.kOutBall 2 v).card - (d + 1) := fun v hv => by
    have hdisj : Disjoint (insert u (D.outNbrs u)) (D.kOutBall 2 v ∩ Iu) :=
      hdisj_uO.mono_right Finset.inter_subset_right
    have hun : insert u (D.outNbrs u) ∪ (D.kOutBall 2 v ∩ Iu) ⊆ D.kOutBall 2 v :=
      Finset.union_subset (hsub_H2 v hv) Finset.inter_subset_left
    have hc := Finset.card_le_card hun
    rw [Finset.card_union_of_disjoint hdisj, hcard_uO] at hc; omega
  refine ⟨hge_d1, ?_⟩
  have htot : Iu.card * (Iu.card - 1) = ∑ v ∈ Iu, ∑ w ∈ Iu, if v ≠ w then (1 : ℕ) else 0 := by
    have h1 : ∀ v ∈ Iu, ∑ w ∈ Iu, (if v ≠ w then (1 : ℕ) else 0) = Iu.card - 1 := fun v hv => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hf : Iu.filter (fun w => v ≠ w) = Iu.erase v := by ext w; simp [and_comm, ne_comm]
      rw [hf, Finset.card_erase_of_mem hv]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hle_sum : ∑ v ∈ Iu, ∑ w ∈ Iu, (if v ≠ w then (1 : ℕ) else 0) ≤
      TnewIu + (∑ v ∈ Iu, ∑ w ∈ Iu, if D.cumBall 2 v w = true then (1 : ℕ) else 0) +
      (∑ v ∈ Iu, ∑ w ∈ Iu, if D.cumBall 2 w v = true then (1 : ℕ) else 0) := by
    dsimp only [TnewIu]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    cases h1 : D.cumBall 2 v w <;> cases h2 : D.cumBall 2 w v <;> by_cases hne : v ≠ w <;> simp [hne]
  have hsym : (∑ v ∈ Iu, ∑ w ∈ Iu, if D.cumBall 2 w v = true then (1 : ℕ) else 0) =
      ∑ v ∈ Iu, ∑ w ∈ Iu, if D.cumBall 2 v w = true then (1 : ℕ) else 0 := Finset.sum_comm
  have hball_eq : ∀ v ∈ Iu, (∑ w ∈ Iu, if D.cumBall 2 v w = true then (1 : ℕ) else 0) = (D.kOutBall 2 v ∩ Iu).card := fun v _ => by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext w; simp [OrientedDigraph.kOutBall, and_comm]
  have hsum_le : ∑ v ∈ Iu, (D.kOutBall 2 v ∩ Iu).card ≤ ∑ v ∈ Iu, ((D.kOutBall 2 v).card - (d + 1)) :=
    Finset.sum_le_sum hinter_le
  rw [htot]; rw [hsym, Finset.sum_congr rfl hball_eq] at hle_sum; omega

/-! ==========================================================================
    Part 4 — All-`δ⁺` (`d ≥ 5`) Uniform-Rayleigh Regular-Hub Closure &
             4-Line `δ⁺ = 5` Collapse (`V75` Thms 3 & 5)
    ========================================================================== -/

/-- **All-`δ⁺` (`d ≥ 5`) Uniform-Rayleigh Regular-Hub Closure of Unrestricted Non-Eulerian `CH(4)` (`V75` Thm 5):**
    Let `D` be ANY `d`-out-regular `QFree(4)` digraph (`d ≥ 5`, arbitrarily non-Eulerian, ZERO strong
    connectivity required!). Let `V_- := {v | |H_2(v)| < 2 * d}`, and suppose every `v ∈ V_-` is a
    **strongly connected regular-hub deficit vertex**: setting `r_v := 2 * d - |H_2(v)| ≥ 1`,
    - `D[O(v)]` is strongly connected and `r_v`-out-regular (`∀ w ∈ O(v), |O(w) ∩ O(v)| = r_v`), AND
    - `O(v) ⇒ N_2^+(v)` is complete (`∀ w ∈ O(v), O(w) \ O(v) = N_2^+(v)`, `|N_2^+(v)| = d - r_v`).
    Let `Hubs := V_-.image D.outNbrs`, `S_hub C := {v ∈ V_- | O(v) = C}`, and `Z_hub v := H_2(v) \ O(v)`.
    Then:
    1. **All-`d` Hub Rigidity & Pairwise Disjointness:**
       For every `v ∈ V_-` and `w ∈ O(v)`,
       `O(w) ∩ O(v) = {x ∈ O(w) | d - r_v ≤ |O(x) ∩ O(w)|}`,
       and ANY two distinct hubs `C_1 ≠ C_2 ∈ Hubs` are **pairwise vertex-disjoint**!
    2. **Unconditional All-`d` Acyclic-`Z_j` Closure (Only `QFree(2)` Averaging!):**
       If every `v ∈ V_-` has acyclic `D[Z_hub v]` (i.e. `Z_hub v` contains a sink `z*` with
       `O(z*) ∩ Z_hub v = ∅`), then `∀ v ∈ V_-, ∀ w ∈ O(v), 4 * d + r_v + 1 ≤ 2 * |H_2(w)|`,
       `C_j ∩ V_- = ∅`, AND
       `((4 * d + 1) * n : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 4 i j` AND `4 * d + 1 ≤ n`!
    3. **Extension to Arbitrary Cyclic `D[Z_j]` (Near-Extremal Window `4 * r_v + 1 ≤ d ∧ 2 * d ≤ 9 * r_v + 1`):**
       If every `v ∈ V_-` satisfies `4 * r_v + 1 ≤ d ∧ 2 * d ≤ 9 * r_v + 1`, `D[Z_hub v]` has a vertex `z*`
       with `4 * |O(z*) ∩ Z_hub v| ≤ |Z_hub v| - 1` (`CH(4)` on `D[Z_hub v]`), and every `w ∈ O(v)` has
       `r_v ≤ |(H_2(w) \ O(w)) ∩ O(v)|`, then
       `((4 * d + 1) * n : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 4 i j` AND `4 * d + 1 ≤ n`! -/
theorem omegaTwin_allDelta_regularHub_ch4_closure {n d : ℕ} (hn : 0 < n) (hd5 : 5 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card < 2 * d
    let rDef (v : Fin n) : ℕ := 2 * d - (D.kOutBall 2 v).card
    let Zset (v : Fin n) : Finset (Fin n) := D.kOutBall 2 v \ D.outNbrs v
    let Hubs : Finset (Finset (Fin n)) := Vminus.image D.outNbrs
    (∀ v ∈ Vminus,
      (∀ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card = rDef v) ∧
      (∀ w ∈ D.outNbrs v, D.outNbrs w \ D.outNbrs v = Zset v) ∧
      (∀ a ∈ D.outNbrs v, ∀ b ∈ D.outNbrs v,
        ∃ t : ℕ, ∃ p : Fin (t + 1) → Fin n, p 0 = a ∧ p (Fin.last t) = b ∧
          (∀ i, p i ∈ D.outNbrs v) ∧ (∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true))) →
    -- (1) All-`d` Hub Rigidity & Pairwise Disjointness
    ((∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v,
        D.outNbrs w ∩ D.outNbrs v =
          (D.outNbrs w).filter fun x => d - rDef v ≤ (D.outNbrs x ∩ D.outNbrs w).card) ∧
     (∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint C1 C2)) ∧
    -- (2) Unconditional All-`d` Acyclic-`Z_j` Closure
    ((∀ v ∈ Vminus, ∃ zstar ∈ Zset v, ∀ z ∈ Zset v, D.adj zstar z = false) →
      (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ∧
      4 * d + 1 ≤ n) ∧
    -- (3) Near-Extremal Cyclic-`Z_j` Closure
    ((∀ v ∈ Vminus,
        4 * rDef v + 1 ≤ d ∧ 2 * d ≤ 9 * rDef v + 1 ∧
        (∃ zstar ∈ Zset v, 4 * (D.outNbrs zstar ∩ Zset v).card + 1 ≤ (Zset v).card) ∧
        (∀ w ∈ D.outNbrs v, rDef v ≤ ((D.kOutBall 2 w \ D.outNbrs w) ∩ D.outNbrs v).card)) →
      (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ∧
      4 * d + 1 ≤ n) := by
  intro Vminus rDef Zset Hubs hRegHub
  have hO_sub_H2 : ∀ v : Fin n, D.outNbrs v ⊆ D.kOutBall 2 v := fun v u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr' ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
  have hZ_card : ∀ v ∈ Vminus, (Zset v).card = d - rDef v := fun v hv => by
    have hlt : (D.kOutBall 2 v).card < 2 * d := (Finset.mem_filter.mp hv).2
    have hsp := Finset.card_sdiff_add_card_eq_card (hO_sub_H2 v)
    rw [hreg v] at hsp; dsimp only [Zset, rDef]; omega
  have hr_ge1 : ∀ v ∈ Vminus, 1 ≤ rDef v := fun v hv => by
    have hlt : (D.kOutBall 2 v).card < 2 * d := (Finset.mem_filter.mp hv).2
    dsimp only [rDef]; omega
  have hr_le : ∀ v ∈ Vminus, 2 * rDef v + 1 ≤ d := fun v hv => by
    -- `D[O(v)]` is `QFree(2)` (oriented) and `r_v`-out-regular on `d` vertices ⇒ `2 * (d * r_v) ≤ d * (d - 1)` ⇒ `2 * r_v + 1 ≤ d`!
    have hsum : 2 * ∑ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card ≤ (D.outNbrs v).card * ((D.outNbrs v).card - 1) := by
      have hcard : ∀ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card =
          ∑ u ∈ D.outNbrs v, if D.adj w u = true then 1 else 0 := fun w _ => by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [OrientedDigraph.outNbrs, and_comm]
      rw [Finset.sum_congr rfl hcard, two_mul]
      have hsym : ∑ w ∈ D.outNbrs v, ∑ u ∈ D.outNbrs v, (if D.adj w u = true then 1 else 0) =
          ∑ w ∈ D.outNbrs v, ∑ u ∈ D.outNbrs v, (if D.adj u w = true then 1 else 0) := Finset.sum_comm
      conv_lhs => arg 2; rw [hsym]
      rw [← Finset.sum_add_distrib]
      calc ∑ w ∈ D.outNbrs v, ((∑ u ∈ D.outNbrs v, if D.adj w u = true then 1 else 0) +
              ∑ u ∈ D.outNbrs v, if D.adj u w = true then 1 else 0)
          ≤ ∑ w ∈ D.outNbrs v, ∑ u ∈ D.outNbrs v, if w ≠ u then 1 else 0 := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun u _ => ?_
              by_cases hwu : w = u
              · subst hwu; simp [D.irrefl]
              · by_cases h1 : D.adj w u = true
                · simp [hwu, h1, D.antisymm w u h1]
                · simp [hwu, h1]; split_ifs <;> omega
        _ = (D.outNbrs v).card * ((D.outNbrs v).card - 1) := by
              have h1 : ∀ w ∈ D.outNbrs v, ∑ u ∈ D.outNbrs v, (if w ≠ u then 1 else 0) = (D.outNbrs v).card - 1 := fun w hw => by
                rw [Finset.sum_boole, Nat.cast_id]
                have heq : (D.outNbrs v).filter (fun u => w ≠ u) = (D.outNbrs v).erase w := by ext u; simp [and_comm, ne_comm]
                rw [heq, Finset.card_erase_of_mem hw]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hL : ∑ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card = d * rDef v := by
      calc ∑ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card
          = ∑ _w ∈ D.outNbrs v, rDef v := Finset.sum_congr rfl fun w hw => (hRegHub v hv).1 w hw
        _ = d * rDef v := by rw [Finset.sum_const, hreg v, smul_eq_mul]
    rw [hL, hreg v] at hsum
    have hmul : d * (2 * rDef v) ≤ d * (d - 1) := by linarith
    have hle := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < d)
    omega
  -- Part (1): Hub Rigidity & Pairwise Disjointness!
  have hRigid : ∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v,
      D.outNbrs w ∩ D.outNbrs v =
        (D.outNbrs w).filter fun x => d - rDef v ≤ (D.outNbrs x ∩ D.outNbrs w).card := by
    intro v hv w hw
    have hZ_sub : ∀ u ∈ D.outNbrs v, Zset v ⊆ D.outNbrs u := fun u hu z hz => by
      rw [← (hRegHub v hv).2.1 u hu] at hz; exact (Finset.mem_sdiff.mp hz).1
    have hOw_eq : D.outNbrs w = (D.outNbrs w ∩ D.outNbrs v) ∪ Zset v := by
      rw [← (hRegHub v hv).2.1 w hw]; ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    ext x; simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hxw, hxv⟩
      refine ⟨hxw, ?_⟩
      have hsub : Zset v ⊆ D.outNbrs x ∩ D.outNbrs w :=
        Finset.subset_inter (hZ_sub x hxv) (hZ_sub w hw)
      have hc := Finset.card_le_card hsub; rw [hZ_card v hv] at hc; exact hc
    · rintro ⟨hxw, hdeg⟩
      refine ⟨hxw, ?_⟩
      by_contra hxnotv
      have hxZ : x ∈ Zset v := by rw [← (hRegHub v hv).2.1 w hw]; exact Finset.mem_sdiff.mpr ⟨hxw, hxnotv⟩
      -- Since `x ∈ Zset v`, `x` cannot point into `O(v)` (as `O(v) ⇒ Zset v` complete!) and cannot point to `x`!
      have hsub : D.outNbrs x ∩ D.outNbrs w ⊆ (Zset v).erase x := fun z hz => by
        obtain ⟨hzx, hzw⟩ := Finset.mem_inter.mp hz
        rw [hOw_eq] at hzw
        rcases Finset.mem_union.mp hzw with hzC | hzZ
        · have hzO : z ∈ D.outNbrs v := (Finset.mem_inter.mp hzC).2
          have hzx_adj : D.adj z x = true := (Finset.mem_filter.mp (hZ_sub z hzO hxZ)).2
          have hxz_adj : D.adj x z = true := (Finset.mem_filter.mp hzx).2
          rw [D.antisymm z x hzx_adj] at hxz_adj; cases hxz_adj
        · refine Finset.mem_erase.mpr ⟨(fun heq => by subst heq; have := (Finset.mem_filter.mp hzx).2; rw [D.irrefl] at this; cases this), hzZ⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxZ, hZ_card v hv] at hc
      have := hr_le v hv; omega
  have hDisjHubs : ∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint C1 C2 := by
    intro C1 hC1 C2 hC2 hne
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hC2
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => hne ?_
    have hsub_of_le : ∀ a ∈ Vminus, ∀ b ∈ Vminus, rDef a ≤ rDef b →
        ∀ u, u ∈ D.outNbrs a → u ∈ D.outNbrs b → D.outNbrs a = D.outNbrs b := fun a ha b hb hle u hua hub => by
      have hstep : ∀ x ∈ D.outNbrs a, x ∈ D.outNbrs b → ∀ y ∈ D.outNbrs a, D.adj x y = true → y ∈ D.outNbrs b := fun x hxa hxb y hya hxy => by
        have hy_mem : y ∈ D.outNbrs x ∩ D.outNbrs a := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hya⟩
        rw [hRigid a ha x hxa, Finset.mem_filter] at hy_mem
        have hy_mem2 : y ∈ (D.outNbrs x).filter fun z => d - rDef b ≤ (D.outNbrs z ∩ D.outNbrs x).card :=
          Finset.mem_filter.mpr ⟨hy_mem.1, by omega⟩
        rw [← hRigid b hb x hxb] at hy_mem2
        exact (Finset.mem_inter.mp hy_mem2).2
      have hsub : D.outNbrs a ⊆ D.outNbrs b := fun y hya => by
        obtain ⟨t, p, hp0, hpt, hpO, hpadj⟩ := (hRegHub a ha).2.2 u hua y hya
        have hwalk_in : ∀ s : ℕ, (hs : s ≤ t) → p ⟨s, by omega⟩ ∈ D.outNbrs b := fun s => by
          induction s with
          | zero => intro _; simpa [hp0] using hub
          | succ s ih =>
              intro hs
              exact hstep (p ⟨s, by omega⟩) (hpO _) (ih (by omega)) (p ⟨s + 1, by omega⟩) (hpO _) (hpadj ⟨s, by omega⟩)
        have hlast := hwalk_in t le_rfl
        change p (Fin.last t) ∈ D.outNbrs b at hlast
        rwa [hpt] at hlast
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hreg a, hreg b])
    by_cases hle : rDef v1 ≤ rDef v2
    · exact hsub_of_le v1 hv1 v2 hv2 hle w hw1 hw2
    · exact (hsub_of_le v2 hv2 v1 hv1 (by omega) w hw2 hw1).symm
  -- Core discharging engine: given `∀ v ∈ Vminus, ∀ w ∈ O(v), 2 * d < |H_2(w)|` AND a hub surplus floor
  -- `∀ v ∈ Vminus, (rDef v) * (rDef v + 1) ≤ ∑ w ∈ O(v), 2 * (|H_2(w)| - 2 * d)`, deduce `UNIF-TWIN-4` & `4*d + 1 ≤ n`!
  have hDisch : (∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v, 2 * d < (D.kOutBall 2 w).card) →
      (∀ v ∈ Vminus, (rDef v : ℝ) * ((rDef v : ℝ) + 1) ≤
        2 * ∑ w ∈ D.outNbrs v, (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ))) →
      (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ∧ 4 * d + 1 ≤ n := by
    intro hHubPos hHubSurp
    let S_hub (C : Finset (Fin n)) : Finset (Fin n) := Vminus.filter fun v => D.outNbrs v = C
    let C_all : Finset (Fin n) := Hubs.biUnion id
    have hCall_disj_Vm : Disjoint C_all Vminus := Finset.disjoint_left.mpr fun w hwC hwV => by
      obtain ⟨C, hC, hw⟩ := Finset.mem_biUnion.mp hwC
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
      have hgt := hHubPos v hv w hw
      have hlt : (D.kOutBall 2 w).card < 2 * d := (Finset.mem_filter.mp hwV).2
      omega
    -- For every `v ∈ S_hub C`, `H_2(v) = C ∪ Z_v` is disjoint from `S_hub C`, so distinct `(v, v') ∈ S_hub C × S_hub C`
    -- are STRICTLY NEW out-twin pairs (NOT in `I ∪ H_2 ∪ H_2ᵀ`)!
    have hS_no_H2 : ∀ C ∈ Hubs, ∀ v ∈ S_hub C, ∀ v' ∈ S_hub C, D.cumBall 2 v v' = false := by
      intro C hC v hv v' hv'
      rw [Bool.eq_false_iff]; intro hcb
      have hv_Vm : v ∈ Vminus := (Finset.mem_filter.mp hv).1
      have hv'_Vm : v' ∈ Vminus := (Finset.mem_filter.mp hv').1
      have hvO : D.outNbrs v = C := (Finset.mem_filter.mp hv).2
      have hv'O : D.outNbrs v' = C := (Finset.mem_filter.mp hv').2
      have hv'_H2 : v' ∈ D.kOutBall 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩
      by_cases hv'C : v' ∈ C
      · exact Finset.disjoint_left.mp hCall_disj_Vm (Finset.mem_biUnion.mpr ⟨C, hC, hv'C⟩) hv'_Vm
      · have hv'Z : v' ∈ Zset v := Finset.mem_sdiff.mpr ⟨hv'_H2, hvO.symm ▸ hv'C⟩
        -- Pick any `w ∈ C`: `w ∈ O(v)` ⇒ `w → v'` (`v' ∈ Zset v = O(w) \ O(v)`), AND `w ∈ C = O(v')` ⇒ `v' → w`! 2-cycle!
        obtain ⟨w, hwC⟩ : C.Nonempty := Finset.card_pos.mp (by rw [← hvO, hreg v]; omega)
        have hw_v' : D.adj w v' = true := by
          have hwO : w ∈ D.outNbrs v := hvO.symm ▸ hwC
          have : v' ∈ D.outNbrs w \ D.outNbrs v := (hRegHub v hv_Vm).2.1 w hwO ▸ hv'Z
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp this).1).2
        have hw_v'O : w ∈ D.outNbrs v' := hv'O.symm ▸ hwC
        have hv'_w : D.adj v' w = true := (Finset.mem_filter.mp hw_v'O).2
        rw [D.antisymm w v' hw_v'] at hv'_w; cases hv'_w
    -- Every `v ∈ S_hub C` has `O(v) = C`, so `rDef v` is constant across `v ∈ S_hub C`? Wait: `|H_2(v)| = |C| + |Z_v|`,
    -- and `Z_v = O(w) \ C` for ANY `w ∈ C`, so `Z_v` AND `rDef v` depend ONLY on `C`!
    have hr_const : ∀ C ∈ Hubs, ∀ v1 ∈ S_hub C, ∀ v2 ∈ S_hub C, rDef v1 = rDef v2 := fun C _ v1 hv1 v2 hv2 => by
      have h1_Vm := (Finset.mem_filter.mp hv1).1; have h1_O := (Finset.mem_filter.mp hv1).2
      have h2_Vm := (Finset.mem_filter.mp hv2).1; have h2_O := (Finset.mem_filter.mp hv2).2
      obtain ⟨w, hwC⟩ : C.Nonempty := Finset.card_pos.mp (by rw [← h1_O, hreg v1]; omega)
      have hZ1 := (hRegHub v1 h1_Vm).2.1 w (h1_O.symm ▸ hwC)
      have hZ2 := (hRegHub v2 h2_Vm).2.1 w (h2_O.symm ▸ hwC)
      have hZeq : Zset v1 = Zset v2 := by rw [← hZ1, ← hZ2, h1_O, h2_O]
      have hc1 := hZ_card v1 h1_Vm; have hc2 := hZ_card v2 h2_Vm
      have hl1 := hr_le v1 h1_Vm; have hl2 := hr_le v2 h2_Vm
      rw [hZeq] at hc1; omega
    -- Pairwise disjointness of `S_hub C` across distinct `C ∈ Hubs`:
    have hS_disj : ∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint (S_hub C1) (S_hub C2) := fun C1 _ C2 _ hne =>
      Finset.disjoint_left.mpr fun v h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Lower bound `∑ i, ∑ j, omegaTwin D 4 i j ≥ ∑ i, ∑ j, bhgMat D 4 i j + ∑ C ∈ Hubs, |S_hub C| * (|S_hub C| - 1)`!
    let newPair (i j : Fin n) : Prop := ∃ C ∈ Hubs, i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j
    have hpt_lb : ∀ i j : Fin n, bhgMat D 4 i j + (if newPair i j then (1 : ℝ) else 0) ≤ omegaTwin D 4 i j := fun i j => by
      by_cases hnp : newPair i j
      · rw [ite_eq_left hnp]
        obtain ⟨C, hC, hi, hj, hne⟩ := hnp
        have hcb1 : D.cumBall 2 i j = false := hS_no_H2 C hC i hi j hj
        have hcb2 : D.cumBall 2 j i = false := hS_no_H2 C hC j hj i hi
        have hbhg0 : bhgMat D 4 i j = 0 := by
          dsimp only [bhgMat, Matrix.of_apply]
          simp [hne, hcb1, hcb2]
        have htw : hasOutTwin D i j := by
          have hiO := (Finset.mem_filter.mp hi).2; have hjO := (Finset.mem_filter.mp hj).2
          obtain ⟨w, hwC⟩ : C.Nonempty := Finset.card_pos.mp (by rw [← hiO, hreg i]; omega)
          have hwi : w ∈ D.outNbrs i := hiO.symm ▸ hwC
          have hwj : w ∈ D.outNbrs j := hjO.symm ▸ hwC
          exact ⟨w, (Finset.mem_filter.mp hwi).2, (Finset.mem_filter.mp hwj).2⟩
        have hom1 : omegaTwin D 4 i j = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl htw))))
        rw [hbhg0, hom1]; norm_num
      · rw [ite_eq_right hnp, add_zero]
        have hdom := (omegaTwin_bounds_rev_and_bhg_dom D).2.2.2 hfree i j
        exact hdom.1.trans hdom.2
    have hbhg_sum : ∑ i : Fin n, ∑ j : Fin n, bhgMat D 4 i j = (n : ℝ) + 2 * ∑ i : Fin n, ((D.kOutBall 2 i).card : ℝ) := by
      have h1 : (4 + 1) / 2 = 2 := rfl
      have hsp : ∑ i : Fin n, ∑ j : Fin n, bhgMat D 4 i j =
          (∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true then (1 : ℝ) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 j i = true then (1 : ℝ) else 0) := by
        simp only [bhgMat, Matrix.of_apply, h1, Finset.sum_add_distrib]
      rw [hsp]
      have hI : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) = (n : ℝ) := by
        have hi : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) = 1 := fun i => by simp
        simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hH2 : ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall 2 i j = true then (1 : ℝ) else 0) =
          ∑ i : Fin n, ((D.kOutBall 2 i).card : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      have hH2T : ∑ i : Fin n, ∑ j : Fin n, (if D.cumBall 2 j i = true then (1 : ℝ) else 0) =
          ∑ i : Fin n, ((D.kOutBall 2 i).card : ℝ) := by rw [Finset.sum_comm]; exact hH2
      linarith
    have hnew_sum : ∑ i : Fin n, ∑ j : Fin n, (if newPair i j then (1 : ℝ) else 0) =
        ∑ C ∈ Hubs, ((S_hub C).card : ℝ) * (((S_hub C).card : ℝ) - 1) := by
      have hpt : ∀ i j : Fin n, (if newPair i j then (1 : ℝ) else 0) =
          ∑ C ∈ Hubs, if i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j then (1 : ℝ) else 0 := fun i j => by
        by_cases hnp : newPair i j
        · rw [ite_eq_left hnp]
          obtain ⟨C0, hC0, hi0, hj0, hne⟩ := hnp
          symm; rw [Finset.sum_eq_single C0]
          · exact ite_eq_left ⟨hi0, hj0, hne⟩
          · intro C hC hCne; exact ite_eq_right fun h => Finset.disjoint_left.mp (hS_disj C hC C0 hC0 hCne) h.1 hi0
          · intro hm; exact absurd hC0 hm
        · rw [ite_eq_right hnp]; symm; exact Finset.sum_eq_zero fun C hC => ite_eq_right fun h => hnp ⟨C, hC, h⟩
      simp_rw [hpt]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ C ∈ Hubs, (if i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j then (1 : ℝ) else 0)
          = ∑ i : Fin n, ∑ C ∈ Hubs, ∑ j : Fin n, (if i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ C ∈ Hubs, ∑ i : Fin n, ∑ j : Fin n, (if i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j then (1 : ℝ) else 0) :=
              Finset.sum_comm
        _ = ∑ C ∈ Hubs, ((S_hub C).card : ℝ) * (((S_hub C).card : ℝ) - 1) := by
              refine Finset.sum_congr rfl fun C _ => ?_
              have hinner : ∀ i : Fin n, ∑ j : Fin n, (if i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j then (1 : ℝ) else 0) =
                  if i ∈ S_hub C then (((S_hub C).card : ℝ) - 1) else 0 := fun i => by
                by_cases hi : i ∈ S_hub C
                · rw [ite_eq_left hi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hf : (Finset.univ.filter fun j : Fin n => i ∈ S_hub C ∧ j ∈ S_hub C ∧ i ≠ j) =
                      (S_hub C).erase i := by ext j; simp [hi, ne_comm, and_comm]
                  rw [hf, Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
                · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi h.1
              simp_rw [hinner, ← Finset.sum_filter]
              have hf : (Finset.univ.filter fun i : Fin n => i ∈ S_hub C) = S_hub C := by ext i; simp
              rw [hf, Finset.sum_const, nsmul_eq_mul]
    -- Partition `∑ i, (|H_2(i)| - 2 * d)` into `C_all`, `Vminus`, and `V \ (C_all ∪ Vminus)` (where `≥ 0`!):
    have hH2_diff : ∑ C ∈ Hubs, (2 * ∑ w ∈ C, (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) -
          2 * ∑ v ∈ S_hub C, (rDef v : ℝ)) ≤
        2 * ∑ i : Fin n, (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ)) := by
      have hCall_sum : ∑ w ∈ C_all, (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) =
          ∑ C ∈ Hubs, ∑ w ∈ C, (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) :=
        Finset.sum_biUnion (fun C1 h1 C2 h2 hne => hDisjHubs C1 h1 C2 h2 hne)
      have hVm_sum : ∑ v ∈ Vminus, (((D.kOutBall 2 v).card : ℝ) - 2 * (d : ℝ)) =
          -∑ C ∈ Hubs, ∑ v ∈ S_hub C, (rDef v : ℝ) := by
        have hpart : Vminus = Hubs.biUnion S_hub := by
          ext v; simp only [Finset.mem_biUnion, S_hub, Finset.mem_filter, Hubs, Finset.mem_image]
          exact ⟨fun hv => ⟨D.outNbrs v, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
        rw [hpart, Finset.sum_biUnion (fun C1 h1 C2 h2 hne => hS_disj C1 h1 C2 h2 hne), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v hv => ?_
        have hlt : (D.kOutBall 2 v).card < 2 * d := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        dsimp only [rDef]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ \ (C_all ∪ Vminus), (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ)) :=
        Finset.sum_nonneg fun i hi => by
          have hnot : i ∉ Vminus := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
          have hge : 2 * d ≤ (D.kOutBall 2 i).card := by
            by_contra hlt; push Not at hlt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have : (2 * (d : ℝ)) ≤ ((D.kOutBall 2 i).card : ℝ) := by exact_mod_cast hge
          linarith
      have huniv_sp : ∑ i : Fin n, (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ)) =
          (∑ i ∈ C_all, (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ))) +
          (∑ i ∈ Vminus, (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ))) +
          (∑ i ∈ Finset.univ \ (C_all ∪ Vminus), (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ))) := by
        rw [← Finset.sum_union hCall_disj_Vm, add_comm,
          Finset.sum_sdiff (Finset.subset_univ (C_all ∪ Vminus))]
      rw [huniv_sp, hCall_sum, hVm_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    -- For EVERY hub `C ∈ Hubs`: `2 * ∑_{w ∈ C} (|H_2(w)| - 2d) - 2 * ∑_{v ∈ S_hub C} r_v + k_C * (k_C - 1) ≥ 0`!
    have hHub_nn : ∀ C ∈ Hubs, 0 ≤
        (2 * ∑ w ∈ C, (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) - 2 * ∑ v ∈ S_hub C, (rDef v : ℝ)) +
        ((S_hub C).card : ℝ) * (((S_hub C).card : ℝ) - 1) := by
      intro C hC
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hC
      set r := rDef v0
      set k := (S_hub (D.outNbrs v0)).card
      have hv0_S : v0 ∈ S_hub (D.outNbrs v0) := Finset.mem_filter.mpr ⟨hv0, rfl⟩
      have hsum_r : ∑ v ∈ S_hub (D.outNbrs v0), (rDef v : ℝ) = (k : ℝ) * (r : ℝ) := by
        have h1 : ∀ v ∈ S_hub (D.outNbrs v0), (rDef v : ℝ) = (r : ℝ) := fun v hv => by
          exact_mod_cast hr_const (D.outNbrs v0) hC v hv v0 hv0_S
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      have hsurp := hHubSurp v0 hv0
      -- Key integer quadratic identity: `k^2 - (2r + 1) k + r(r + 1) = (k - r)(k - r - 1) ≥ 0` for ALL `k, r ∈ ℕ`!
      have hint_sq : (0 : ℝ) ≤ ((k : ℝ) - (r : ℝ)) * ((k : ℝ) - (r : ℝ) - 1) := by
        by_cases hkr : k ≤ r
        · have h1 : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
          nlinarith
        · have h1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show r + 1 ≤ k by omega)
          nlinarith
      rw [hsum_r]; nlinarith
    have htot_ge : (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j := by
      have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt_lb i j
      simp_rw [Finset.sum_add_distrib] at hsum_pt
      rw [hbhg_sum, hnew_sum] at hsum_pt
      have hdiff_eq : 2 * ∑ i : Fin n, (((D.kOutBall 2 i).card : ℝ) - 2 * (d : ℝ)) =
          2 * (∑ i : Fin n, ((D.kOutBall 2 i).card : ℝ)) - 4 * (d : ℝ) * (n : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsum_hubs_nn : 0 ≤ ∑ C ∈ Hubs,
          ((2 * ∑ w ∈ C, (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) - 2 * ∑ v ∈ S_hub C, (rDef v : ℝ)) +
            ((S_hub C).card : ℝ) * (((S_hub C).card : ℝ) - 1)) :=
        Finset.sum_nonneg hHub_nn
      rw [Finset.sum_add_distrib] at hsum_hubs_nn
      push_cast; linarith
    refine ⟨htot_ge, ?_⟩
    have hub : ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ≤ ((n * n : ℕ) : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ((omegaTwin_bounds_rev_and_bhg_dom D).1 i j).2.2
        _ = ((n * n : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    have hnat : (4 * d + 1) * n ≤ n * n := by exact_mod_cast htot_ge.trans hub
    exact Nat.le_of_mul_le_mul_right hnat hn
  refine ⟨⟨hRigid, hDisjHubs⟩, ?_, ?_⟩
  · -- Part (2): Acyclic `Z_j` closure!
    intro hAcycZ
    have hH2_w : ∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v, 4 * d + rDef v + 1 ≤ 2 * (D.kOutBall 2 w).card := by
      intro v hv w hw
      obtain ⟨zstar, hzstar_Z, hzstar_sink⟩ := hAcycZ v hv
      have hZ_sub : ∀ u ∈ D.outNbrs v, Zset v ⊆ D.outNbrs u := fun u hu z hz => by
        rw [← (hRegHub v hv).2.1 u hu] at hz; exact (Finset.mem_sdiff.mp hz).1
      -- Step A: In `D[O(w) ∩ O(v)]` (size `r_v ≥ 1`, `QFree(2)`), pick `x*` with `2 * |O(x*) ∩ (O(w) ∩ O(v))| ≤ r_v - 1`!
      set R := D.outNbrs w ∩ D.outNbrs v
      have hR_card : R.card = rDef v := (hRegHub v hv).1 w hw
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by rw [hR_card]; exact hr_ge1 v hv)
      have hR_avg : 2 * ∑ x ∈ R, (D.outNbrs x ∩ R).card ≤ R.card * (R.card - 1) := by
        have hcard : ∀ x ∈ R, (D.outNbrs x ∩ R).card = ∑ u ∈ R, if D.adj x u = true then 1 else 0 := fun x _ => by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [OrientedDigraph.outNbrs, and_comm]
        rw [Finset.sum_congr rfl hcard, two_mul]
        have hsym : ∑ x ∈ R, ∑ u ∈ R, (if D.adj x u = true then 1 else 0) =
            ∑ x ∈ R, ∑ u ∈ R, (if D.adj u x = true then 1 else 0) := Finset.sum_comm
        conv_lhs => arg 2; rw [hsym]
        rw [← Finset.sum_add_distrib]
        calc ∑ x ∈ R, ((∑ u ∈ R, if D.adj x u = true then 1 else 0) + ∑ u ∈ R, if D.adj u x = true then 1 else 0)
            ≤ ∑ x ∈ R, ∑ u ∈ R, if x ≠ u then 1 else 0 := by
                refine Finset.sum_le_sum fun x _ => ?_
                rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun u _ => ?_
                by_cases hxu : x = u
                · subst hxu; simp [D.irrefl]
                · by_cases h1 : D.adj x u = true
                  · simp [hxu, h1, D.antisymm x u h1]
                  · simp [hxu, h1]; split_ifs <;> omega
          _ = R.card * (R.card - 1) := by
                have h1 : ∀ x ∈ R, ∑ u ∈ R, (if x ≠ u then 1 else 0) = R.card - 1 := fun x hx => by
                  rw [Finset.sum_boole, Nat.cast_id]
                  have heq : R.filter (fun u => x ≠ u) = R.erase x := by ext u; simp [and_comm, ne_comm]
                  rw [heq, Finset.card_erase_of_mem hx]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      obtain ⟨xstar, hxstar_R, hxstar_min⟩ := Finset.exists_min_image R (fun x => (D.outNbrs x ∩ R).card) hR_ne
      have hxstar_le : 2 * (D.outNbrs xstar ∩ R).card ≤ rDef v - 1 := by
        have h1 : R.card * (2 * (D.outNbrs xstar ∩ R).card) ≤ R.card * (R.card - 1) := by
          have hsum_ge : R.card * (D.outNbrs xstar ∩ R).card ≤ ∑ x ∈ R, (D.outNbrs x ∩ R).card := by
            calc R.card * (D.outNbrs xstar ∩ R).card = ∑ _x ∈ R, (D.outNbrs xstar ∩ R).card := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ x ∈ R, (D.outNbrs x ∩ R).card := Finset.sum_le_sum hxstar_min
          linarith
        have hle := Nat.le_of_mul_le_mul_left h1 (Finset.card_pos.mpr hR_ne)
        rw [hR_card] at hle; exact hle
      -- `Aw := (D.outNbrs xstar ∩ D.outNbrs v) \ R` has `2 * |Aw| ≥ r_v + 1`!
      set Aw := (D.outNbrs xstar ∩ D.outNbrs v) \ R
      have hAw_card : rDef v + 1 ≤ 2 * Aw.card := by
        have hsp : ((D.outNbrs xstar ∩ D.outNbrs v) ∩ R).card + Aw.card = (D.outNbrs xstar ∩ D.outNbrs v).card :=
          Finset.card_inter_add_card_sdiff _ _
        have hinter_eq : (D.outNbrs xstar ∩ D.outNbrs v) ∩ R = D.outNbrs xstar ∩ R := by
          ext u; simp [R]
        rw [hinter_eq, (hRegHub v hv).1 xstar (Finset.mem_inter.mp hxstar_R).2] at hsp
        have := hr_ge1 v hv; omega
      -- Step B: `O(w)` (size `d`), `O(zstar)` (size `d`), and `Aw` are PAIRWISE DISJOINT subsets of `H_2(w)`!
      have hOz_disj_C : Disjoint (D.outNbrs zstar) (D.outNbrs v) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp (hZ_sub u hu2 hzstar_Z)).2
        rw [D.antisymm u zstar h2] at h1; cases h1
      have hOz_disj_Z : Disjoint (D.outNbrs zstar) (Zset v) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h1 := hzstar_sink u hu2; have h2 := (Finset.mem_filter.mp hu1).2; rw [h1] at h2; cases h2
      have hOw_sub_CZ : D.outNbrs w ⊆ D.outNbrs v ∪ Zset v := fun u hu => by
        by_cases h : u ∈ D.outNbrs v
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ ((hRegHub v hv).2.1 w hw ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩)
      have hd1 : Disjoint (D.outNbrs w) (D.outNbrs zstar) :=
        (Finset.disjoint_union_left.mpr ⟨hOz_disj_C.symm, hOz_disj_Z.symm⟩).mono_left hOw_sub_CZ
      have hd2 : Disjoint (D.outNbrs w) Aw := Finset.disjoint_left.mpr fun u huw huA => by
        have huC : u ∈ D.outNbrs v := (Finset.mem_inter.mp (Finset.mem_sdiff.mp huA).1).2
        exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mpr ⟨huw, huC⟩)
      have hd3 : Disjoint (D.outNbrs zstar) Aw :=
        hOz_disj_C.mono_right (Finset.sdiff_subset.trans Finset.inter_subset_right)
      have hsub : D.outNbrs w ∪ (D.outNbrs zstar ∪ Aw) ⊆ D.kOutBall 2 w := fun u hu => by
        rcases Finset.mem_union.mp hu with h1 | h23
        · exact hO_sub_H2 w h1
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr'
              ⟨2, by omega, le_rfl, zstar, (Finset.mem_filter.mp (hZ_sub w hw hzstar_Z)).2, u, (Finset.mem_filter.mp h2).2, rfl⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr'
              ⟨2, by omega, le_rfl, xstar, (Finset.mem_filter.mp (Finset.mem_inter.mp hxstar_R).1).2,
               u, (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h3).1).1).2, rfl⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
          Finset.card_union_of_disjoint hd3, hreg w, hreg zstar] at hc
      omega
    refine hDisch (fun v hv w hw => by have := hH2_w v hv w hw; have := hr_ge1 v hv; omega) ?_
    intro v hv
    have hpt : ∀ w ∈ D.outNbrs v, ((rDef v : ℝ) + 1) ≤ 2 * (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) := fun w hw => by
      have h1 : ((4 * d + rDef v + 1 : ℕ) : ℝ) ≤ ((2 * (D.kOutBall 2 w).card : ℕ) : ℝ) := by exact_mod_cast hH2_w v hv w hw
      push_cast at h1; linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, hreg v, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hd_ge : (rDef v : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show rDef v ≤ d by have := hr_le v hv; omega)
    nlinarith
  · -- Part (3): Near-Extremal Cyclic-`Z_j` closure!
    intro hCyc
    have hH2_w : ∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v,
        4 * (D.kOutBall 2 w).card ≥ 8 * d + (5 * rDef v + 1 - d) := by
      intro v hv w hw
      obtain ⟨hd_lo, hd_hi, ⟨zstar, hzstar_Z, hzstar_bd⟩, hN2C⟩ := hCyc v hv
      have hZ_sub : ∀ u ∈ D.outNbrs v, Zset v ⊆ D.outNbrs u := fun u hu z hz => by
        rw [← (hRegHub v hv).2.1 u hu] at hz; exact (Finset.mem_sdiff.mp hz).1
      set Aw := (D.kOutBall 2 w \ D.outNbrs w) ∩ D.outNbrs v
      set Bz := D.outNbrs zstar \ Zset v
      have hOz_disj_C : Disjoint (D.outNbrs zstar) (D.outNbrs v) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp (hZ_sub u hu2 hzstar_Z)).2
        rw [D.antisymm u zstar h2] at h1; cases h1
      have hOw_sub_CZ : D.outNbrs w ⊆ D.outNbrs v ∪ Zset v := fun u hu => by
        by_cases h : u ∈ D.outNbrs v
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ ((hRegHub v hv).2.1 w hw ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩)
      have hd1 : Disjoint (D.outNbrs w) Bz := Finset.disjoint_left.mpr fun u huw huB => by
        rcases Finset.mem_union.mp (hOw_sub_CZ huw) with huC | huZ
        · exact Finset.disjoint_left.mp hOz_disj_C (Finset.mem_sdiff.mp huB).1 huC
        · exact (Finset.mem_sdiff.mp huB).2 huZ
      have hd2 : Disjoint (D.outNbrs w) Aw :=
        Finset.disjoint_left.mpr fun u huw huA => (Finset.mem_sdiff.mp (Finset.mem_inter.mp huA).1).2 huw
      have hd3 : Disjoint Bz Aw :=
        hOz_disj_C.mono (Finset.sdiff_subset) (Finset.inter_subset_right)
      have hsub : D.outNbrs w ∪ (Bz ∪ Aw) ⊆ D.kOutBall 2 w := fun u hu => by
        rcases Finset.mem_union.mp hu with h1 | h23
        · exact hO_sub_H2 w h1
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr'
              ⟨2, by omega, le_rfl, zstar, (Finset.mem_filter.mp (hZ_sub w hw hzstar_Z)).2,
               u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2, rfl⟩⟩
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h3).1).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
          Finset.card_union_of_disjoint hd3, hreg w] at hc
      have hBz_sp : (D.outNbrs zstar ∩ Zset v).card + Bz.card = d := by
        rw [Finset.card_inter_add_card_sdiff, hreg zstar]
      have hZc := hZ_card v hv
      have hAw : rDef v ≤ Aw.card := hN2C w hw
      omega
    refine hDisch (fun v hv w hw => by
      have h1 := hH2_w v hv w hw; obtain ⟨hd_lo, hd_hi, _, _⟩ := hCyc v hv; have := hr_ge1 v hv; omega) ?_
    intro v hv
    obtain ⟨hd_lo, hd_hi, _, _⟩ := hCyc v hv
    have hr1 := hr_ge1 v hv
    have hpt : ∀ w ∈ D.outNbrs v, (5 * (rDef v : ℝ) + 1 - (d : ℝ)) / 2 ≤
        2 * (((D.kOutBall 2 w).card : ℝ) - 2 * (d : ℝ)) := fun w hw => by
      have h1 : ((8 * d + (5 * rDef v + 1 - d) : ℕ) : ℝ) ≤ ((4 * (D.kOutBall 2 w).card : ℕ) : ℝ) := by
        exact_mod_cast hH2_w v hv w hw
      have hle_sub : d ≤ 5 * rDef v + 1 := by omega
      rw [Nat.cast_add, Nat.cast_sub hle_sub] at h1; push_cast at h1; linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, hreg v, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    -- Concave quadratic `d * (5r + 1 - d) ≥ 2 * r * (r + 1)` on `[4r + 1, (9r + 1) / 2]`!
    have hloR : 4 * (rDef v : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_lo
    have hhiR : 2 * (d : ℝ) ≤ 9 * (rDef v : ℝ) + 1 := by exact_mod_cast hd_hi
    have hrR : (1 : ℝ) ≤ (rDef v : ℝ) := by exact_mod_cast hr1
    have hconc : 2 * (rDef v : ℝ) * ((rDef v : ℝ) + 1) ≤ (d : ℝ) * (5 * (rDef v : ℝ) + 1 - (d : ℝ)) := by
      have hprod : 0 ≤ ((d : ℝ) - (4 * (rDef v : ℝ) + 1)) * (9 * (rDef v : ℝ) + 1 - 2 * (d : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith

/-- **4-Line Uniform-Rayleigh Collapse of `δ⁺ = 5` Unrestricted Non-Eulerian `CH(4)` (`V75` Thm 3):**
    For EVERY finite nonempty `QFree(4)` digraph `D` with `δ⁺(D) ≥ 5` (NO Eulerianity, NO regularity,
    **NO strong connectivity required!**):
    `((21 * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 4 i j` AND `21 ≤ n`! -/
theorem omegaTwin_ch4_delta5_uniform_rayleigh {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hminOut : ∀ v : Fin n, 5 ≤ (D.outNbrs v).card) :
    (((21 * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j) ∧ 21 ≤ n := by
  -- Step 1: Prune excess out-arcs down to a spanning `5`-out-regular subdigraph `D'` (NO SC reduction needed!)!
  have hex_sub : ∀ v : Fin n, ∃ S : Finset (Fin n), S ⊆ D.outNbrs v ∧ S.card = 5 := fun v =>
    Finset.exists_subset_card_eq (hminOut v)
  choose O' hO'_sub hO'_card using hex_sub
  let D' : OrientedDigraph n :=
    { adj := fun u v => decide (v ∈ O' u)
      irrefl := fun u => by
        simp only [decide_eq_false_iff_not]; intro h
        have := (Finset.mem_filter.mp (hO'_sub u h)).2; rw [D.irrefl] at this; cases this
      antisymm := fun u v huv => by
        simp only [decide_eq_true_eq] at huv
        simp only [decide_eq_false_iff_not]; intro hvu
        have h1 := (Finset.mem_filter.mp (hO'_sub u huv)).2
        have h2 := (Finset.mem_filter.mp (hO'_sub v hvu)).2
        rw [D.antisymm u v h1] at h2; cases h2 }
  have hsub : ∀ u v, D'.adj u v = true → D.adj u v = true := fun u v h =>
    (Finset.mem_filter.mp (hO'_sub u (decide_eq_true_eq.mp h))).2
  have hD'free : ¬D'.hasDirectedCycleLe 4 := by
    rintro ⟨t, h1, h2, v, hw⟩
    have hlift : ∀ (s : ℕ) (a b : Fin n), D'.hasWalk s a b → D.hasWalk s a b := fun s => by
      induction s with
      | zero => intro a b h; exact h
      | succ s ih => intro a b ⟨z, haz, hzb⟩; exact ⟨z, hsub a z haz, ih z b hzb⟩
    exact hfree ⟨t, h1, h2, v, hlift t v v hw⟩
  have hD'reg : ∀ v : Fin n, (D'.outNbrs v).card = 5 := fun v => by
    have heq : D'.outNbrs v = O' v := by ext u; simp [OrientedDigraph.outNbrs, D']
    rw [heq, hO'_card v]
  -- Step 2: Every vertex `v` of `5`-out-regular `QFree(4)` `D'` has `|H_2(v)| ≥ 9`, and if `|H_2(v)| = 9`,
  -- `D'[O(v)]` is a `5`-cycle (strongly connected `1`-out-regular!), `O(v) ⇒ Z_v` is complete, and `|Z_v| = 4` (acyclic in `QFree(4)`)!
  have hO_sub_H2 : ∀ v : Fin n, D'.outNbrs v ⊆ D'.kOutBall 2 v := fun v u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr' ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
  have hsmall_sink : ∀ (A : Finset (Fin n)), A.Nonempty → A.card ≤ 4 →
      ∃ s ∈ A, ∀ w ∈ A, D'.adj s w = false := fun A hAne hA4 => by
    by_contra hall; push Not at hall
    have hstep : ∀ u ∈ A, ∃ w ∈ A, D'.adj u w = true := fun u hu => by
      obtain ⟨w, hwA, hne⟩ := hall u hu; exact ⟨w, hwA, Bool.eq_true_of_not_eq_false hne⟩
    obtain ⟨u0, hu0⟩ := hAne
    let seq : ℕ → { u : Fin n // u ∈ A } := Nat.rec ⟨u0, hu0⟩ fun _ x => ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.1⟩
    have hadj : ∀ k, D'.adj (seq k).1 (seq (k + 1)).1 = true := fun k => (hstep (seq k).1 (seq k).2).choose_spec.2
    have hwalk : ∀ a t, D'.hasWalk t (seq a).1 (seq (a + t)).1 := fun a t => by
      induction t with | zero => rfl | succ t ih => exact D'.hasWalk_trans ih ⟨(seq (a + t + 1)).1, hadj (a + t), rfl⟩
    have hnotinj : ¬Function.Injective (fun i : Fin (A.card + 1) => seq i.val) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj; simp at this
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
    have hex : ∃ a b : Fin (A.card + 1), a.val < b.val ∧ (seq a.val).1 = (seq b.val).1 := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact ⟨i, j, h, congrArg Subtype.val heq⟩
      · exact ⟨j, i, h, (congrArg Subtype.val heq).symm⟩
    obtain ⟨a, b, hab, heq'⟩ := hex
    have hw := hwalk a.val (b.val - a.val)
    rw [show a.val + (b.val - a.val) = b.val by omega, ← heq'] at hw
    exact hD'free ⟨b.val - a.val, by omega, by omega, (seq a.val).1, hw⟩
  -- Apply our All-`d` Regular-Hub Closure at `d = 5`!
  have hHub5 : ∀ v ∈ Finset.univ.filter (fun v : Fin n => (D'.kOutBall 2 v).card < 2 * 5),
      (∀ w ∈ D'.outNbrs v, (D'.outNbrs w ∩ D'.outNbrs v).card = 2 * 5 - (D'.kOutBall 2 v).card) ∧
      (∀ w ∈ D'.outNbrs v, D'.outNbrs w \ D'.outNbrs v = D'.kOutBall 2 v \ D'.outNbrs v) ∧
      (∀ a ∈ D'.outNbrs v, ∀ b ∈ D'.outNbrs v,
        ∃ t : ℕ, ∃ p : Fin (t + 1) → Fin n, p 0 = a ∧ p (Fin.last t) = b ∧
          (∀ i, p i ∈ D'.outNbrs v) ∧ (∀ i : Fin t, D'.adj (p i.castSucc) (p i.succ) = true)) := by
    intro v hv
    have hlt10 : (D'.kOutBall 2 v).card < 10 := (Finset.mem_filter.mp hv).2
    set Ov := D'.outNbrs v
    set Zv := D'.kOutBall 2 v \ Ov
    have hZv_card : Zv.card < 5 := by
      have hsp := Finset.card_sdiff_add_card_eq_card (hO_sub_H2 v); rw [hD'reg v] at hsp
      change Zv.card + 5 = (D'.kOutBall 2 v).card at hsp; omega
    -- Every `w ∈ Ov` has `O(w) \ Ov ⊆ Zv`, so `|O(w) \ Ov| ≤ |Zv| ≤ 4`, hence `|O(w) ∩ Ov| ≥ 5 - |Zv| ≥ 1`!
    have hOw_sdiff_sub : ∀ w ∈ Ov, D'.outNbrs w \ Ov ⊆ Zv := fun w hw u hu =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cumBall_mpr'
        ⟨2, by omega, le_rfl, w, (Finset.mem_filter.mp hw).2, u, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2, rfl⟩⟩,
        (Finset.mem_sdiff.mp hu).2⟩
    have hdeg_ge1 : ∀ w ∈ Ov, 1 ≤ (D'.outNbrs w ∩ Ov).card := fun w hw => by
      have h1 := Finset.card_inter_add_card_sdiff (D'.outNbrs w) Ov
      have h2 := Finset.card_le_card (hOw_sdiff_sub w hw)
      rw [hD'reg w] at h1; omega
    -- In `QFree(4)` on 5 vertices `Ov` with `δ⁺ ≥ 1`: EVERY vertex has internal out-degree `= 1` AND forms a single `5`-cycle!
    -- Why? Starting at any `a ∈ Ov` and following internal out-arcs creates a cycle of length `5` (since `QFree(4)` and `|Ov| = 5`!),
    -- so `D'[Ov]` contains a `5`-cycle `c_0 → c_1 → c_2 → c_3 → c_4 → c_0`; ANY chord creates a 2- or 3-cycle (`QFree(4)` contradiction!)!
    have hcyc_from : ∀ a ∈ Ov, ∃ cyc : Fin 5 → Fin n,
        Function.Injective cyc ∧ (Finset.univ.image cyc = Ov) ∧ cyc 0 = a ∧
        ∀ i : Fin 5, D'.adj (cyc i) (cyc ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) = true := fun a ha => by
      have hstep : ∀ u ∈ Ov, ∃ w ∈ Ov, D'.adj u w = true := fun u hu => by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg_ge1 u hu)
        exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩
      let seq : ℕ → { u : Fin n // u ∈ Ov } := Nat.rec ⟨a, ha⟩ fun _ x => ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.1⟩
      have hadj : ∀ k, D'.adj (seq k).1 (seq (k + 1)).1 = true := fun k => (hstep (seq k).1 (seq k).2).choose_spec.2
      have hwalk : ∀ s t, D'.hasWalk t (seq s).1 (seq (s + t)).1 := fun s t => by
        induction t with | zero => rfl | succ t ih => exact D'.hasWalk_trans ih ⟨(seq (s + t + 1)).1, hadj (s + t), rfl⟩
      have hne_lt5 : ∀ i j : ℕ, i < j → j - i ≤ 4 → (seq i).1 ≠ (seq j).1 := fun i j hij hle heq => by
        have hw := hwalk i (j - i)
        rw [show i + (j - i) = j by omega, ← heq] at hw
        exact hD'free ⟨j - i, by omega, hle, (seq i).1, hw⟩
      -- Therefore `seq 0, seq 1, seq 2, seq 3, seq 4` are 5 DISTINCT elements of `Ov` (which has card 5), so `seq 5 = seq 0`!
      let cyc : Fin 5 → Fin n := fun i => (seq i.val).1
      have hinj : Function.Injective cyc := fun i j heq => by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact hne_lt5 i.val j.val h (by have := j.isLt; omega) heq
        · exact hne_lt5 j.val i.val h (by have := i.isLt; omega) heq.symm
      have hsub_Ov : Finset.univ.image cyc ⊆ Ov := fun u hu => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact (seq i.val).2
      have hsurj : Finset.univ.image cyc = Ov :=
        Finset.eq_of_subset_of_card_le hsub_Ov (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hD'reg v])
      have h5eq0 : (seq 5).1 = (seq 0).1 := by
        have hmem : (seq 5).1 ∈ Finset.univ.image cyc := hsurj.symm ▸ (seq 5).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        by_cases hi0 : i.val = 0
        · exact hi.symm.trans (congrArg (fun k => (seq k).1) hi0)
        · exact absurd hi (hne_lt5 i.val 5 (by have := i.isLt; omega) (by omega))
      refine ⟨cyc, hinj, hsurj, rfl, fun i => ?_⟩
      by_cases hi4 : i.val < 4
      · have hidx : (⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        change D'.adj (seq i.val).1 (seq ((i.val + 1) % 5)).1 = true
        rw [Nat.mod_eq_of_lt (by omega)]; exact hadj i.val
      · have hi_eq : i.val = 4 := by have := i.isLt; omega
        change D'.adj (seq i.val).1 (seq ((i.val + 1) % 5)).1 = true
        rw [hi_eq]; simp only [Nat.mod_self]; rw [← h5eq0]; exact hadj 4
    obtain ⟨a0, ha0⟩ : Ov.Nonempty := Finset.card_pos.mp (by rw [hD'reg v]; omega)
    obtain ⟨cyc, hinj, hsurj, _, hcadj⟩ := hcyc_from a0 ha0
    -- No chords in `cyc`: any `cyc i → cyc j` with `j ≠ i + 1 (mod 5)` gives a cycle of length `≤ 4`!
    have hno_chord : ∀ i j : Fin 5, D'.adj (cyc i) (cyc j) = true →
        j = ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := fun i j hij => by
      have hwalk_cyc : ∀ (s : ℕ) (a : Fin 5), D'.hasWalk s (cyc a) (cyc ⟨(a.val + s) % 5, Nat.mod_lt _ (by omega)⟩) := fun s => by
        induction s with
        | zero => intro a; simp [Nat.mod_eq_of_lt a.isLt]; rfl
        | succ s ih =>
            intro a
            have heq : (⟨(((a.val + s) % 5) + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
                ⟨(a.val + (s + 1)) % 5, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [Nat.mod_add_mod, add_assoc]
            exact D'.hasWalk_trans (ih a) ⟨_, heq ▸ hcadj ⟨(a.val + s) % 5, Nat.mod_lt _ (by omega)⟩, rfl⟩
      by_contra hne
      set gap := (i.val + 5 - j.val) % 5
      have hgap_le : gap ≤ 3 := by
        have hi := i.isLt; have hj := j.isLt
        have h1 : j.val ≠ (i.val + 1) % 5 := fun h => hne (Fin.ext h)
        dsimp only [gap]; omega
      have hfin : (⟨(j.val + gap) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
        apply Fin.ext; dsimp only [gap]; have hi := i.isLt; have hj := j.isLt; omega
      have hw := hfin ▸ hwalk_cyc gap j
      exact hD'free ⟨gap + 1, by omega, by omega, cyc i, cyc j, hij, hw⟩
    have hdeg_eq1 : ∀ w ∈ Ov, (D'.outNbrs w ∩ Ov).card = 1 := fun w hw => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsurj.symm ▸ hw)
      have heq : D'.outNbrs (cyc i) ∩ Ov = {cyc ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hadj, huO⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsurj.symm ▸ huO)
          rw [hno_chord i j hadj]
        · rintro rfl; exact ⟨hcadj i, hsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      rw [heq, Finset.card_singleton]
    have hZv_eq4 : Zv.card = 4 := by
      have h1 := Finset.card_inter_add_card_sdiff (D'.outNbrs a0) Ov
      have h2 := Finset.card_le_card (hOw_sdiff_sub a0 ha0)
      rw [hD'reg a0, hdeg_eq1 a0 ha0] at h1; omega
    have hH2_eq9 : (D'.kOutBall 2 v).card = 9 := by
      have hsp := Finset.card_sdiff_add_card_eq_card (hO_sub_H2 v); rw [hD'reg v] at hsp; change Zv.card + 5 = _ at hsp; omega
    refine ⟨fun w hw => by rw [hdeg_eq1 w hw, hH2_eq9], fun w hw => ?_, fun a ha b hb => ?_⟩
    · exact Finset.eq_of_subset_of_card_le (hOw_sdiff_sub w hw) (by
        have h1 := Finset.card_inter_add_card_sdiff (D'.outNbrs w) Ov
        rw [hD'reg w, hdeg_eq1 w hw] at h1; omega)
    · obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp (hsurj.symm ▸ ha)
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp (hsurj.symm ▸ hb)
      set t := (ib.val + 5 - ia.val) % 5
      refine ⟨t, fun k => cyc ⟨(ia.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩,
        by simp [Nat.mod_eq_of_lt ia.isLt],
        by apply congrArg cyc; apply Fin.ext; dsimp [t]; have := ia.isLt; have := ib.isLt; omega,
        fun k => hsurj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), fun k => ?_⟩
      have heq : (⟨(ia.val + k.succ.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          ⟨(((ia.val + k.castSucc.val) % 5) + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [Nat.mod_add_mod, add_assoc]
      dsimp only; rw [heq]; exact hcadj ⟨(ia.val + k.castSucc.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hAcyc5 : ∀ v ∈ Finset.univ.filter (fun v : Fin n => (D'.kOutBall 2 v).card < 2 * 5),
      ∃ zstar ∈ D'.kOutBall 2 v \ D'.outNbrs v, ∀ z ∈ D'.kOutBall 2 v \ D'.outNbrs v, D'.adj zstar z = false := by
    intro v hv
    have hlt10 : (D'.kOutBall 2 v).card < 10 := (Finset.mem_filter.mp hv).2
    have hsp := Finset.card_sdiff_add_card_eq_card (hO_sub_H2 v); rw [hD'reg v] at hsp
    have hpos : 0 < (D'.kOutBall 2 v \ D'.outNbrs v).card := by
      obtain ⟨a0, ha0⟩ : (D'.outNbrs v).Nonempty := Finset.card_pos.mp (by rw [hD'reg v]; omega)
      have ha0_not : a0 ∉ D'.outNbrs a0 := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [D'.irrefl] at this; cases this
      have hlt5 : (D'.outNbrs a0 ∩ D'.outNbrs v).card < 5 := by
        have hss : D'.outNbrs a0 ∩ D'.outNbrs v ⊂ D'.outNbrs v :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
            fun heq => ha0_not (Finset.mem_inter.mp (heq.symm ▸ ha0)).1⟩
        have hlt := Finset.card_lt_card hss; rw [hD'reg v] at hlt; exact hlt
      have h2 := Finset.card_inter_add_card_sdiff (D'.outNbrs a0) (D'.outNbrs v)
      rw [hD'reg a0, (hHub5 v hv).2.1 a0 ha0] at h2; omega
    exact hsmall_sink _ (Finset.card_pos.mp hpos) (by omega)
  have hres := (omegaTwin_allDelta_regularHub_ch4_closure hn le_rfl D' hD'free hD'reg hHub5).2.1 hAcyc5
  refine ⟨hres.1.trans ?_, hres.2⟩
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    omegaTwin_unif_and_evenQ_cs_bridge.2.2.2.2 D' D hsub i j

end DATG.Capstone
