/-
  LeanCH/DATG/BirkhoffLeakageAndReverseExpansion.lean
  Stage `§5.30` Modular Leaf Module #1 (Module 48) — Frontier III (`Gates 12 & 13`):
  Exact Transitive-Leakage Cancellation & `(MASTER-LEAK)` Identities, `Cob_0` Slack
  Elimination & Doubly-Stochastic `W_{c_3}`, All-`n` `c_3^{min}` / `L^1`-Deviation /
  `tr(S^4)` Spectral Regular Closure, Regular & Rotational `Tilted-Birkhoff-Cob`
  Rank-1 Tensor Composition (closing ALL `T_{2m+1}^{rot}[TT_k]`), Generic Reverse
  `B_x`-Expansion & Global `c_3` Variance Floor, Dual Unconditional All-`k` Closed-Form
  Closure of `T_{3k+2}^{noD}` (Gate 12 AND Gate 13!), and Minimal-Violator
  Double-Coverage Core (`N_1(I^*) = ∅`) + Strict Reverse Super-Hall (`V72` / Wave 14 S1):

  - **Part 1 — Transitive-Leakage Identities, Conservation Law, `(MASTER-LEAK)`,
      `Cob_0` Slack Elimination, & Doubly-Stochastic `W_{c_3}` (`Thms 2.1–2.2`):**
    `transLeakage`, `IsTiltedRowColBalanced`, `IsBirkhoffTournamentFlow`,
    `tiltedBirkhoff_transitiveLeakage_exact_identity`,
    `cob0_slack_elimination_of_c3_pos`, `regular_c3_matrix_doublyStochastic`.
  - **Part 2 — Zero-Potential Gate 12 Bridge, All-`n` `c_3^{min}` / `L^1`-Deviation /
      `tr(S^4)` Spectral Regular Closure, & Blowup Composition (`Thms 4.1–4.2`):**
    `zeroPotential_coboundary_implies_nonEulerian_gate12`, `skewAdjMat`,
    `regular_unif_c3min_L1_and_trS4_spectral_closure`,
    `regularBirkhoffCob_blowup_composition`, `rotTournament`, `transTournament`,
    `rotational_stepM_zeroLeakage`,
    `rotational_zeroLeakage_tiltedBirkhoff_tensor_composition`,
    `rotational_blowup_TTk_tiltedBirkhoff_closure`.
  - **Part 3 — Generic Reverse `B_x`-Expansion, Dual All-`k` Closure of `T_{3k+2}^{noD}`,
      & Minimal-Violator Double-Coverage / Super-Hall (`Thms 5.1–5.2, 6.1`):**
    `regular_reverse_Bx_expansion_and_Bv_half_floor`,
    `t3k2NoD`, `t3k2NoD_isRegularTournament_and_B0_deficiency`,
    `t3k2NoD_dual_closedForm_GT_FPM_and_unifCob`,
    `minimal_violator_doubleCoverage_c3Floor_and_superHall`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.NonAbelianCayleyHodgeTutte

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Transitive-Leakage Identities, Global Conservation, `(MASTER-LEAK)`,
             `Cob_0` Slack Elimination, & Doubly-Stochastic `W_{c_3}`
    ========================================================================== -/

/-- Transitive-triangle leakage on arc `(x → y)` of a 1-cochain `w : Fin n → Fin n → ℝ`:
    `Leak_{xy}(w) := ∑_{z ∈ O(x) ∩ O(y)} w_{yz} + ∑_{z ∈ I(x) ∩ I(y)} w_{zx}`. -/
def transLeakage {n : ℕ} (T : OrientedDigraph n) (w : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) +
  (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then w z x else 0)

/-- Tilted Birkhoff row/column balance on arcs of `T`:
    `(w 1)_u = β (1 - θ_u)` and `(wᵀ 1)_v = β (1 + θ_v)` for all `u, v : Fin n`. -/
def IsTiltedRowColBalanced {n : ℕ} (T : OrientedDigraph n) (β : ℝ) (θ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) : Prop :=
  (∀ u : Fin n, (∑ v : Fin n, if T.adj u v = true then w u v else 0) = β * (1 - θ u)) ∧
  (∀ v : Fin n, (∑ u : Fin n, if T.adj u v = true then w u v else 0) = β * (1 + θ v))

/-- Doubly-stochastic tournament circulation `W ∈ F(T)`: `W ≥ 0` and `(W 1)_u = (Wᵀ 1)_v = 1` on arcs. -/
def IsBirkhoffTournamentFlow {n : ℕ} (T : OrientedDigraph n) (W : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v : Fin n, 0 ≤ W u v) ∧ IsTiltedRowColBalanced T 1 (fun _ => 0) W

private lemma tournament_deg_add_eq {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T) (v : Fin n) :
    T.outDeg v + T.inDeg v = n - 1 := by
  have hdj : Disjoint (T.outNbrs v) (T.inNbrs v) := Finset.disjoint_left.mpr fun u h1 h2 => by
    have := T.antisymm v u (Finset.mem_filter.mp h1).2
    rw [(Finset.mem_filter.mp h2).2] at this; cases this
  change (T.outNbrs v).card + (T.inNbrs v).card = n - 1
  rw [← Finset.card_union_of_disjoint hdj]
  have hu : T.outNbrs v ∪ T.inNbrs v = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (h | h) <;> refine ⟨fun heq => (by subst heq; rw [T.irrefl] at h; cases h), trivial⟩
    · rintro ⟨hne, _⟩
      rcases hT v u (Ne.symm hne) with h | h
      · exact Or.inl h
      · exact Or.inr h
  rw [hu, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

private lemma tournament_sum_outDeg_eq_half {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T) :
    2 * (∑ v : Fin n, T.outDeg v) = n * (n - 1) := by
  have hIO : ∑ v : Fin n, T.outDeg v = ∑ v : Fin n, T.inDeg v := by
    simp only [OrientedDigraph.outDeg, OrientedDigraph.inDeg, OrientedDigraph.outNbrs,
      OrientedDigraph.inNbrs, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : (∑ v : Fin n, T.outDeg v) + (∑ v : Fin n, T.inDeg v) = n * (n - 1) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [tournament_deg_add_eq T hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private lemma mod_eq_zero_of_lt_two_mul {M x : ℕ} (hx0 : 0 < x) (hx2 : x < 2 * M)
    (hmod : x % M = 0) : x = M := by
  have hdiv := Nat.div_add_mod x M
  rw [hmod, add_zero] at hdiv
  have hq0 : x / M ≠ 0 := by intro h; rw [h, mul_zero] at hdiv; omega
  have hq2 : x / M < 2 := by
    by_contra h; push Not at h
    have : 2 * M ≤ M * (x / M) := by nlinarith
    rw [hdiv] at this; omega
  generalize hq : x / M = q at hq0 hq2 hdiv
  have hq1 : q = 1 := by omega
  rw [hq1, mul_one] at hdiv; exact hdiv.symm

private lemma mod_sub_of_ge {M x : ℕ} (h1 : M ≤ x) (h2 : x < 2 * M) : x % M = x - M := by
  have heq : x = (x - M) + M := by omega
  calc x % M = ((x - M) + M) % M := congrArg (· % M) heq
    _ = (x - M) % M := Nat.add_mod_right _ _
    _ = x - M := Nat.mod_eq_of_lt (by omega)

private lemma mod_eq_of_add_mod_eq {M a b c : ℕ} (ha : a < M) (hb : b < M) (_hc : c < M)
    (hsum : (a + b) % M = c) : (a ≤ c ∧ b = c - a) ∨ (c < a ∧ b = M + c - a) := by
  by_cases h : a + b < M
  · rw [Nat.mod_eq_of_lt h] at hsum; left; omega
  · rw [mod_sub_of_ge (by omega) (by omega)] at hsum; right; omega

private lemma tournament_arc_sum_one {n : ℕ} (T : OrientedDigraph n) (hT : IsTournament T) :
    (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (1 : ℝ) else 0) =
      ((n * (n - 1) : ℕ) : ℝ) / 2 := by
  have hnat : ∑ x : Fin n, ∑ y : Fin n, (if T.adj x y = true then 1 else 0) = ∑ x : Fin n, T.outDeg x :=
    Finset.sum_congr rfl fun x _ => by rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
  have h2 := tournament_sum_outDeg_eq_half T hT
  have hR : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (1 : ℝ) else 0) =
      ((∑ x : Fin n, T.outDeg x : ℕ) : ℝ) := by
    rw [← hnat]; push_cast; rfl
  have h2R : 2 * ((∑ x : Fin n, T.outDeg x : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-- **Exact Transitive-Leakage Identities, Global Non-Regular Conservation Law, &
    Regular Centered-Leakage Master Identity (`MASTER-LEAK`, `V72` Thm 2.1):**
    For EVERY finite tournament `T` on `n` vertices and ANY tilted Birkhoff 1-cochain `w`
    (`(w 1)_u = β (1 - θ_u)`, `(wᵀ 1)_v = β (1 + θ_v)`):
    1. **Exact Pointwise Identity (`Eq. 1.1`):**
       `(Δ₁^{cyc} w)_{xy} = β (2 + θ_x - θ_y) + c₃(x, y) w_{xy} - Leak_{xy}(w)` for every `x → y`.
    2. **Exact Coboundary Objective (`Eq. 1.2`):**
       `Obj_cob(w, θ) = ⟨c₃, w⟩ + ∑_{x→y} max(Leak_{xy}(w) - c₃(x, y) w_{xy} - (β - 1)(2 + θ_x - θ_y), 0)`.
    3. **Global Non-Regular Transitive-Leakage Conservation Law:**
       `∑_{x→y} Leak_{xy}(w) = ∑_{a→b} (d⁻(a) + d⁺(b) - 2 c₃(a, b)) w_{ab}`
       `= β n (n - 1) + β ∑_v (d⁺(v) - d⁻(v)) θ_v - 2 ⟨c₃, w⟩`.
    4. **Regular Centered-Leakage Master Identity (`MASTER-LEAK`):**
       For regular `T` (`T.DoublyRegular r`), `W ∈ F(T)`, and `β ≥ 1` with `τ := 2 (1 - 1 / β)`:
       `Obj_cob(β W, 0) - C(n, 2) = (β / 2) ∑_{x→y} (|Leak_{xy}(W) - τ| - 2 min(max(Leak_{xy}(W) - τ, 0), c₃(x, y) W_{xy}))`. -/
theorem tiltedBirkhoff_transitiveLeakage_exact_identity {n : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (β : ℝ) (θ : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hBal : IsTiltedRowColBalanced T β θ w) :
    -- (1) Exact pointwise identity (`Eq. 1.1`)
    (∀ x y : Fin n, T.adj x y = true →
      cyclicCoboundaryLaplacian T w x y =
        β * (2 + θ x - θ y) + (tournamentC3Count T x y : ℝ) * w x y - transLeakage T w x y) ∧
    -- (2) Exact coboundary objective (`Eq. 1.2`)
    (cyclicCoboundaryDualVal T w θ =
      (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (tournamentC3Count T x y : ℝ) * w x y else 0) +
      (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
        max (transLeakage T w x y - (tournamentC3Count T x y : ℝ) * w x y - (β - 1) * (2 + θ x - θ y)) 0 else 0)) ∧
    -- (3) Global non-regular transitive-leakage conservation law
    ((∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) =
      (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
        ((T.inDeg a : ℝ) + (T.outDeg b : ℝ) - 2 * (tournamentC3Count T a b : ℝ)) * w a b else 0) ∧
     (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) =
      β * ((n * (n - 1) : ℕ) : ℝ) +
      β * (∑ v : Fin n, ((T.outDeg v : ℝ) - (T.inDeg v : ℝ)) * θ v) -
      2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * w a b else 0)) ∧
    -- (4) Regular centered-leakage master identity (`MASTER-LEAK`)
    (∀ (r : ℕ), T.DoublyRegular r → ∀ (W : Fin n → Fin n → ℝ), IsBirkhoffTournamentFlow T W →
      ∀ (β' : ℝ), 1 ≤ β' →
        let τ : ℝ := 2 * (1 - 1 / β')
        cyclicCoboundaryDualVal T (fun u v => β' * W u v) (fun _ => 0) - ((n * (n - 1) : ℕ) : ℝ) / 2 =
          (β' / 2) * ∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
            |transLeakage T W x y - τ| -
              2 * min (max (transLeakage T W x y - τ) 0) ((tournamentC3Count T x y : ℝ) * W x y)
          else 0) := by
  have hEq1 : ∀ x y : Fin n, T.adj x y = true →
      cyclicCoboundaryLaplacian T w x y =
        β * (2 + θ x - θ y) + (tournamentC3Count T x y : ℝ) * w x y - transLeakage T w x y := by
    intro x y hxy
    have h1 : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then w y z else 0) +
        (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
        ∑ z : Fin n, if T.adj y z = true then w y z else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hyz : T.adj y z = true
      · have hzx_ne : z ≠ x := fun h => by rw [h, T.antisymm x y hxy] at hyz; cases hyz
        rcases hT x z (Ne.symm hzx_ne) with hxz | hzx
        · simp [hyz, hxz, T.antisymm x z hxz]
        · simp [hyz, hzx, T.antisymm z x hzx]
      · simp [hyz]
    have h2 : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then w z x else 0) +
        (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then w z x else 0) =
        ∑ z : Fin n, if T.adj z x = true then w z x else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzx : T.adj z x = true
      · have hzy_ne : z ≠ y := fun h => by rw [h, T.antisymm x y hxy] at hzx; cases hzx
        rcases hT y z (Ne.symm hzy_ne) with hyz | hzy
        · simp [hzx, hyz, T.antisymm y z hyz]
        · simp [hzx, hzy, T.antisymm z y hzy]
      · simp [hzx]
    have hsplit : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then w y z + w z x else 0) =
        (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then w y z else 0) +
        (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then w z x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hrow := hBal.1 y
    have hcol := hBal.2 x
    unfold cyclicCoboundaryLaplacian transLeakage
    rw [hsplit]
    linarith
  have hEq2 : cyclicCoboundaryDualVal T w θ =
      (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (tournamentC3Count T x y : ℝ) * w x y else 0) +
      (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
        max (transLeakage T w x y - (tournamentC3Count T x y : ℝ) * w x y - (β - 1) * (2 + θ x - θ y)) 0 else 0) := by
    unfold cyclicCoboundaryDualVal
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : T.adj x y = true
    · rw [ite_eq_left hxy, ite_eq_left hxy, hEq1 x y hxy]
      congr 1; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy]
  have hCons1 : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
        ((T.inDeg a : ℝ) + (T.outDeg b : ℝ) - 2 * (tournamentC3Count T a b : ℝ)) * w a b else 0 := by
    have hsplit : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) =
        (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then w y z else 0) +
        (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then w z x else 0) := by
      unfold transLeakage
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : T.adj x y = true
      · simp only [hxy, true_and, ↓reduceIte]
      · simp [hxy]
    have hPart1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
          ((T.inDeg a : ℝ) - (tournamentC3Count T a b : ℝ)) * w a b else 0 := by
      calc ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
              (if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then w y z else 0)
          = ∑ y : Fin n, ∑ x : Fin n, ∑ z : Fin n,
              (if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then w y z else 0) := Finset.sum_comm
        _ = ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n,
              (if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then w y z else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
              ((T.inDeg a : ℝ) - (tournamentC3Count T a b : ℝ)) * w a b else 0 := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases hab : T.adj a b = true
              · simp only [hab, and_true, ↓reduceIte]
                have hcnt : (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then (1 : ℝ) else 0) +
                    (tournamentC3Count T a b : ℝ) = (T.inDeg a : ℝ) := by
                  simp only [tournamentC3Count, OrientedDigraph.inDeg, OrientedDigraph.inNbrs,
                    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hxa : T.adj x a = true
                  · have hxb_ne : x ≠ b := fun h => by rw [h, T.antisymm a b hab] at hxa; cases hxa
                    rcases hT x b hxb_ne with hxb | hbx
                    · simp [hxa, hxb, T.antisymm x b hxb]
                    · simp [hxa, hbx, T.antisymm b x hbx]
                  · simp [hxa]
                have hfac : (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then w a b else 0) =
                    (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then (1 : ℝ) else 0) * w a b := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
                rw [hfac, show (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then (1 : ℝ) else 0) =
                    (T.inDeg a : ℝ) - (tournamentC3Count T a b : ℝ) by linarith]
              · simp [hab]
    have hPart2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then w z x else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
          ((T.outDeg b : ℝ) - (tournamentC3Count T a b : ℝ)) * w a b else 0 := by
      calc ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
              (if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then w z x else 0)
          = ∑ x : Fin n, ∑ z : Fin n, ∑ y : Fin n,
              (if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then w z x else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n,
              (if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then w z x else 0) := Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
              ((T.outDeg b : ℝ) - (tournamentC3Count T a b : ℝ)) * w a b else 0 := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases hab : T.adj a b = true
              · simp only [hab, true_and, ↓reduceIte]
                have hcnt : (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then (1 : ℝ) else 0) +
                    (tournamentC3Count T a b : ℝ) = (T.outDeg b : ℝ) := by
                  simp only [tournamentC3Count, OrientedDigraph.outDeg, OrientedDigraph.outNbrs,
                    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  by_cases hby : T.adj b y = true
                  · have hya_ne : y ≠ a := fun h => by rw [h, T.antisymm a b hab] at hby; cases hby
                    rcases hT a y (Ne.symm hya_ne) with hay | hya
                    · simp [hby, hay, T.antisymm a y hay]
                    · simp [hby, hya, T.antisymm y a hya]
                  · simp [hby]
                have hfac : (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then w a b else 0) =
                    (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then (1 : ℝ) else 0) * w a b := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
                rw [hfac, show (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then (1 : ℝ) else 0) =
                    (T.outDeg b : ℝ) - (tournamentC3Count T a b : ℝ) by linarith]
              · simp [hab]
    rw [hsplit, hPart1, hPart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  have hCons2 : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) =
      β * ((n * (n - 1) : ℕ) : ℝ) +
      β * (∑ v : Fin n, ((T.outDeg v : ℝ) - (T.inDeg v : ℝ)) * θ v) -
      2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * w a b else 0) := by
    rw [hCons1]
    have hsplit : (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
          ((T.inDeg a : ℝ) + (T.outDeg b : ℝ) - 2 * (tournamentC3Count T a b : ℝ)) * w a b else 0) =
        (∑ a : Fin n, (T.inDeg a : ℝ) * (∑ b : Fin n, if T.adj a b = true then w a b else 0)) +
        (∑ b : Fin n, (T.outDeg b : ℝ) * (∑ a : Fin n, if T.adj a b = true then w a b else 0)) -
        2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * w a b else 0) := by
      have hA : (∑ a : Fin n, (T.inDeg a : ℝ) * (∑ b : Fin n, if T.adj a b = true then w a b else 0)) =
          ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (T.inDeg a : ℝ) * w a b else 0 :=
        Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      have hB : (∑ b : Fin n, (T.outDeg b : ℝ) * (∑ a : Fin n, if T.adj a b = true then w a b else 0)) =
          ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (T.outDeg b : ℝ) * w a b else 0 := by
        calc ∑ b : Fin n, (T.outDeg b : ℝ) * (∑ a : Fin n, if T.adj a b = true then w a b else 0)
            = ∑ b : Fin n, ∑ a : Fin n, if T.adj a b = true then (T.outDeg b : ℝ) * w a b else 0 :=
                Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          _ = _ := Finset.sum_comm
      have hC : 2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * w a b else 0) =
          ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then 2 * (tournamentC3Count T a b : ℝ) * w a b else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hsplit]
    simp_rw [hBal.1, hBal.2]
    have hdeg_tot : ∑ v : Fin n, ((T.inDeg v : ℝ) + (T.outDeg v : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) := by
      have hnat : ∑ v : Fin n, (T.inDeg v + T.outDeg v) = n * (n - 1) := by
        have h1 : ∀ v : Fin n, T.inDeg v + T.outDeg v = n - 1 := fun v => by
          have := tournament_deg_add_eq T hT v; omega
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast hnat
    have hcomb : (∑ a : Fin n, (T.inDeg a : ℝ) * (β * (1 - θ a))) +
        (∑ b : Fin n, (T.outDeg b : ℝ) * (β * (1 + θ b))) =
        β * (∑ v : Fin n, ((T.inDeg v : ℝ) + (T.outDeg v : ℝ))) +
        β * (∑ v : Fin n, ((T.outDeg v : ℝ) - (T.inDeg v : ℝ)) * θ v) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hcomb, hdeg_tot]
  refine ⟨hEq1, hEq2, ⟨hCons1, hCons2⟩, ?_⟩
  -- Part (4): Regular Centered-Leakage Master Identity (`MASTER-LEAK`)!
  intro r hreg W hW β' hβ' τ
  have hβ'_pos : 0 < β' := by linarith
  have hβ'_ne : β' ≠ 0 := ne_of_gt hβ'_pos
  have hBal_W : IsTiltedRowColBalanced T β' (fun _ => 0) (fun u v => β' * W u v) := by
    constructor
    · intro u
      have h1 : (∑ v : Fin n, if T.adj u v = true then β' * W u v else 0) =
          β' * (∑ v : Fin n, if T.adj u v = true then W u v else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [h1, hW.2.1 u]; ring
    · intro v
      have h1 : (∑ u : Fin n, if T.adj u v = true then β' * W u v else 0) =
          β' * (∑ u : Fin n, if T.adj u v = true then W u v else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [h1, hW.2.2 v]; ring
  -- Re-invoke parts (2) & (3) on `(β' * W, 0)` using local helpers!
  have hLeak_scale : ∀ x y : Fin n, transLeakage T (fun u v => β' * W u v) x y = β' * transLeakage T W x y := by
    intro x y; unfold transLeakage
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  -- Prove `Eq. 1.2` and conservation directly for `β' * W` by instantiating the same algebra:
  have hObj_scale : cyclicCoboundaryDualVal T (fun u v => β' * W u v) (fun _ => 0) =
      β' * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (tournamentC3Count T x y : ℝ) * W x y else 0) +
      β' * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
        max (transLeakage T W x y - (tournamentC3Count T x y : ℝ) * W x y - τ) 0 else 0) := by
    have hLap_W : ∀ x y : Fin n, T.adj x y = true →
        cyclicCoboundaryLaplacian T (fun u v => β' * W u v) x y =
          β' * (2 + (tournamentC3Count T x y : ℝ) * W x y - transLeakage T W x y) := by
      intro x y hxy
      have h1 : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then W y z else 0) +
          (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then W y z else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have heq : (∑ z : Fin n, ((if T.adj y z = true ∧ T.adj z x = true then W y z else 0) +
            (if T.adj x z = true ∧ T.adj y z = true then W y z else 0))) =
            ∑ z : Fin n, if T.adj y z = true then W y z else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hyz : T.adj y z = true
          · have hzx_ne : z ≠ x := fun h => by rw [h, T.antisymm x y hxy] at hyz; cases hyz
            rcases hT x z (Ne.symm hzx_ne) with hxz | hzx
            · simp [hyz, hxz, T.antisymm x z hxz]
            · simp [hyz, hzx, T.antisymm z x hzx]
          · simp [hyz]
        rw [heq, hW.2.1 y]; ring
      have h2 : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then W z x else 0) +
          (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then W z x else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have heq : (∑ z : Fin n, ((if T.adj y z = true ∧ T.adj z x = true then W z x else 0) +
            (if T.adj z x = true ∧ T.adj z y = true then W z x else 0))) =
            ∑ z : Fin n, if T.adj z x = true then W z x else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzx : T.adj z x = true
          · have hzy_ne : z ≠ y := fun h => by rw [h, T.antisymm x y hxy] at hzx; cases hzx
            rcases hT y z (Ne.symm hzy_ne) with hyz | hzy
            · simp [hzx, hyz, T.antisymm y z hyz]
            · simp [hzx, hzy, T.antisymm z y hzy]
          · simp [hzx]
        rw [heq, hW.2.2 x]; ring
      unfold cyclicCoboundaryLaplacian transLeakage
      have hsc : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then β' * W y z + β' * W z x else 0) =
          β' * ((∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then W y z else 0) +
                (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then W z x else 0)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have hsum_eq : (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then W y z else 0) +
          (∑ z : Fin n, if T.adj y z = true ∧ T.adj z x = true then W z x else 0) =
          2 - ((∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then W y z else 0) +
               (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then W z x else 0)) := by linarith
      rw [hsc, hsum_eq]; ring
    unfold cyclicCoboundaryDualVal
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : T.adj x y = true
        · rw [ite_eq_left hxy, ite_eq_left hxy, hLap_W x y hxy]
          have harg : 2 + (0 : ℝ) - 0 - β' * (2 + (tournamentC3Count T x y : ℝ) * W x y - transLeakage T W x y) =
              β' * (transLeakage T W x y - (tournamentC3Count T x y : ℝ) * W x y - τ) := by
            dsimp only [τ]; field_simp [hβ'_ne]; ring
          rw [harg, mul_max_of_nonneg _ _ hβ'_pos.le, mul_zero]
        · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
  -- Regular conservation for `W` (`β = 1, θ = 0`): `2 ⟨c_3, W⟩ = n(n - 1) - ∑_{x→y} Leak_{xy}(W)`!
  have hCons_W : 2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * W a b else 0) =
      ((n * (n - 1) : ℕ) : ℝ) - ∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T W x y else 0 := by
    have hSumLeak : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T W x y else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
          ((T.inDeg a : ℝ) + (T.outDeg b : ℝ) - 2 * (tournamentC3Count T a b : ℝ)) * W a b else 0 := by
      -- Reuse identical double-counting for `W`:
      have hsp : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T W x y else 0) =
          (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then W y z else 0) +
          (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then W z x else 0) := by
        unfold transLeakage; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by
            by_cases hxy : T.adj x y = true <;> simp [hxy]
      have hP1 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then W y z else 0) =
          ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
            ((T.inDeg a : ℝ) - (tournamentC3Count T a b : ℝ)) * W a b else 0 := by
        calc _ = ∑ y : Fin n, ∑ x : Fin n, ∑ z : Fin n,
                (if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then W y z else 0) := Finset.sum_comm
          _ = ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n,
                (if T.adj x y = true ∧ T.adj x z = true ∧ T.adj y z = true then W y z else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                by_cases hab : T.adj a b = true
                · simp only [hab, and_true, ↓reduceIte]
                  have hcnt : (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then (1 : ℝ) else 0) +
                      (tournamentC3Count T a b : ℝ) = (T.inDeg a : ℝ) := by
                    simp only [tournamentC3Count, OrientedDigraph.inDeg, OrientedDigraph.inNbrs,
                      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
                    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
                    by_cases hxa : T.adj x a = true
                    · have hxb_ne : x ≠ b := fun h => by rw [h, T.antisymm a b hab] at hxa; cases hxa
                      rcases hT x b hxb_ne with hxb | hbx
                      · simp [hxa, hxb, T.antisymm x b hxb]
                      · simp [hxa, hbx, T.antisymm b x hbx]
                    · simp [hxa]
                  have hfac : (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then W a b else 0) =
                      (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then (1 : ℝ) else 0) * W a b := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
                  rw [hfac, show (∑ x : Fin n, if T.adj x a = true ∧ T.adj x b = true then (1 : ℝ) else 0) =
                      (T.inDeg a : ℝ) - (tournamentC3Count T a b : ℝ) by linarith]
                · simp [hab]
      have hP2 : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then W z x else 0) =
          ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
            ((T.outDeg b : ℝ) - (tournamentC3Count T a b : ℝ)) * W a b else 0 := by
        calc _ = ∑ x : Fin n, ∑ z : Fin n, ∑ y : Fin n,
                (if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then W z x else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n,
                (if T.adj x y = true ∧ T.adj z x = true ∧ T.adj z y = true then W z x else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                by_cases hab : T.adj a b = true
                · simp only [hab, true_and, ↓reduceIte]
                  have hcnt : (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then (1 : ℝ) else 0) +
                      (tournamentC3Count T a b : ℝ) = (T.outDeg b : ℝ) := by
                    simp only [tournamentC3Count, OrientedDigraph.outDeg, OrientedDigraph.outNbrs,
                      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
                    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
                    by_cases hby : T.adj b y = true
                    · have hya_ne : y ≠ a := fun h => by rw [h, T.antisymm a b hab] at hby; cases hby
                      rcases hT a y (Ne.symm hya_ne) with hay | hya
                      · simp [hby, hay, T.antisymm a y hay]
                      · simp [hby, hya, T.antisymm y a hya]
                    · simp [hby]
                  have hfac : (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then W a b else 0) =
                      (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then (1 : ℝ) else 0) * W a b := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
                  rw [hfac, show (∑ y : Fin n, if T.adj b y = true ∧ T.adj a y = true then (1 : ℝ) else 0) =
                      (T.outDeg b : ℝ) - (tournamentC3Count T a b : ℝ) by linarith]
                · simp [hab]
      rw [hsp, hP1, hP2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have hdeg_W : (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then ((T.inDeg a : ℝ) + (T.outDeg b : ℝ)) * W a b else 0) =
        ((n * (n - 1) : ℕ) : ℝ) := by
      have hA : (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (T.inDeg a : ℝ) * W a b else 0) =
          ∑ a : Fin n, (T.inDeg a : ℝ) := Finset.sum_congr rfl fun a _ => by
        have h1 : (∑ b : Fin n, if T.adj a b = true then (T.inDeg a : ℝ) * W a b else 0) =
            (T.inDeg a : ℝ) * (∑ b : Fin n, if T.adj a b = true then W a b else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        rw [h1, hW.2.1 a]; ring
      have hB : (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (T.outDeg b : ℝ) * W a b else 0) =
          ∑ b : Fin n, (T.outDeg b : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by
          have h1 : (∑ a : Fin n, if T.adj a b = true then (T.outDeg b : ℝ) * W a b else 0) =
              (T.outDeg b : ℝ) * (∑ a : Fin n, if T.adj a b = true then W a b else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          rw [h1, hW.2.2 b]; ring
      have hsum_add : (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then ((T.inDeg a : ℝ) + (T.outDeg b : ℝ)) * W a b else 0) =
          (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (T.inDeg a : ℝ) * W a b else 0) +
          (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (T.outDeg b : ℝ) * W a b else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hsum_add, hA, hB, ← Finset.sum_add_distrib]
      have hnat : ∑ v : Fin n, (T.inDeg v + T.outDeg v) = n * (n - 1) := by
        have h1 : ∀ v : Fin n, T.inDeg v + T.outDeg v = n - 1 := fun v => by
          have := tournament_deg_add_eq T hT v; omega
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast hnat
    have hsplit2 : (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then
          ((T.inDeg a : ℝ) + (T.outDeg b : ℝ) - 2 * (tournamentC3Count T a b : ℝ)) * W a b else 0) =
        (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then ((T.inDeg a : ℝ) + (T.outDeg b : ℝ)) * W a b else 0) -
        2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * W a b else 0) := by
      have h2 : 2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * W a b else 0) =
          ∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then 2 * (tournamentC3Count T a b : ℝ) * W a b else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    linarith
  -- Pointwise algebraic identity: for all `L, τ ∈ ℝ` and `b ≥ 0`,
  -- `τ - L + 2 * max(L - τ - b, 0) = |L - τ| - 2 * min(max(L - τ, 0), b)`!
  have hpt_id : ∀ (L b : ℝ), 0 ≤ b →
      τ - L + 2 * max (L - τ - b) 0 = |L - τ| - 2 * min (max (L - τ) 0) b := by
    intro L b hb
    rcases le_total L τ with hL | hL
    · rw [abs_of_nonpos (by linarith), show max (L - τ - b) 0 = 0 from max_eq_right (by linarith),
        show max (L - τ) 0 = 0 from max_eq_right (by linarith), min_eq_left hb]; ring
    · rw [abs_of_nonneg (by linarith), show max (L - τ) 0 = L - τ from max_eq_left (by linarith)]
      rcases le_total (L - τ) b with hLb | hLb
      · rw [show max (L - τ - b) 0 = 0 from max_eq_right (by linarith), min_eq_left hLb]; ring
      · rw [show max (L - τ - b) 0 = L - τ - b from max_eq_left (by linarith), min_eq_right hLb]; ring
  have htau_sum : (β' / 2) * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then τ else 0) =
      (β' - 1) * (((n * (n - 1) : ℕ) : ℝ) / 2) := by
    have hfac : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then τ else 0) =
        τ * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hfac, tournament_arc_sum_one T hT]
    dsimp only [τ]; field_simp [hβ'_ne]
  have hLHS : cyclicCoboundaryDualVal T (fun u v => β' * W u v) (fun _ => 0) - ((n * (n - 1) : ℕ) : ℝ) / 2 =
      (β' / 2) * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
        τ - transLeakage T W x y + 2 * max (transLeakage T W x y - τ - (tournamentC3Count T x y : ℝ) * W x y) 0
      else 0) := by
    have hsplit3 : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
          τ - transLeakage T W x y + 2 * max (transLeakage T W x y - τ - (tournamentC3Count T x y : ℝ) * W x y) 0
        else 0) =
        (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then τ else 0) -
        (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T W x y else 0) +
        2 * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
          max (transLeakage T W x y - (tournamentC3Count T x y : ℝ) * W x y - τ) 0 else 0) := by
      have h2 : 2 * (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
            max (transLeakage T W x y - (tournamentC3Count T x y : ℝ) * W x y - τ) 0 else 0) =
          ∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
            2 * max (transLeakage T W x y - τ - (tournamentC3Count T x y : ℝ) * W x y) 0 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
            split_ifs
            · congr 2; ring
            · ring
      rw [h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hsplit3, mul_add, mul_sub, htau_sum, hObj_scale]
    have hCons_sc := congrArg (fun t : ℝ => (β' / 2) * t) hCons_W
    linarith
  rw [hLHS]; congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : T.adj x y = true
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    exact hpt_id (transLeakage T W x y) ((tournamentC3Count T x y : ℝ) * W x y)
      (mul_nonneg (Nat.cast_nonneg _) (hW.1 x y))
  · rw [ite_eq_right hxy, ite_eq_right hxy]

/-- **`Cob_0` Exact Slack-Elimination Theorem (`V72` Thm 2.2(3)):**
    On EVERY oriented digraph `T` where every arc lies in at least one directed 3-cycle
    (`c₃(e) ≥ 1`, including every regular tournament on `n ≥ 3`):
    1. Replacing `w_{uv}` by `w̃_{uv} := w_{uv} + max(2 - (Δ₁^{cyc} w)_{uv}, 0) / c₃(u, v)`
       produces a zero-slack (`Δ₁^{cyc} w̃ ≥ 2`) nonnegative 1-cochain with IDENTICAL cost
       `⟨c₃, w̃⟩ = Obj_cob(w, 0)`.
    2. Consequently, for EVERY `x ≥ 0` obeying `(Δ₁^{cyc} x)_{uv} ≤ c₃(u, v)` on all arcs
       (equivalently `(I + 2 P_{G_T}) x ≤ 1`, with ZERO box cap `x ≤ 1`!),
       `2 ∑_{u→v} x_{uv} ≤ Obj_cob(w, 0)`! -/
theorem cob0_slack_elimination_of_c3_pos {n : ℕ} (T : OrientedDigraph n)
    (hc3_pos : ∀ u v : Fin n, T.adj u v = true → 1 ≤ tournamentC3Count T u v)
    (w : Fin n → Fin n → ℝ) (hw : ∀ u v : Fin n, 0 ≤ w u v) :
    let wTilde : Fin n → Fin n → ℝ := fun u v =>
      if T.adj u v = true then
        w u v + max (2 - cyclicCoboundaryLaplacian T w u v) 0 / (tournamentC3Count T u v : ℝ)
      else 0
    (∀ u v : Fin n, 0 ≤ wTilde u v) ∧
    (∀ u v : Fin n, T.adj u v = true → 2 ≤ cyclicCoboundaryLaplacian T wTilde u v) ∧
    (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wTilde u v else 0) =
      cyclicCoboundaryDualVal T w (fun _ => 0) ∧
    (∀ x : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ x u v) →
      (∀ u v, T.adj u v = true → cyclicCoboundaryLaplacian T x u v ≤ (tournamentC3Count T u v : ℝ)) →
      2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then x u v else 0) ≤
        cyclicCoboundaryDualVal T w (fun _ => 0)) := by
  intro wTilde
  have hwTilde_nn : ∀ u v : Fin n, 0 ≤ wTilde u v := fun u v => by
    dsimp only [wTilde]; split_ifs
    · exact add_nonneg (hw u v) (div_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
    · exact le_rfl
  have hwTilde_ge : ∀ u v : Fin n, T.adj u v = true → w u v ≤ wTilde u v := fun u v huv => by
    dsimp only [wTilde]; rw [ite_eq_left huv]
    linarith [div_nonneg (le_max_right (2 - cyclicCoboundaryLaplacian T w u v) 0) (Nat.cast_nonneg (α := ℝ) (tournamentC3Count T u v))]
  have hcov : ∀ u v : Fin n, T.adj u v = true → 2 ≤ cyclicCoboundaryLaplacian T wTilde u v := by
    intro u v huv
    have hcpos : (0 : ℝ) < (tournamentC3Count T u v : ℝ) := by exact_mod_cast hc3_pos u v huv
    unfold cyclicCoboundaryLaplacian
    have hdiag : (tournamentC3Count T u v : ℝ) * wTilde u v =
        (tournamentC3Count T u v : ℝ) * w u v + max (2 - cyclicCoboundaryLaplacian T w u v) 0 := by
      dsimp only [wTilde]; rw [ite_eq_left huv]; field_simp [ne_of_gt hcpos]
    have hoff : (∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then w v z + w z u else 0) ≤
        ∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then wTilde v z + wTilde z u else 0 :=
      Finset.sum_le_sum fun z _ => by
        split_ifs with hz
        · exact add_le_add (hwTilde_ge v z hz.1) (hwTilde_ge z u hz.2)
        · exact le_rfl
    have hmax := le_max_left (2 - cyclicCoboundaryLaplacian T w u v) 0
    unfold cyclicCoboundaryLaplacian at hdiag hmax
    linarith
  have hcost : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wTilde u v else 0) =
      cyclicCoboundaryDualVal T w (fun _ => 0) := by
    unfold cyclicCoboundaryDualVal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : T.adj u v = true
    · have hcpos : (0 : ℝ) < (tournamentC3Count T u v : ℝ) := by exact_mod_cast hc3_pos u v huv
      simp only [huv, ↓reduceIte, wTilde, add_zero, sub_zero]
      field_simp [ne_of_gt hcpos]
    · simp [huv]
  refine ⟨hwTilde_nn, hcov, hcost, fun x hx_nn hx_lap => ?_⟩
  -- Self-adjointness of `cyclicCoboundaryLaplacian` on arcs: `⟨Δ₁ w̃, x⟩ = ⟨w̃, Δ₁ x⟩`!
  have hsymm : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then cyclicCoboundaryLaplacian T wTilde u v * x u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then wTilde u v * cyclicCoboundaryLaplacian T x u v else 0 := by
    have h1 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then cyclicCoboundaryLaplacian T wTilde u v * x u v else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wTilde u v * x u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde v z * x u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde z u * x u v else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : T.adj u v = true
      · simp only [huv, true_and, ↓reduceIte, cyclicCoboundaryLaplacian, add_mul, Finset.sum_mul]
        rw [add_assoc]; congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · simp [huv]
    have h2 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then wTilde u v * cyclicCoboundaryLaplacian T x u v else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wTilde u v * x u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde u v * x v z else 0) +
        (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde u v * x z u else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : T.adj u v = true
      · simp only [huv, true_and, ↓reduceIte, cyclicCoboundaryLaplacian, mul_add, Finset.mul_sum]
        have hd : wTilde u v * ((tournamentC3Count T u v : ℝ) * x u v) = (tournamentC3Count T u v : ℝ) * wTilde u v * x u v := by ring
        rw [hd, add_assoc]; congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · simp [huv]
    have hcyc1 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde v z * x u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde u v * x z u else 0 := by
      calc _ = ∑ v, ∑ u, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde v z * x u v else 0) := Finset.sum_comm
        _ = ∑ v, ∑ z, ∑ u, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde v z * x u v else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
              split_ifs <;> tauto
    have hcyc2 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde z u * x u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde u v * x v z else 0 := by
      calc _ = ∑ u, ∑ z, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde z u * x u v else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z, ∑ u, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then wTilde z u * x u v else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              split_ifs <;> tauto
    rw [h1, h2, hcyc1, hcyc2]; ring
  have hle1 : 2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then x u v else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then cyclicCoboundaryLaplacian T wTilde u v * x u v else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : T.adj u v = true
    · simp only [huv, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (hcov u v huv) (hx_nn u v)
    · simp [huv]
  have hle2 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then wTilde u v * cyclicCoboundaryLaplacian T x u v else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wTilde u v else 0 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      by_cases huv : T.adj u v = true
      · simp only [huv, ↓reduceIte]
        rw [mul_comm (tournamentC3Count T u v : ℝ) (wTilde u v)]
        exact mul_le_mul_of_nonneg_left (hx_lap u v huv) (hwTilde_nn u v)
      · simp [huv]
  linarith

/-- **Automatic Doubly-Stochastic `c₃`-Matrix Identity (`V72` Thm 2.2(4)):**
    On EVERY regular tournament `T` of order `n = 2 r + 1` (`r ≥ 1`), every vertex lies in
    exact `r (r + 1) / 2` directed 3-cycles, so
    `W_{c₃}(u, v) := (2 / (r (r + 1))) * c₃(u, v) * 1_{u → v}`
    is AUTOMATICALLY a doubly-stochastic tournament circulation `W_{c₃} ∈ F(T)` (zero Sinkhorn scaling!). -/
theorem regular_c3_matrix_doublyStochastic {n r : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (hreg : T.DoublyRegular r) (hr : 1 ≤ r) :
    (∀ x : Fin n, 2 * (∑ y ∈ T.outNbrs x, tournamentC3Count T x y) = r * (r + 1)) ∧
    (∀ x : Fin n, 2 * (∑ y ∈ T.inNbrs x, tournamentC3Count T y x) = r * (r + 1)) ∧
    IsBirkhoffTournamentFlow T (fun u v =>
      if T.adj u v = true then 2 * (tournamentC3Count T u v : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) else 0) := by
  have hout : ∀ x : Fin n, 2 * (∑ y ∈ T.outNbrs x, tournamentC3Count T x y) = r * (r + 1) := by
    intro x
    have hOcard : (T.outNbrs x).card = r := hreg.1 x
    -- For every `y ∈ O(x)`: `c₃(x, y) + |O(y) ∩ O(x)| = d⁺(y) = r`!
    have hsplit_y : ∀ y ∈ T.outNbrs x,
        tournamentC3Count T x y + (T.outNbrs y ∩ T.outNbrs x).card = r := fun y hy => by
      have hxy : T.adj x y = true := (Finset.mem_filter.mp hy).2
      have hsub_disj : Disjoint (Finset.univ.filter fun z => T.adj y z = true ∧ T.adj z x = true)
          (T.outNbrs y ∩ T.outNbrs x) := Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzx : T.adj z x = true := (Finset.mem_filter.mp h1).2.2
        have hxz : T.adj x z = true := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        rw [T.antisymm x z hxz] at hzx; cases hzx
      have hunion : (Finset.univ.filter fun z => T.adj y z = true ∧ T.adj z x = true) ∪
          (T.outNbrs y ∩ T.outNbrs x) = T.outNbrs y := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.outNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro hyz
          have hzx_ne : z ≠ x := fun h => by rw [h, T.antisymm x y hxy] at hyz; cases hyz
          rcases hT x z (Ne.symm hzx_ne) with hxz | hzx
          · exact Or.inr ⟨hyz, hxz⟩
          · exact Or.inl ⟨hyz, hzx⟩
      have hcard := congrArg Finset.card hunion
      have hy_deg : (T.outNbrs y).card = r := hreg.1 y
      rw [Finset.card_union_of_disjoint hsub_disj, hy_deg] at hcard
      exact hcard
    -- Double-counting internal arcs in `T[O(x)]`: `2 * ∑_{y ∈ O(x)} |O(y) ∩ O(x)| = r * (r - 1)`!
    have hint : 2 * (∑ y ∈ T.outNbrs x, (T.outNbrs y ∩ T.outNbrs x).card) = r * (r - 1) := by
      have h1 : (∑ y ∈ T.outNbrs x, (T.outNbrs y ∩ T.outNbrs x).card) =
          ∑ y ∈ T.outNbrs x, ∑ z ∈ T.outNbrs x, if T.adj y z = true then 1 else 0 :=
        Finset.sum_congr rfl fun y _ => by
          have heq : T.outNbrs y ∩ T.outNbrs x = (T.outNbrs x).filter fun z => T.adj y z = true := by
            ext z; simp [OrientedDigraph.outNbrs, and_comm]
          rw [heq, Finset.card_filter]
      rw [h1, two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hdiag : (∑ y ∈ T.outNbrs x, ((∑ z ∈ T.outNbrs x, if T.adj y z = true then 1 else 0) +
            ∑ z ∈ T.outNbrs x, if T.adj z y = true then 1 else 0)) =
          ∑ y ∈ T.outNbrs x, (r - 1) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← Finset.sum_add_distrib]
        have hpair : (∑ z ∈ T.outNbrs x, ((if T.adj y z = true then 1 else 0) +
              if T.adj z y = true then 1 else 0)) =
            ∑ z ∈ T.outNbrs x, if z ≠ y then 1 else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzy : z = y
          · subst hzy; simp [T.irrefl]
          · rcases hT y z (Ne.symm hzy) with h | h <;> simp [hzy, h, T.antisymm _ _ h]
        rw [hpair, ← Finset.card_filter]
        have hfilt : (T.outNbrs x).filter (fun z => z ≠ y) = (T.outNbrs x).erase y := by
          ext z; simp [Finset.mem_erase, and_comm]
        rw [hfilt, Finset.card_erase_of_mem hy, hOcard]
      rw [hdiag, Finset.sum_const, hOcard, smul_eq_mul]
    have hsum := Finset.sum_congr rfl hsplit_y
    rw [Finset.sum_add_distrib, Finset.sum_const, hOcard, smul_eq_mul] at hsum
    have hmul : 2 * (r * r) = r * (r - 1) + r * (r + 1) := by
      cases r with
      | zero => omega
      | succ m => simp; ring
    omega
  have hin : ∀ x : Fin n, 2 * (∑ y ∈ T.inNbrs x, tournamentC3Count T y x) = r * (r + 1) := by
    intro x
    have hIcard : (T.inNbrs x).card = r := hreg.2 x
    have hsplit_y : ∀ y ∈ T.inNbrs x,
        tournamentC3Count T y x + (T.inNbrs y ∩ T.inNbrs x).card = r := fun y hy => by
      have hyx : T.adj y x = true := (Finset.mem_filter.mp hy).2
      have hsub_disj : Disjoint (Finset.univ.filter fun z => T.adj x z = true ∧ T.adj z y = true)
          (T.inNbrs y ∩ T.inNbrs x) := Finset.disjoint_left.mpr fun z h1 h2 => by
        have hxz : T.adj x z = true := (Finset.mem_filter.mp h1).2.1
        have hzx : T.adj z x = true := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        rw [T.antisymm x z hxz] at hzx; cases hzx
      have hunion : (Finset.univ.filter fun z => T.adj x z = true ∧ T.adj z y = true) ∪
          (T.inNbrs y ∩ T.inNbrs x) = T.inNbrs y := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h1⟩ | ⟨h1, _⟩) <;> exact h1
        · intro hzy
          have hzx_ne : z ≠ x := fun h => by rw [h, T.antisymm y x hyx] at hzy; cases hzy
          rcases hT x z (Ne.symm hzx_ne) with hxz | hzx
          · exact Or.inl ⟨hxz, hzy⟩
          · exact Or.inr ⟨hzy, hzx⟩
      have hcard := congrArg Finset.card hunion
      have hy_deg : (T.inNbrs y).card = r := hreg.2 y
      rw [Finset.card_union_of_disjoint hsub_disj, hy_deg] at hcard
      exact hcard
    have hint : 2 * (∑ y ∈ T.inNbrs x, (T.inNbrs y ∩ T.inNbrs x).card) = r * (r - 1) := by
      have h1 : (∑ y ∈ T.inNbrs x, (T.inNbrs y ∩ T.inNbrs x).card) =
          ∑ y ∈ T.inNbrs x, ∑ z ∈ T.inNbrs x, if T.adj z y = true then 1 else 0 :=
        Finset.sum_congr rfl fun y _ => by
          have heq : T.inNbrs y ∩ T.inNbrs x = (T.inNbrs x).filter fun z => T.adj z y = true := by
            ext z; simp [OrientedDigraph.inNbrs, and_comm]
          rw [heq, Finset.card_filter]
      rw [h1, two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hdiag : (∑ y ∈ T.inNbrs x, ((∑ z ∈ T.inNbrs x, if T.adj z y = true then 1 else 0) +
            ∑ z ∈ T.inNbrs x, if T.adj y z = true then 1 else 0)) =
          ∑ y ∈ T.inNbrs x, (r - 1) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← Finset.sum_add_distrib]
        have hpair : (∑ z ∈ T.inNbrs x, ((if T.adj z y = true then 1 else 0) +
              if T.adj y z = true then 1 else 0)) =
            ∑ z ∈ T.inNbrs x, if z ≠ y then 1 else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzy : z = y
          · subst hzy; simp [T.irrefl]
          · rcases hT y z (Ne.symm hzy) with h | h <;> simp [hzy, h, T.antisymm _ _ h]
        rw [hpair, ← Finset.card_filter]
        have hfilt : (T.inNbrs x).filter (fun z => z ≠ y) = (T.inNbrs x).erase y := by
          ext z; simp [Finset.mem_erase, and_comm]
        rw [hfilt, Finset.card_erase_of_mem hy, hIcard]
      rw [hdiag, Finset.sum_const, hIcard, smul_eq_mul]
    have hsum := Finset.sum_congr rfl hsplit_y
    rw [Finset.sum_add_distrib, Finset.sum_const, hIcard, smul_eq_mul] at hsum
    have hmul : 2 * (r * r) = r * (r - 1) + r * (r + 1) := by
      cases r with
      | zero => omega
      | succ m => simp; ring
    omega
  refine ⟨hout, hin, ?_, ?_, ?_⟩
  · intro u v; dsimp only; split_ifs
    · positivity
    · exact le_rfl
  · intro u
    have hden_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      positivity
    have h1 : (∑ v : Fin n, if T.adj u v = true then
          (if T.adj u v = true then 2 * (tournamentC3Count T u v : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) else 0) else 0) =
        (2 * (∑ v ∈ T.outNbrs u, (tournamentC3Count T u v : ℝ))) / ((r : ℝ) * ((r : ℝ) + 1)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      rw [OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h1]
    have hR : 2 * (∑ v ∈ T.outNbrs u, (tournamentC3Count T u v : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) := by
      have hnat := hout u
      have hR' : ((2 * (∑ v ∈ T.outNbrs u, tournamentC3Count T u v) : ℕ) : ℝ) = ((r * (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR'; exact hR'
    rw [hR, div_self (ne_of_gt hden_pos)]; ring
  · intro v
    have hden_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      positivity
    have h1 : (∑ u : Fin n, if T.adj u v = true then
          (if T.adj u v = true then 2 * (tournamentC3Count T u v : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) else 0) else 0) =
        (2 * (∑ u ∈ T.inNbrs v, (tournamentC3Count T u v : ℝ))) / ((r : ℝ) * ((r : ℝ) + 1)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      rw [OrientedDigraph.inNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [h1]
    have hR : 2 * (∑ u ∈ T.inNbrs v, (tournamentC3Count T u v : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) := by
      have hnat := hin v
      have hR' : ((2 * (∑ u ∈ T.inNbrs v, tournamentC3Count T u v) : ℕ) : ℝ) = ((r * (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR'; exact hR'
    rw [hR, div_self (ne_of_gt hden_pos)]; ring

/-! ==========================================================================
    Part 2 — Zero-Potential Gate 12 Bridge, All-`n` `c₃^{min}` / `L¹` / `tr(S⁴)`
             Spectral Regular Closure, & Blowup Composition (`V72` Thms 4.1–4.2)
    ========================================================================== -/

/-- **Zero-Potential Non-Eulerian Gate 12 Bridge:**
    Because `θ ≡ 0` drops the Eulerian potential-telescoping hypothesis identically, ANY zero-potential
    coboundary certificate `w ≥ 0` with `Obj_cob(w, 0) ≤ C(n, 2)` unconditionally closes BOTH:
    - Gate 13 (Eulerian coboundary `Obj_cob(w, 0) ≤ C(n, 2)`), AND
    - Gate 12 (unrestricted NON-EULERIAN `x ∈ [0, 1]^{E_T}` with `x(e₁)+x(e₂)+x(e₃) ≤ 1` on `C₃`
      — and a fortiori pairwise marking `A u v + A v z ≤ 1` — satisfies `∑_{u→v} x_{uv} ≤ n(n-1)/4`)! -/
theorem zeroPotential_coboundary_implies_nonEulerian_gate12 {n : ℕ} (T : OrientedDigraph n)
    (w : Fin n → Fin n → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (x : Fin n → Fin n → ℝ) (hx01 : ∀ u v, T.adj u v = true → 0 ≤ x u v ∧ x u v ≤ 1)
    (hxc3 : ∀ u v z, T.adj u v = true → T.adj v z = true → T.adj z u = true →
      x u v + x v z + x z u ≤ 1) :
    2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then x u v else 0) ≤
      cyclicCoboundaryDualVal T w (fun _ => 0) := by
  have hlap_le : ∑ u : Fin n, ∑ v : Fin n,
      (if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (tournamentC3Count T u v : ℝ) * w u v else 0) := by
    have hLHS : ∑ u : Fin n, ∑ v : Fin n,
        (if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * (x u v + x v z + x z u) else 0 := by
      have hexp : ∀ u v : Fin n,
          (if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) =
          (∑ z : Fin n, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * x u v else 0) +
          (∑ z : Fin n, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) +
          (∑ z : Fin n, if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) := fun u v => by
        by_cases huv : T.adj u v = true
        · simp only [huv, true_and, ↓reduceIte, cyclicCoboundaryLaplacian, add_mul, Finset.sum_mul]
          have hc3_sum : (tournamentC3Count T u v : ℝ) * w u v * x u v =
              ∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then w u v * x u v else 0 := by
            simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
          rw [hc3_sum, add_assoc]; congr 1
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        · simp [huv]
      simp_rw [hexp, Finset.sum_add_distrib]
      have hcyc1 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * x z u else 0 := by
        calc _ = ∑ v, ∑ u, ∑ z, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) := Finset.sum_comm
          _ = ∑ v, ∑ z, ∑ u, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w v z * x u v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
                split_ifs <;> tauto
      have hcyc2 : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v * x v z else 0 := by
        calc _ = ∑ u, ∑ z, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ z, ∑ u, ∑ v, (if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w z u * x u v else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                split_ifs <;> tauto
      rw [hcyc1, hcyc2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hRHS : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (tournamentC3Count T u v : ℝ) * w u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          if T.adj u v = true ∧ T.adj v z = true ∧ T.adj z u = true then w u v else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        by_cases huv : T.adj u v = true
        · simp only [huv, true_and, ↓reduceIte, tournamentC3Count, Finset.card_filter, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        · simp [huv]
    rw [hLHS, hRHS]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · exact mul_le_of_le_one_right (hw u v) (hxc3 u v z h.1 h.2.1 h.2.2)
    · exact le_rfl
  have hstep : 2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then x u v else 0) =
      (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) * x u v else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then cyclicCoboundaryLaplacian T w u v * x u v else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hslack : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) * x u v else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) 0 else 0 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      split_ifs with huv
      · have h01 := hx01 u v huv
        calc (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) * x u v
            ≤ max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) 0 * x u v :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) h01.1
          _ ≤ max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) 0 * 1 :=
                mul_le_mul_of_nonneg_left h01.2 (le_max_right _ _)
          _ = _ := mul_one _
      · exact le_rfl
  unfold cyclicCoboundaryDualVal; linarith

/-- Skew-symmetric tournament adjacency matrix `S := T - Tᵀ`. -/
def skewAdjMat {n : ℕ} (T : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => if T.adj u v = true then 1 else if T.adj v u = true then -1 else 0

private lemma regular_tournament_c3_eq_one_add_out_inter_in {n r : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (hreg : T.DoublyRegular r) (x v : Fin n) (hxv : T.adj x v = true) :
    tournamentC3Count T x v = 1 + (T.outNbrs x ∩ T.inNbrs v).card := by
  have h1 : (T.inNbrs x ∩ T.inNbrs v).card + (T.outNbrs x ∩ T.inNbrs v).card + 1 = r := by
    have hdisj1 : Disjoint (T.inNbrs x ∩ T.inNbrs v) (T.outNbrs x ∩ T.inNbrs v) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzx := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have hxz := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        rw [T.antisymm x z hxz] at hzx; cases hzx
    have hx_not : x ∉ (T.inNbrs x ∩ T.inNbrs v) ∪ (T.outNbrs x ∩ T.inNbrs v) := by
      simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, T.irrefl]
    have hunion : insert x ((T.inNbrs x ∩ T.inNbrs v) ∪ (T.outNbrs x ∩ T.inNbrs v)) = T.inNbrs v := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
        OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨_, h⟩ | ⟨_, h⟩)
        · exact hxv
        · exact h
        · exact h
      · intro hzv
        by_cases hzx : z = x
        · exact Or.inl hzx
        · rcases hT z x hzx with h | h
          · exact Or.inr (Or.inl ⟨h, hzv⟩)
          · exact Or.inr (Or.inr ⟨h, hzv⟩)
    have hc := congrArg Finset.card hunion
    have hv_deg : (T.inNbrs v).card = r := hreg.2 v
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj1, hv_deg] at hc
    omega
  have h2 : tournamentC3Count T x v + (T.inNbrs x ∩ T.inNbrs v).card = r := by
    have hdisj : Disjoint (Finset.univ.filter fun z => T.adj v z = true ∧ T.adj z x = true)
        (T.inNbrs x ∩ T.inNbrs v) := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hvz := (Finset.mem_filter.mp h1).2.1
      have hzv := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [T.antisymm v z hvz] at hzv; cases hzv
    have hunion : (Finset.univ.filter fun z => T.adj v z = true ∧ T.adj z x = true) ∪
        (T.inNbrs x ∩ T.inNbrs v) = T.inNbrs x := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro hzx
        have hzv_ne : z ≠ v := fun h => by rw [h, T.antisymm x v hxv] at hzx; cases hzx
        rcases hT v z (Ne.symm hzv_ne) with hvz | hzv
        · exact Or.inl ⟨hvz, hzx⟩
        · exact Or.inr ⟨hzx, hzv⟩
    have hc := congrArg Finset.card hunion
    have hx_deg : (T.inNbrs x).card = r := hreg.2 x
    rw [Finset.card_union_of_disjoint hdisj, hx_deg] at hc
    exact hc
  omega

/-- **All-`n` `c₃^{min}` / `L¹`-Deviation / `tr(S⁴)` Spectral Regular Closure (`V72` Thm 4.1):**
    For EVERY regular tournament `T` of order `n = 2 r + 1` (`r ≥ 1`, `m = n * r`), with mean
    3-cycle count `c̄₃ := (r + 1) / 2 = (n + 1) / 4` and skew adjacency `S := T - Tᵀ`:
    1. **2-Line `c₃^{min} ≥ (n + 1) / 6` Closure (`u = 0`):**
       If `c₃(e) ≥ c3min` everywhere with `n + 1 ≤ 6 * c3min`, constant `w ≡ 2 / (3 c3min)` gives
       zero slack and `Obj_cob(w, 0) ≤ C(n, 2)` (closing `Regular Birkhoff-Cob`, Gate 13, AND Gate 12!).
    2. **3-Line `L¹`-Deviation Exact Identity & Closure (EVEN WITH `c₃^{min} = 1`!):**
       Setting constant `w ≡ 4 / (3 (r + 1))` (a regular Birkhoff cochain with `β = 4 r / (3(r+1)), θ ≡ 0`):
       `Obj_cob(w, 0) = (2/3) C(n, 2) + (1 / c̄₃) ∑_{u→v} |c₃(u, v) - c̄₃|`,
       so `∑_{u→v} |c₃(u, v) - c̄₃| ≤ (1/3) c̄₃ C(n, 2) ⇒ Obj_cob(w, 0) ≤ C(n, 2)`!
    3. **Exact `tr(S⁴)` Variance Identity & Spectral Closure:**
       `32 * ∑_{u→v} (c₃(u, v) - c̄₃)² = tr(S⁴) - n² (n - 1)`.
       Hence `tr(S⁴) ≤ n (n - 1) (n + (n + 1)² / 9)` unconditionally closes
       `Regular Birkhoff-Cob` (`θ ≡ 0`), Gate 13, AND Gate 12! -/
theorem regular_unif_c3min_L1_and_trS4_spectral_closure {n r : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (hreg : T.DoublyRegular r) (hn : n = 2 * r + 1) (hr : 1 ≤ r) :
    let c3bar : ℝ := ((r + 1 : ℕ) : ℝ) / 2
    let mR : ℝ := ((n * (n - 1) : ℕ) : ℝ) / 2
    -- (1) 2-line `c₃^{min} ≥ (n + 1) / 6` closure (`u = 0`)
    (∀ c3min : ℕ, 1 ≤ c3min → (∀ u v, T.adj u v = true → c3min ≤ tournamentC3Count T u v) →
      n + 1 ≤ 6 * c3min →
      let w : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 2 / (3 * (c3min : ℝ)) else 0
      IsTiltedRowColBalanced T (2 * (r : ℝ) / (3 * (c3min : ℝ))) (fun _ => 0) w ∧
      (∀ u v, 0 ≤ w u v) ∧
      (∀ u v, T.adj u v = true → 2 ≤ cyclicCoboundaryLaplacian T w u v) ∧
      cyclicCoboundaryDualVal T w (fun _ => 0) ≤ mR) ∧
    -- (2) Exact `L¹`-deviation identity & closure
    (let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 4 / (3 * ((r + 1 : ℕ) : ℝ)) else 0
     IsTiltedRowColBalanced T (4 * (r : ℝ) / (3 * ((r + 1 : ℕ) : ℝ))) (fun _ => 0) wUnif ∧
     (∀ u v, 0 ≤ wUnif u v) ∧
     cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
       (2 / 3 : ℝ) * mR + (1 / c3bar) * (∑ u : Fin n, ∑ v : Fin n,
         if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ∧
     ((∑ u : Fin n, ∑ v : Fin n,
         if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ≤ (1 / 3 : ℝ) * c3bar * mR →
       cyclicCoboundaryDualVal T wUnif (fun _ => 0) ≤ mR)) ∧
    -- (3) Exact `tr(S⁴)` variance identity & spectral closure
    (let S := skewAdjMat T
     32 * (∑ u : Fin n, ∑ v : Fin n,
         if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) =
       Matrix.trace (S ^ 4) - (n : ℝ) ^ 2 * ((n : ℝ) - 1) ∧
     (Matrix.trace (S ^ 4) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + ((n : ℝ) + 1) ^ 2 / 9) →
       let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 4 / (3 * ((r + 1 : ℕ) : ℝ)) else 0
       cyclicCoboundaryDualVal T wUnif (fun _ => 0) ≤ mR)) := by
  intro c3bar mR
  have hsum_c3_tot : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) =
      c3bar * mR := by
    have h1 := (regular_c3_matrix_doublyStochastic T hT hreg hr).1
    have hper : ∀ u : Fin n, (∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) =
        ((r * (r + 1) : ℕ) : ℝ) / 2 := fun u => by
      have heq : (∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) =
          ((∑ v ∈ T.outNbrs u, tournamentC3Count T u v : ℕ) : ℝ) := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      have h2 : 2 * ((∑ v ∈ T.outNbrs u, tournamentC3Count T u v : ℕ) : ℝ) = ((r * (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1 u
      linarith
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnm1 : n * (n - 1) = 2 * (n * r) := by rw [hn]; simp; ring
    have hnm1R : ((n * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) * (r : ℝ)) := by exact_mod_cast hnm1
    dsimp only [c3bar, mR]; rw [hnm1R]; push_cast; ring
  have hlap_const : ∀ (α : ℝ) (u v : Fin n), T.adj u v = true →
      cyclicCoboundaryLaplacian T (fun a b => if T.adj a b = true then α else 0) u v =
        3 * α * (tournamentC3Count T u v : ℝ) := by
    intro α u v huv
    unfold cyclicCoboundaryLaplacian
    dsimp only
    rw [ite_eq_left huv]
    have h2 : (∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then
          (if T.adj v z = true then α else 0) + (if T.adj z u = true then α else 0) else 0) =
        2 * α * (tournamentC3Count T u v : ℝ) := by
      simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by
        by_cases hz : T.adj v z = true ∧ T.adj z u = true
        · simp only [hz, and_self, ↓reduceIte]; ring
        · simp [hz]
    rw [h2]; ring
  have hbal_const : ∀ (α : ℝ),
      IsTiltedRowColBalanced T ((r : ℝ) * α) (fun _ => 0) (fun a b => if T.adj a b = true then α else 0) := by
    intro α; constructor
    · intro u
      have h1 : (∑ v : Fin n, if T.adj u v = true then (if T.adj u v = true then α else 0) else 0) =
          (T.outDeg u : ℝ) * α := by
        simp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [h1, hreg.1 u]; ring
    · intro v
      have h1 : (∑ u : Fin n, if T.adj u v = true then (if T.adj u v = true then α else 0) else 0) =
          (T.inDeg v : ℝ) * α := by
        simp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [h1, hreg.2 v]; ring
  -- Part (1): `c₃^{min}` closure
  have hPart1 : ∀ c3min : ℕ, 1 ≤ c3min → (∀ u v, T.adj u v = true → c3min ≤ tournamentC3Count T u v) →
      n + 1 ≤ 6 * c3min →
      let w : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 2 / (3 * (c3min : ℝ)) else 0
      IsTiltedRowColBalanced T (2 * (r : ℝ) / (3 * (c3min : ℝ))) (fun _ => 0) w ∧
      (∀ u v, 0 ≤ w u v) ∧
      (∀ u v, T.adj u v = true → 2 ≤ cyclicCoboundaryLaplacian T w u v) ∧
      cyclicCoboundaryDualVal T w (fun _ => 0) ≤ mR := by
    intro c3min hc1 hmin hbd w
    have hcpos : (0 : ℝ) < (c3min : ℝ) := by exact_mod_cast hc1
    have hbal' : IsTiltedRowColBalanced T (2 * (r : ℝ) / (3 * (c3min : ℝ))) (fun _ => 0) w := by
      convert hbal_const (2 / (3 * (c3min : ℝ))) using 1; ring
    have hnn : ∀ u v, 0 ≤ w u v := fun u v => by dsimp only [w]; split_ifs <;> positivity
    have hcov : ∀ u v, T.adj u v = true → 2 ≤ cyclicCoboundaryLaplacian T w u v := fun u v huv => by
      rw [hlap_const _ u v huv]
      have hle : (c3min : ℝ) ≤ (tournamentC3Count T u v : ℝ) := by exact_mod_cast hmin u v huv
      have h1 : 3 * (2 / (3 * (c3min : ℝ))) * (c3min : ℝ) = 2 := by field_simp [ne_of_gt hcpos]
      have h2 : 3 * (2 / (3 * (c3min : ℝ))) * (c3min : ℝ) ≤
          3 * (2 / (3 * (c3min : ℝ))) * (tournamentC3Count T u v : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    have hslack0 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
          max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T w u v) 0 else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        split_ifs with huv
        · exact max_eq_right (by linarith [hcov u v huv])
        · rfl
    have hcost : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * w u v else 0) =
        (2 / (3 * (c3min : ℝ))) * (c3bar * mR) := by
      rw [← hsum_c3_tot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by dsimp only [w]; split_ifs <;> ring
    have hval_le : cyclicCoboundaryDualVal T w (fun _ => 0) ≤ mR := by
      unfold cyclicCoboundaryDualVal; rw [hslack0, add_zero, hcost]
      have hratio : 2 * c3bar ≤ 3 * (c3min : ℝ) := by
        have hR : ((n + 1 : ℕ) : ℝ) ≤ ((6 * c3min : ℕ) : ℝ) := by exact_mod_cast hbd
        have hnR : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hn
        dsimp only [c3bar]; push_cast at hR ⊢; linarith
      have h1 : (2 / (3 * (c3min : ℝ))) * c3bar ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]; exact hratio
      have hmR_nn : 0 ≤ mR := by dsimp only [mR]; positivity
      calc (2 / (3 * (c3min : ℝ))) * (c3bar * mR)
          = ((2 / (3 * (c3min : ℝ))) * c3bar) * mR := by ring
        _ ≤ 1 * mR := mul_le_mul_of_nonneg_right h1 hmR_nn
        _ = mR := one_mul _
    exact ⟨hbal', hnn, hcov, hval_le⟩
  -- Part (2): Exact `L¹`-deviation identity & closure
  have hc3bar_pos : 0 < c3bar := by dsimp only [c3bar]; positivity
  have hPart2_id : let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 4 / (3 * ((r + 1 : ℕ) : ℝ)) else 0
      cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
        (2 / 3 : ℝ) * mR + (1 / c3bar) * (∑ u : Fin n, ∑ v : Fin n,
          if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) := by
    intro wUnif
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hcost : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wUnif u v else 0) =
        (2 / 3 : ℝ) * mR := by
      have h1 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wUnif u v else 0) =
          (4 / (3 * ((r + 1 : ℕ) : ℝ))) * (c3bar * mR) := by
        rw [← hsum_c3_tot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by dsimp only [wUnif]; split_ifs <;> ring
      rw [h1]; dsimp only [c3bar]; field_simp [ne_of_gt hr1_pos]; ring
    have hslack : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
          max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wUnif u v) 0 else 0) =
        (1 / c3bar) * (∑ u : Fin n, ∑ v : Fin n,
          if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) := by
      have hzero : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) - c3bar else 0) = 0 := by
        have hsp : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) - c3bar else 0) =
            (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) -
            c3bar * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (1 : ℝ) else 0) := by
          have hc : c3bar * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (1 : ℝ) else 0) =
              ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then c3bar else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
          rw [hc, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [hsp, hsum_c3_tot, tournament_arc_sum_one T hT]; dsimp only [mR]; ring
      have hpt : ∀ u v : Fin n, T.adj u v = true →
          max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wUnif u v) 0 =
            (2 / c3bar) * max (c3bar - (tournamentC3Count T u v : ℝ)) 0 := fun u v huv => by
        rw [hlap_const _ u v huv]
        have harg : 2 + (0 : ℝ) - 0 - 3 * (4 / (3 * ((r + 1 : ℕ) : ℝ))) * (tournamentC3Count T u v : ℝ) =
            (2 / c3bar) * (c3bar - (tournamentC3Count T u v : ℝ)) := by
          dsimp only [c3bar]; field_simp [ne_of_gt hr1_pos]; ring
        rw [harg, mul_max_of_nonneg _ _ (by positivity), mul_zero]
      have hpos_eq_abs : 2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
            max (c3bar - (tournamentC3Count T u v : ℝ)) 0 else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0 := by
        have hpt2 : ∀ a : ℝ, 2 * max (-a) 0 + a = |a| := fun a => by
          rcases le_total a 0 with ha | ha
          · rw [abs_of_nonpos ha, max_eq_left (by linarith)]; ring
          · rw [abs_of_nonneg ha, max_eq_right (by linarith)]; ring
        have hcomb : 2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then max (c3bar - (tournamentC3Count T u v : ℝ)) 0 else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) - c3bar else 0) =
            ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by
              split_ifs
              · have := hpt2 ((tournamentC3Count T u v : ℝ) - c3bar)
                rw [show -((tournamentC3Count T u v : ℝ) - c3bar) = c3bar - (tournamentC3Count T u v : ℝ) by ring] at this
                exact this
              · ring
        linarith
      calc (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
              max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wUnif u v) 0 else 0)
          = ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
              (2 / c3bar) * max (c3bar - (tournamentC3Count T u v : ℝ)) 0 else 0 :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                split_ifs with huv; exact hpt u v huv; rfl
        _ = (1 / c3bar) * (2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
              max (c3bar - (tournamentC3Count T u v : ℝ)) 0 else 0)) := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
                rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ = _ := by rw [hpos_eq_abs]
    unfold cyclicCoboundaryDualVal; rw [hcost, hslack]
  -- Part (3): Exact `tr(S⁴)` variance identity & spectral closure!
  have hPart3_id : let S := skewAdjMat T
      32 * (∑ u : Fin n, ∑ v : Fin n,
          if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) =
        Matrix.trace (S ^ 4) - (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    intro S
    -- Compute every entry of `S^2`:
    have hS2_diag : ∀ u : Fin n, (S ^ 2) u u = -((n : ℝ) - 1) := by
      intro u; rw [sq, Matrix.mul_apply]
      have hterm : ∀ z : Fin n, S u z * S z u = if z = u then 0 else -1 := fun z => by
        dsimp only [S, skewAdjMat, Matrix.of_apply]
        by_cases hzu : z = u
        · subst hzu; simp [T.irrefl]
        · rcases hT u z (Ne.symm hzu) with h | h <;> simp [hzu, h, T.antisymm _ _ h]
      simp_rw [hterm]
      have hsum : (∑ z : Fin n, if z = u then (0 : ℝ) else -1) = -((Finset.univ.erase u).card : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        simp only [↓reduceIte, zero_add]
        have hconst : (∑ z ∈ Finset.univ.erase u, if z = u then (0 : ℝ) else -1) =
            ∑ _z ∈ Finset.univ.erase u, (-1 : ℝ) :=
          Finset.sum_congr rfl fun z hz => by rw [ite_eq_right (Finset.mem_erase.mp hz).1]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hS2_off : ∀ u v : Fin n, T.adj u v = true →
        (S ^ 2) u v = 4 * (tournamentC3Count T u v : ℝ) - (n : ℝ) := by
      intro u v huv
      have huv_ne : u ≠ v := fun h => by subst h; rw [T.irrefl] at huv; cases huv
      rw [sq, Matrix.mul_apply]
      have hterm : ∀ z : Fin n, S u z * S z v =
          (if T.adj v z = true ∧ T.adj z u = true then (2 : ℝ) else 0) +
          (if T.adj u z = true ∧ T.adj z v = true then (2 : ℝ) else 0) -
          (if z = u ∨ z = v then (0 : ℝ) else 1) := fun z => by
        dsimp only [S, skewAdjMat, Matrix.of_apply]
        by_cases hzu : z = u
        · subst hzu; simp [T.irrefl, huv, T.antisymm _ _ huv]
        · by_cases hzv : z = v
          · subst hzv; simp [T.irrefl, huv, T.antisymm _ _ huv]
          · rcases hT u z (Ne.symm hzu) with h1 | h1 <;>
            rcases hT v z (Ne.symm hzv) with h2 | h2 <;>
            simp [hzu, hzv, h1, h2, T.antisymm _ _ h1, T.antisymm _ _ h2] <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then (2 : ℝ) else 0) =
          2 * (tournamentC3Count T u v : ℝ) := by
        simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have h2 : (∑ z : Fin n, if T.adj u z = true ∧ T.adj z v = true then (2 : ℝ) else 0) =
          2 * ((T.outNbrs u ∩ T.inNbrs v).card : ℝ) := by
        have hfilt : (T.outNbrs u ∩ T.inNbrs v) = Finset.univ.filter fun z => T.adj u z = true ∧ T.adj z v = true := by
          ext z; simp [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs]
        rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      have h3 : (∑ z : Fin n, if z = u ∨ z = v then (0 : ℝ) else 1) = (n : ℝ) - 2 := by
        have hcompl : (Finset.univ.filter fun z : Fin n => ¬(z = u ∨ z = v)) = Finset.univ \ {u, v} := by
          ext z; simp
        have hsum_c : (∑ z : Fin n, if z = u ∨ z = v then (0 : ℝ) else (1 : ℝ)) =
            ((Finset.univ \ ({u, v} : Finset (Fin n))).card : ℝ) := by
          rw [← hcompl, Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp_all
        rw [hsum_c, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair huv_ne]
        have hn2 : 2 ≤ n := by omega
        rw [Nat.cast_sub hn2]; norm_num
      have hc3_rel : ((T.outNbrs u ∩ T.inNbrs v).card : ℝ) = (tournamentC3Count T u v : ℝ) - 1 := by
        have hnat := regular_tournament_c3_eq_one_add_out_inter_in T hT hreg u v huv
        have hR : (tournamentC3Count T u v : ℝ) = 1 + ((T.outNbrs u ∩ T.inNbrs v).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [h1, h2, h3, hc3_rel]; ring
    have hS2_symm : ∀ u v : Fin n, (S ^ 2) v u = (S ^ 2) u v := by
      intro u v; rw [sq, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hskew : ∀ a b : Fin n, S b a = -S a b := fun a b => by
        dsimp only [S, skewAdjMat, Matrix.of_apply]
        by_cases h1 : T.adj a b = true
        · simp [h1, T.antisymm a b h1]
        · by_cases h2 : T.adj b a = true
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hskew u z, hskew z v]; ring
    have htr : Matrix.trace (S ^ 4) = ∑ u : Fin n, ∑ v : Fin n, ((S ^ 2) u v) ^ 2 := by
      have h4 : S ^ 4 = S ^ 2 * S ^ 2 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      rw [h4]
      change ∑ u : Fin n, (S ^ 2 * S ^ 2) u u = _
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun v _ => by rw [hS2_symm u v, ← sq]
    -- Split `∑_{u, v} ((S^2) u v)^2` into `u = v`, `u → v`, and `v → u`!
    have htr_split : Matrix.trace (S ^ 4) =
        (n : ℝ) * ((n : ℝ) - 1) ^ 2 +
        2 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (4 * (tournamentC3Count T u v : ℝ) - (n : ℝ)) ^ 2 else 0) := by
      rw [htr]
      have hpair : ∀ u : Fin n, (∑ v : Fin n, ((S ^ 2) u v) ^ 2) =
          ((n : ℝ) - 1) ^ 2 +
          (∑ v : Fin n, if T.adj u v = true then (4 * (tournamentC3Count T u v : ℝ) - (n : ℝ)) ^ 2 else 0) +
          (∑ v : Fin n, if T.adj v u = true then (4 * (tournamentC3Count T v u : ℝ) - (n : ℝ)) ^ 2 else 0) := by
        intro u
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hS2_diag u]
        have hsq : (-((n : ℝ) - 1)) ^ 2 = ((n : ℝ) - 1) ^ 2 := by ring
        rw [hsq, add_assoc]; congr 1
        rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        simp only [T.irrefl, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        rcases hT u v (Ne.symm hvu) with h1 | h1
        · simp [h1, T.antisymm u v h1, hS2_off u v h1]
        · rw [← hS2_symm u v, hS2_off v u h1]; simp [h1, T.antisymm v u h1]
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcomm : (∑ u : Fin n, ∑ v : Fin n, if T.adj v u = true then (4 * (tournamentC3Count T v u : ℝ) - (n : ℝ)) ^ 2 else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (4 * (tournamentC3Count T u v : ℝ) - (n : ℝ)) ^ 2 else 0 :=
        Finset.sum_comm
      rw [hcomm]; ring
    have hexpand : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (4 * (tournamentC3Count T u v : ℝ) - (n : ℝ)) ^ 2 else 0) =
        16 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) + mR := by
      have h4bar : 4 * c3bar - (n : ℝ) = 1 := by
        have hnR : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hn
        dsimp only [c3bar]; push_cast; linarith
      have hzero : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) - c3bar else 0) = 0 := by
        have hsp : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) - c3bar else 0) =
            (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) -
            c3bar * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (1 : ℝ) else 0) := by
          have hc : c3bar * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (1 : ℝ) else 0) =
              ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then c3bar else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
          rw [hc, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [hsp, hsum_c3_tot, tournament_arc_sum_one T hT]; dsimp only [mR]; ring
      have hterm : ∀ u v : Fin n,
          (if T.adj u v = true then (4 * (tournamentC3Count T u v : ℝ) - (n : ℝ)) ^ 2 else 0) =
          (if T.adj u v = true then 16 * ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) +
          (if T.adj u v = true then 8 * ((tournamentC3Count T u v : ℝ) - c3bar) else 0) +
          (if T.adj u v = true then (1 : ℝ) else 0) := fun u v => by
        by_cases huv : T.adj u v = true
        · simp only [huv, ↓reduceIte]
          have hshift : 4 * (tournamentC3Count T u v : ℝ) - (n : ℝ) =
              4 * ((tournamentC3Count T u v : ℝ) - c3bar) + 1 := by linarith
          rw [hshift]; ring
        · simp [huv]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h16 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then 16 * ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) =
          16 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have h8 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then 8 * ((tournamentC3Count T u v : ℝ) - c3bar) else 0) = 0 := by
        have hfac : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then 8 * ((tournamentC3Count T u v : ℝ) - c3bar) else 0) =
            8 * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) - c3bar else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [hfac, hzero, mul_zero]
      rw [h16, h8, add_zero, tournament_arc_sum_one T hT]
    have hmR_eq : 2 * mR = (n : ℝ) * ((n : ℝ) - 1) := by
      have hn1 : 1 ≤ n := by omega
      dsimp only [mR]; rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [htr_split, hexpand]; linarith
  refine ⟨hPart1, ?_, ?_⟩
  · refine ⟨by convert hbal_const (4 / (3 * ((r + 1 : ℕ) : ℝ))) using 1; ring,
      fun u v => by dsimp only; split_ifs <;> positivity, hPart2_id, fun hL1 => ?_⟩
    rw [hPart2_id]
    have hdiv : (1 / c3bar) * (∑ u : Fin n, ∑ v : Fin n,
          if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ≤ (1 / 3 : ℝ) * mR := by
      have h1 := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 1 / c3bar)
      have h2 : (1 / c3bar) * ((1 / 3 : ℝ) * c3bar * mR) = (1 / 3 : ℝ) * mR := by
        field_simp [ne_of_gt hc3bar_pos]
      linarith
    linarith
  · refine ⟨hPart3_id, fun htr_le => ?_⟩
    -- Cauchy–Schwarz on `E_T`: `(∑_{e} |c₃(e) - c̄₃|)² ≤ m * ∑_{e} (c₃(e) - c̄₃)²`!
    have hCS : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ^ 2 ≤
        mR * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) := by
      let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p => T.adj p.1 p.2 = true
      have hEcard : (E.card : ℝ) = mR := by
        have h1 : (E.card : ℝ) = ∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (1 : ℝ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        rw [h1, tournament_arc_sum_one T hT]
      have hS1 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) =
          ∑ p ∈ E, |(tournamentC3Count T p.1 p.2 : ℝ) - c3bar| := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hS2 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) =
          ∑ p ∈ E, (|(tournamentC3Count T p.1 p.2 : ℝ) - c3bar|) ^ 2 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          split_ifs
          · rw [sq_abs]
          · rfl
      rw [hS1, hS2, ← hEcard]
      let f : Fin n × Fin n → ℝ := fun p => |(tournamentC3Count T p.1 p.2 : ℝ) - c3bar|
      have hnn : 0 ≤ ∑ p ∈ E, ∑ q ∈ E, (f p - f q) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ p ∈ E, ∑ q ∈ E, (f p - f q) ^ 2) =
          2 * (E.card : ℝ) * (∑ p ∈ E, (f p) ^ 2) - 2 * (∑ p ∈ E, f p) ^ 2 := by
        have h1 : ∀ p q : Fin n × Fin n, (f p - f q) ^ 2 = (f p) ^ 2 + (f q) ^ 2 - 2 * (f p * f q) := fun _ _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring
      change (∑ p ∈ E, f p) ^ 2 ≤ (E.card : ℝ) * ∑ p ∈ E, (f p) ^ 2
      linarith
    have hvar_le : 32 * (∑ u : Fin n, ∑ v : Fin n,
          if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) ≤
        (32 / 9 : ℝ) * c3bar ^ 2 * mR := by
      have hmR_eq : 2 * mR = (n : ℝ) * ((n : ℝ) - 1) := by
        have hn1 : 1 ≤ n := by omega
        dsimp only [mR]; rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]; ring
      have h4bar : 4 * c3bar = (n : ℝ) + 1 := by
        have hnR : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hn
        dsimp only [c3bar]; push_cast; linarith
      rw [hPart3_id]
      have hRHS_eq : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + ((n : ℝ) + 1) ^ 2 / 9) - (n : ℝ) ^ 2 * ((n : ℝ) - 1) =
          (32 / 9 : ℝ) * c3bar ^ 2 * mR := by
        rw [← h4bar]
        calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + (4 * c3bar) ^ 2 / 9) - (n : ℝ) ^ 2 * ((n : ℝ) - 1)
            = ((n : ℝ) * ((n : ℝ) - 1)) * (16 / 9 * c3bar ^ 2) := by ring
          _ = (2 * mR) * (16 / 9 * c3bar ^ 2) := by rw [hmR_eq]
          _ = (32 / 9 : ℝ) * c3bar ^ 2 * mR := by ring
      linarith
    have hL1_sq : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ^ 2 ≤
        ((1 / 3 : ℝ) * c3bar * mR) ^ 2 := by
      have hmR_nn : 0 ≤ mR := by dsimp only [mR]; positivity
      have h1 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) ≤
          (1 / 9 : ℝ) * c3bar ^ 2 * mR := by linarith
      calc _ ≤ mR * ((1 / 9 : ℝ) * c3bar ^ 2 * mR) := hCS.trans (mul_le_mul_of_nonneg_left h1 hmR_nn)
        _ = ((1 / 3 : ℝ) * c3bar * mR) ^ 2 := by ring
    have hL1_le : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ≤
        (1 / 3 : ℝ) * c3bar * mR := by
      have hrhs_nn : 0 ≤ (1 / 3 : ℝ) * c3bar * mR := by dsimp only [mR]; positivity
      nlinarith [sq_nonneg ((∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) - (1 / 3 : ℝ) * c3bar * mR)]
    dsimp only; rw [hPart2_id]
    have hdiv : (1 / c3bar) * (∑ u : Fin n, ∑ v : Fin n,
          if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ≤ (1 / 3 : ℝ) * mR := by
      have h1 := mul_le_mul_of_nonneg_left hL1_le (by positivity : (0 : ℝ) ≤ 1 / c3bar)
      have h2 : (1 / c3bar) * ((1 / 3 : ℝ) * c3bar * mR) = (1 / 3 : ℝ) * mR := by
        field_simp [ne_of_gt hc3bar_pos]
      linarith
    linarith

/-- **Regular Blowup Composition for `Regular Birkhoff-Cob` (`V72` Thm 4.2(1)):**
    Combining an outer `β₀`-balanced regular Birkhoff coboundary `ω₀ ≥ 0` (`θ ≡ 0`, value `≤ C(m, 2)`)
    with equal-size `k`-vertex inner `β_in`-balanced regular Birkhoff coboundaries `ω_a ≥ 0`
    (`θ ≡ 0`, value `≤ C(k, 2)`) yields a `(β₀ + β_in)`-balanced `Regular Birkhoff-Cob` certificate
    on `lexSubEqual T₀ Ts` (`N = m * k`) with value `≤ C(N, 2)`! -/
theorem regularBirkhoffCob_blowup_composition {m k : ℕ} (hk : 0 < k)
    (T0 : OrientedDigraph m) (Ts : Fin m → OrientedDigraph k)
    (β0 βin : ℝ) (ω0 : Fin m → Fin m → ℝ) (ωs : Fin m → Fin k → Fin k → ℝ)
    (hω0_nn : ∀ a b, 0 ≤ ω0 a b) (hωs_nn : ∀ a u v, 0 ≤ ωs a u v)
    (hBal0 : IsTiltedRowColBalanced T0 β0 (fun _ => 0) ω0)
    (hBals : ∀ a, IsTiltedRowColBalanced (Ts a) βin (fun _ => 0) (ωs a))
    (hVal0 : cyclicCoboundaryDualVal T0 ω0 (fun _ => 0) ≤ ((m * (m - 1) : ℕ) : ℝ) / 2)
    (hVals : ∀ a, cyclicCoboundaryDualVal (Ts a) (ωs a) (fun _ => 0) ≤ ((k * (k - 1) : ℕ) : ℝ) / 2) :
    let T := lexSubEqual T0 Ts
    let ωc : Fin (m * k) → Fin (m * k) → ℝ := fun x y =>
      let p := finProdFinEquiv.symm x
      let q := finProdFinEquiv.symm y
      if p.1 = q.1 then ωs p.1 p.2 q.2 else ω0 p.1 q.1 / (k : ℝ)
    (∀ x y, 0 ≤ ωc x y) ∧
    IsTiltedRowColBalanced T (β0 + βin) (fun _ => 0) ωc ∧
    cyclicCoboundaryDualVal T ωc (fun _ => 0) ≤ (((m * k) * (m * k - 1) : ℕ) : ℝ) / 2 := by
  intro T ωc
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnn : ∀ x y, 0 ≤ ωc x y := fun x y => by
    dsimp only [ωc]; split_ifs
    · exact hωs_nn _ _ _
    · exact div_nonneg (hω0_nn _ _) hkR.le
  have hBal : IsTiltedRowColBalanced T (β0 + βin) (fun _ => 0) ωc := by
    constructor
    · intro x
      rcases finProdFinEquiv.surjective x with ⟨⟨a, u⟩, rfl⟩
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hin : (∑ v : Fin k, if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
            ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) else 0) = βin := by
        have heq : (∑ v : Fin k, if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) else 0) =
            ∑ v : Fin k, if (Ts a).adj u v = true then ωs a u v else 0 :=
          Finset.sum_congr rfl fun v _ => by simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, ↓reduceIte]
        rw [heq, (hBals a).1 u]; ring
      have hout : (∑ b ∈ Finset.univ.erase a, ∑ v : Fin k,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) = β0 := by
        have heq : (∑ b ∈ Finset.univ.erase a, ∑ v : Fin k,
              if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
                ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
            ∑ b : Fin m, if T0.adj a b = true then ω0 a b else 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun b => if T0.adj a b = true then ω0 a b else 0) (Finset.mem_univ a)]
          simp only [T0.irrefl, Bool.false_eq_true, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
          simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, hne, ↓reduceIte]
          by_cases hab : T0.adj a b = true
          · simp only [hab, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hkR]
          · simp [hab]
        rw [heq, hBal0.1 a]; ring
      rw [hin, hout]; ring
    · intro y
      rcases finProdFinEquiv.surjective y with ⟨⟨b, v⟩, rfl⟩
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have hin : (∑ u : Fin k, if T.adj (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) = true then
            ωc (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) else 0) = βin := by
        have heq : (∑ u : Fin k, if T.adj (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) = true then
              ωc (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) else 0) =
            ∑ u : Fin k, if (Ts b).adj u v = true then ωs b u v else 0 :=
          Finset.sum_congr rfl fun u _ => by simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, ↓reduceIte]
        rw [heq, (hBals b).2 v]; ring
      have hout : (∑ a ∈ Finset.univ.erase b, ∑ u : Fin k,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) = β0 := by
        have heq : (∑ a ∈ Finset.univ.erase b, ∑ u : Fin k,
              if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
                ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
            ∑ a : Fin m, if T0.adj a b = true then ω0 a b else 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun a => if T0.adj a b = true then ω0 a b else 0) (Finset.mem_univ b)]
          simp only [T0.irrefl, Bool.false_eq_true, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : a ≠ b := (Finset.mem_erase.mp ha).1
          simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, hne, ↓reduceIte]
          by_cases hab : T0.adj a b = true
          · simp only [hab, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hkR]
          · simp [hab]
        rw [heq, hBal0.2 b]; ring
      rw [hin, hout]; ring
  have hcomp := zeroPotential_multiscale_coboundary_composition hk T0 Ts ω0 (fun _ => 0) ωs
  have hval : cyclicCoboundaryDualVal T ωc (fun _ => 0) ≤ (((m * k) * (m * k - 1) : ℕ) : ℝ) / 2 := by
    have hsum_in : (∑ a : Fin m, cyclicCoboundaryDualVal (Ts a) (ωs a) (fun _ => 0)) ≤
        (m : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by
      calc _ ≤ ∑ _a : Fin m, (((k * (k - 1) : ℕ) : ℝ) / 2) := Finset.sum_le_sum fun a _ => hVals a
        _ = (m : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hnat : k * k * (m * (m - 1)) + m * (k * (k - 1)) = (m * k) * (m * k - 1) := by
      cases m with
      | zero => simp
      | succ m' =>
          cases k with
          | zero => omega
          | succ k' =>
              simp only [Nat.add_sub_cancel]
              have : (m' + 1) * (k' + 1) - 1 = m' * k' + m' + k' := by
                rw [show (m' + 1) * (k' + 1) = (m' * k' + m' + k') + 1 by ring, Nat.add_sub_cancel]
              rw [this]; ring
    have hnatR : (k : ℝ) ^ 2 * (((m * (m - 1) : ℕ) : ℝ) / 2) + (m : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / 2) =
        (((m * k) * (m * k - 1) : ℕ) : ℝ) / 2 := by
      have hR : ((k * k * (m * (m - 1)) + m * (k * (k - 1)) : ℕ) : ℝ) = (((m * k) * (m * k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h1 : ((k * k * (m * (m - 1)) : ℕ) : ℝ) = (k : ℝ) ^ 2 * ((m * (m - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, sq]
      have h2 : ((m * (k * (k - 1)) : ℕ) : ℝ) = (m : ℝ) * ((k * (k - 1) : ℕ) : ℝ) := Nat.cast_mul _ _
      rw [Nat.cast_add, h1, h2] at hR; linarith
    have h1 : (k : ℝ) ^ 2 * cyclicCoboundaryDualVal T0 ω0 (fun _ => 0) ≤
        (k : ℝ) ^ 2 * (((m * (m - 1) : ℕ) : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hVal0 (by positivity)
    dsimp only [T, ωc] at hcomp ⊢
    linarith
  exact ⟨hnn, hBal, hval⟩

/-- Standard rotational regular tournament `T_{2m+1}^{rot}` on `Fin (2 * m + 1)`:
    `a → b` iff `(b - a) mod (2m + 1) ∈ {1, ..., m}`. -/
def rotTournament (m : ℕ) : OrientedDigraph (2 * m + 1) where
  adj := fun a b =>
    let d := (b.val + (2 * m + 1) - a.val) % (2 * m + 1)
    decide (1 ≤ d ∧ d ≤ m)
  irrefl := fun a => by
    have h : (a.val + (2 * m + 1) - a.val) % (2 * m + 1) = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    simp only [h]; exact decide_eq_false (by omega)
  antisymm := fun a b hab => by
    simp only [decide_eq_true_eq] at hab
    simp only [decide_eq_false_iff_not]
    have ha := a.isLt; have hb := b.isLt
    have hsum : (b.val + (2 * m + 1) - a.val) % (2 * m + 1) +
        (a.val + (2 * m + 1) - b.val) % (2 * m + 1) = 2 * m + 1 := by
      by_cases hle : a.val ≤ b.val
      · have h1 : (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = b.val - a.val := by
          rw [show b.val + (2 * m + 1) - a.val = (b.val - a.val) + (2 * m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hne : a.val ≠ b.val := by intro heq; rw [heq, Nat.sub_self] at h1; rw [heq] at hab; rw [h1] at hab; omega
        have h2 : (a.val + (2 * m + 1) - b.val) % (2 * m + 1) = a.val + (2 * m + 1) - b.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = b.val + (2 * m + 1) - a.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (a.val + (2 * m + 1) - b.val) % (2 * m + 1) = a.val - b.val := by
          rw [show a.val + (2 * m + 1) - b.val = (a.val - b.val) + (2 * m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    omega

/-- Standard transitive tournament `TT_k` on `Fin k`: `i → j` iff `i < j`. -/
def transTournament (k : ℕ) : OrientedDigraph k where
  adj := fun i j => decide (i.val < j.val)
  irrefl := fun i => by simp
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]; omega

private lemma rotTournament_isTournament (m : ℕ) : IsTournament (rotTournament m) := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  simp only [rotTournament, decide_eq_true_eq]
  by_cases hlt : a.val < b.val
  · have h1 : (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = b.val - a.val := by
      rw [show b.val + (2 * m + 1) - a.val = (b.val - a.val) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + (2 * m + 1) - b.val) % (2 * m + 1) = a.val + (2 * m + 1) - b.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have h1 : (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = b.val + (2 * m + 1) - a.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (a.val + (2 * m + 1) - b.val) % (2 * m + 1) = a.val - b.val := by
      rw [show a.val + (2 * m + 1) - b.val = (a.val - b.val) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

private lemma rotTournament_c3_eq (m : ℕ) (a b : Fin (2 * m + 1))
    (hab : (rotTournament m).adj a b = true) :
    tournamentC3Count (rotTournament m) a b = (b.val + (2 * m + 1) - a.val) % (2 * m + 1) := by
  set s := (b.val + (2 * m + 1) - a.val) % (2 * m + 1)
  have hs : 1 ≤ s ∧ s ≤ m := by simpa [rotTournament, s] using hab
  have hb_mod : b.val = (a.val + s) % (2 * m + 1) := by
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have hs' : s = b.val - a.val := by
        dsimp only [s]
        rw [show b.val + (2 * m + 1) - a.val = (b.val - a.val) + (2 * m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hs', show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
    · have hs' : s = b.val + (2 * m + 1) - a.val := Nat.mod_eq_of_lt (by omega)
      rw [hs', show a.val + (b.val + (2 * m + 1) - a.val) = b.val + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  -- Bijection `j ∈ Fin s ↦ (b + m + 1 - s + j) mod (2m + 1)`:
  unfold tournamentC3Count
  have hcard : (Finset.univ.filter fun c : Fin (2 * m + 1) =>
      (rotTournament m).adj b c = true ∧ (rotTournament m).adj c a = true).card = (Finset.univ : Finset (Fin s)).card := by
    refine Finset.card_bij
      (fun c hc => ⟨(c.val + (2 * m + 1) - b.val) % (2 * m + 1) - (m + 1 - s), by
        have h := (Finset.mem_filter.mp hc).2
        simp only [rotTournament, decide_eq_true_eq] at h
        set d1 := (c.val + (2 * m + 1) - b.val) % (2 * m + 1)
        set d2 := (a.val + (2 * m + 1) - c.val) % (2 * m + 1)
        have hmod : (s + d1 + d2) % (2 * m + 1) = 0 := by
          have h1 : (b.val + (2 * m + 1) - a.val) + (c.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c.val) =
              3 * (2 * m + 1) := by have := a.isLt; have := b.isLt; have := c.isLt; omega
          have h2 : (s + d1 + d2) % (2 * m + 1) =
              ((b.val + (2 * m + 1) - a.val) + (c.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c.val)) % (2 * m + 1) := by
            simp [s, d1, d2, Nat.add_mod]
          rw [h2, h1, Nat.mul_mod_left]
        have htot : s + d1 + d2 = 2 * m + 1 :=
          mod_eq_zero_of_lt_two_mul (by omega) (by omega) hmod
        omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c1 hc1 c2 hc2 heq
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      simp only [rotTournament, decide_eq_true_eq] at h1 h2
      have hv := congrArg Fin.val heq; dsimp at hv
      have hsum1 : s + (c1.val + (2 * m + 1) - b.val) % (2 * m + 1) +
          (a.val + (2 * m + 1) - c1.val) % (2 * m + 1) = 2 * m + 1 := by
        have hmod : (s + (c1.val + (2 * m + 1) - b.val) % (2 * m + 1) +
            (a.val + (2 * m + 1) - c1.val) % (2 * m + 1)) % (2 * m + 1) = 0 := by
          have ha := a.isLt; have hb := b.isLt; have hc := c1.isLt
          have he : (b.val + (2 * m + 1) - a.val) + (c1.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c1.val) =
              3 * (2 * m + 1) := by omega
          calc _ = ((b.val + (2 * m + 1) - a.val) + (c1.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c1.val)) % (2 * m + 1) := by
                simp [s, Nat.add_mod]
            _ = 0 := by rw [he, Nat.mul_mod_left]
        exact mod_eq_zero_of_lt_two_mul (by omega) (by omega) hmod
      have hsum2 : s + (c2.val + (2 * m + 1) - b.val) % (2 * m + 1) +
          (a.val + (2 * m + 1) - c2.val) % (2 * m + 1) = 2 * m + 1 := by
        have hmod : (s + (c2.val + (2 * m + 1) - b.val) % (2 * m + 1) +
            (a.val + (2 * m + 1) - c2.val) % (2 * m + 1)) % (2 * m + 1) = 0 := by
          have ha := a.isLt; have hb := b.isLt; have hc := c2.isLt
          have he : (b.val + (2 * m + 1) - a.val) + (c2.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c2.val) =
              3 * (2 * m + 1) := by omega
          calc _ = ((b.val + (2 * m + 1) - a.val) + (c2.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c2.val)) % (2 * m + 1) := by
                simp [s, Nat.add_mod]
            _ = 0 := by rw [he, Nat.mul_mod_left]
        exact mod_eq_zero_of_lt_two_mul (by omega) (by omega) hmod
      have hd_eq : (c1.val + (2 * m + 1) - b.val) % (2 * m + 1) = (c2.val + (2 * m + 1) - b.val) % (2 * m + 1) := by omega
      apply Fin.ext
      have hc1_lt := c1.isLt; have hc2_lt := c2.isLt; have hb_lt := b.isLt
      have hr1 : (b.val + (c1.val + (2 * m + 1) - b.val)) % (2 * m + 1) = c1.val := by
        rw [show b.val + (c1.val + (2 * m + 1) - b.val) = c1.val + (2 * m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hc1_lt]
      have hr2 : (b.val + (c2.val + (2 * m + 1) - b.val)) % (2 * m + 1) = c2.val := by
        rw [show b.val + (c2.val + (2 * m + 1) - b.val) = c2.val + (2 * m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hc2_lt]
      rw [← hr1, ← hr2, Nat.add_mod, hd_eq, ← Nat.add_mod]
    · intro j _
      let d1 : ℕ := m + 1 - s + j.val
      let c : Fin (2 * m + 1) := ⟨(b.val + d1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hd1_rng : 1 ≤ d1 ∧ d1 ≤ m := by have := j.isLt; dsimp only [d1]; omega
      have hcb : (c.val + (2 * m + 1) - b.val) % (2 * m + 1) = d1 := by
        have hb_lt := b.isLt
        by_cases hlt : b.val + d1 < 2 * m + 1
        · simp only [c, Nat.mod_eq_of_lt hlt]
          rw [show b.val + d1 + (2 * m + 1) - b.val = d1 + (2 * m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hmod : (b.val + d1) % (2 * m + 1) = b.val + d1 - (2 * m + 1) :=
            mod_sub_of_ge (by omega) (by omega)
          simp only [c, hmod]
          rw [show b.val + d1 - (2 * m + 1) + (2 * m + 1) - b.val = d1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hca : (a.val + (2 * m + 1) - c.val) % (2 * m + 1) = 2 * m + 1 - s - d1 := by
        have hsum_mod : (s + d1 + (a.val + (2 * m + 1) - c.val) % (2 * m + 1)) % (2 * m + 1) = 0 := by
          have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
          have h1 : (b.val + (2 * m + 1) - a.val) + (c.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c.val) =
              3 * (2 * m + 1) := by omega
          calc _ = ((b.val + (2 * m + 1) - a.val) + (c.val + (2 * m + 1) - b.val) + (a.val + (2 * m + 1) - c.val)) % (2 * m + 1) := by
                rw [← hcb]; simp [s, Nat.add_mod]
            _ = 0 := by rw [h1, Nat.mul_mod_left]
        have hlt2 : (a.val + (2 * m + 1) - c.val) % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt _ (by omega)
        have hsd_rng : m + 1 ≤ s + d1 ∧ s + d1 ≤ 2 * m := by have := j.isLt; dsimp only [d1]; omega
        have htot := mod_eq_zero_of_lt_two_mul (by omega) (by omega) hsum_mod
        omega
      have hca_rng : 1 ≤ 2 * m + 1 - s - d1 ∧ 2 * m + 1 - s - d1 ≤ m := by
        have := j.isLt; dsimp only [d1]; omega
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp only [rotTournament, decide_eq_true_eq, hcb]; exact hd1_rng
      · simp only [rotTournament, decide_eq_true_eq, hca]; exact hca_rng
      · apply Fin.ext; dsimp only; rw [hcb]; dsimp only [d1]; omega
  rw [hcard, Finset.card_univ, Fintype.card_fin]

/-- **Rotational Step-`m` Zero-Leakage 1-Factor Theorem (`V72` Thm 4.2(2) Core):**
    On `T₀ := rotTournament m` (`m ≥ 1`), the step-`m` 1-factor `w₀(a, b) := 1_{(b-a) ≡ m}`
    is a `1`-balanced Birkhoff flow (`W ∈ F(T₀)`) with **identically ZERO transitive leakage**
    `Leak_{ab}(w₀) = 0`, exact `L_{ab} = R_{ab} = 1` on every arc, and exact cost
    `⟨c₃, w₀⟩ = C(2m + 1, 2)`! -/
theorem rotational_stepM_zeroLeakage (m : ℕ) (hm : 1 ≤ m) :
    let T0 := rotTournament m
    let w0 : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ := fun a b =>
      if (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m then 1 else 0
    IsBirkhoffTournamentFlow T0 w0 ∧
    (∀ a b : Fin (2 * m + 1), T0.adj a b = true → transLeakage T0 w0 a b = 0) ∧
    (∀ a b : Fin (2 * m + 1), T0.adj a b = true →
      (∑ c : Fin (2 * m + 1), if T0.adj b c = true ∧ T0.adj c a = true then w0 c a else 0) = 1 ∧
      (∑ c : Fin (2 * m + 1), if T0.adj b c = true ∧ T0.adj c a = true then w0 b c else 0) = 1) ∧
    (∑ a : Fin (2 * m + 1), ∑ b : Fin (2 * m + 1),
      if T0.adj a b = true then (tournamentC3Count T0 a b : ℝ) * w0 a b else 0) =
      (((2 * m + 1) * (2 * m) : ℕ) : ℝ) / 2 := by
  intro T0 w0
  let σ : Fin (2 * m + 1) → Fin (2 * m + 1) := fun a => ⟨(a.val + m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  let τ : Fin (2 * m + 1) → Fin (2 * m + 1) := fun a => ⟨(a.val + (m + 1)) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  have hstep_iff : ∀ a b : Fin (2 * m + 1),
      (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m ↔ b = σ a := fun a b => by
    have ha := a.isLt; have hb := b.isLt
    constructor
    · intro h; apply Fin.ext; dsimp only [σ]
      have h1 : (a.val + (b.val + (2 * m + 1) - a.val)) % (2 * m + 1) = b.val := by
        rw [show a.val + (b.val + (2 * m + 1) - a.val) = b.val + (2 * m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      rw [← h1, Nat.add_mod, h, Nat.mod_add_mod]
    · rintro rfl; dsimp only [σ]
      by_cases hlt : a.val + m < 2 * m + 1
      · rw [Nat.mod_eq_of_lt hlt, show a.val + m + (2 * m + 1) - a.val = m + (2 * m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (a.val + m) % (2 * m + 1) = a.val + m - (2 * m + 1) :=
          mod_sub_of_ge (by omega) (by have := a.isLt; omega)
        rw [hmod, show a.val + m - (2 * m + 1) + (2 * m + 1) - a.val = m by omega,
          Nat.mod_eq_of_lt (by omega)]
  have hstep_iff_left : ∀ a b : Fin (2 * m + 1),
      (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m ↔ a = τ b := fun a b => by
    rw [hstep_iff]
    constructor
    · rintro rfl; apply Fin.ext; dsimp only [σ, τ]
      have ha := a.isLt
      rw [Nat.mod_add_mod, show a.val + m + (m + 1) = a.val + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · rintro rfl; apply Fin.ext; dsimp only [σ, τ]
      have hb := b.isLt
      rw [Nat.mod_add_mod, show b.val + (m + 1) + m = b.val + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hσ_adj : ∀ a : Fin (2 * m + 1), T0.adj a (σ a) = true := fun a => by
    simp only [T0, rotTournament, decide_eq_true_eq, (hstep_iff a (σ a)).mpr rfl]; omega
  have hτ_adj : ∀ b : Fin (2 * m + 1), T0.adj (τ b) b = true := fun b => by
    simp only [T0, rotTournament, decide_eq_true_eq, (hstep_iff_left (τ b) b).mpr rfl]; omega
  have hFlow : IsBirkhoffTournamentFlow T0 w0 := by
    refine ⟨fun a b => by dsimp only [w0]; split_ifs <;> norm_num, ?_, ?_⟩
    · intro a
      rw [Finset.sum_eq_single (σ a)]
      · simp [w0, hσ_adj a, (hstep_iff a (σ a)).mpr rfl]
      · intro b _ hne; simp [w0, show ¬((b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m) from fun h => hne ((hstep_iff a b).mp h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b
      rw [Finset.sum_eq_single (τ b)]
      · simp [w0, hτ_adj b, (hstep_iff_left (τ b) b).mpr rfl]
      · intro a _ hne; simp [w0, show ¬((b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m) from fun h => hne ((hstep_iff_left a b).mp h)]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Key zero-leakage lemma: if `a → b`, then `σ b → a` and `b → τ a`!
  have hclose_R : ∀ a b : Fin (2 * m + 1), T0.adj a b = true → T0.adj (σ b) a = true := fun a b hab => by
    set s := (b.val + (2 * m + 1) - a.val) % (2 * m + 1)
    have hs : 1 ≤ s ∧ s ≤ m := by simpa [T0, rotTournament, s] using hab
    have hstep_bσ : ((σ b).val + (2 * m + 1) - b.val) % (2 * m + 1) = m := (hstep_iff b (σ b)).mpr rfl
    have hmod : (s + m + (a.val + (2 * m + 1) - (σ b).val) % (2 * m + 1)) % (2 * m + 1) = 0 := by
      have ha := a.isLt; have hb := b.isLt; have hc := (σ b).isLt
      have h1 : (b.val + (2 * m + 1) - a.val) + ((σ b).val + (2 * m + 1) - b.val) +
          (a.val + (2 * m + 1) - (σ b).val) = 3 * (2 * m + 1) := by omega
      have hlhs : (s + m + (a.val + (2 * m + 1) - (σ b).val) % (2 * m + 1)) % (2 * m + 1) =
          (s + ((σ b).val + (2 * m + 1) - b.val) % (2 * m + 1) + (a.val + (2 * m + 1) - (σ b).val) % (2 * m + 1)) % (2 * m + 1) := by
        rw [hstep_bσ]
      calc _ = (s + ((σ b).val + (2 * m + 1) - b.val) % (2 * m + 1) + (a.val + (2 * m + 1) - (σ b).val) % (2 * m + 1)) % (2 * m + 1) := hlhs
        _ = ((b.val + (2 * m + 1) - a.val) + ((σ b).val + (2 * m + 1) - b.val) +
              (a.val + (2 * m + 1) - (σ b).val)) % (2 * m + 1) := by simp [s, Nat.add_mod]
        _ = 0 := by rw [h1, Nat.mul_mod_left]
    have hlt := Nat.mod_lt (a.val + (2 * m + 1) - (σ b).val) (by omega : 0 < 2 * m + 1)
    have htot := mod_eq_zero_of_lt_two_mul (by omega) (by omega) hmod
    simp only [T0, rotTournament, decide_eq_true_eq]; omega
  have hclose_L : ∀ a b : Fin (2 * m + 1), T0.adj a b = true → T0.adj b (τ a) = true := fun a b hab => by
    set s := (b.val + (2 * m + 1) - a.val) % (2 * m + 1)
    have hs : 1 ≤ s ∧ s ≤ m := by simpa [T0, rotTournament, s] using hab
    have hstep_τa : (a.val + (2 * m + 1) - (τ a).val) % (2 * m + 1) = m := (hstep_iff_left (τ a) a).mpr rfl
    have hmod : (s + ((τ a).val + (2 * m + 1) - b.val) % (2 * m + 1) + m) % (2 * m + 1) = 0 := by
      have ha := a.isLt; have hb := b.isLt; have hc := (τ a).isLt
      have h1 : (b.val + (2 * m + 1) - a.val) + ((τ a).val + (2 * m + 1) - b.val) +
          (a.val + (2 * m + 1) - (τ a).val) = 3 * (2 * m + 1) := by omega
      have hlhs : (s + ((τ a).val + (2 * m + 1) - b.val) % (2 * m + 1) + m) % (2 * m + 1) =
          (s + ((τ a).val + (2 * m + 1) - b.val) % (2 * m + 1) + (a.val + (2 * m + 1) - (τ a).val) % (2 * m + 1)) % (2 * m + 1) := by
        rw [hstep_τa]
      calc _ = (s + ((τ a).val + (2 * m + 1) - b.val) % (2 * m + 1) + (a.val + (2 * m + 1) - (τ a).val) % (2 * m + 1)) % (2 * m + 1) := hlhs
        _ = ((b.val + (2 * m + 1) - a.val) + ((τ a).val + (2 * m + 1) - b.val) +
              (a.val + (2 * m + 1) - (τ a).val)) % (2 * m + 1) := by simp [s, Nat.add_mod]
        _ = 0 := by rw [h1, Nat.mul_mod_left]
    have hlt := Nat.mod_lt ((τ a).val + (2 * m + 1) - b.val) (by omega : 0 < 2 * m + 1)
    have htot := mod_eq_zero_of_lt_two_mul (by omega) (by omega) hmod
    simp only [T0, rotTournament, decide_eq_true_eq]; omega
  refine ⟨hFlow, ?_, ?_, ?_⟩
  · intro a b hab; unfold transLeakage
    have h1 : (∑ z : Fin (2 * m + 1), if T0.adj a z = true ∧ T0.adj b z = true then w0 b z else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => by
        by_cases hzb : z = σ b
        · subst hzb; simp [T0.antisymm _ _ (hclose_R a b hab)]
        · simp [w0, show ¬((z.val + (2 * m + 1) - b.val) % (2 * m + 1) = m) from fun h => hzb ((hstep_iff b z).mp h)]
    have h2 : (∑ z : Fin (2 * m + 1), if T0.adj z a = true ∧ T0.adj z b = true then w0 z a else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => by
        by_cases hza : z = τ a
        · subst hza; simp [T0.antisymm _ _ (hclose_L a b hab)]
        · simp [w0, show ¬((a.val + (2 * m + 1) - z.val) % (2 * m + 1) = m) from fun h => hza ((hstep_iff_left z a).mp h)]
    rw [h1, h2, add_zero]
  · intro a b hab; constructor
    · rw [Finset.sum_eq_single (τ a)]
      · simp [w0, hclose_L a b hab, hτ_adj a, (hstep_iff_left (τ a) a).mpr rfl]
      · intro c _ hne
        simp [w0, show ¬((a.val + (2 * m + 1) - c.val) % (2 * m + 1) = m) from fun h => hne ((hstep_iff_left c a).mp h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (σ b)]
      · simp [w0, hσ_adj b, hclose_R a b hab, (hstep_iff b (σ b)).mpr rfl]
      · intro c _ hne
        simp [w0, show ¬((c.val + (2 * m + 1) - b.val) % (2 * m + 1) = m) from fun h => hne ((hstep_iff b c).mp h)]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hper : ∀ a : Fin (2 * m + 1),
        (∑ b : Fin (2 * m + 1), if T0.adj a b = true then (tournamentC3Count T0 a b : ℝ) * w0 a b else 0) = (m : ℝ) := fun a => by
      rw [Finset.sum_eq_single (σ a)]
      · rw [ite_eq_left (hσ_adj a), rotTournament_c3_eq m a (σ a) (hσ_adj a)]
        simp [w0, (hstep_iff a (σ a)).mpr rfl]
      · intro b _ hne; simp [w0, show ¬((b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m) from fun h => hne ((hstep_iff a b).mp h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- **Rotational `Tilted-Birkhoff-Cob` Rank-1 Bilinear Tensor Composition (`V72` Thm 4.2(2)):**
    For ANY `m ≥ 1, k ≥ 1` and ANY equal-size inner blocks `Ts : Fin (2m+1) → OrientedDigraph k`
    admitting `β_in`-tilted Birkhoff cochains `(ωs a, θs a)` with mean-zero `θs a ∈ [-1, 1]^k`
    and dual values `≤ C(k, 2)`, the Rank-1 Bilinear Tensor Coboundary over the zero-leakage
    step-`m` 1-factor of `rotTournament m` yields a `(1 + β_in)`-tilted Birkhoff cochain
    `(ωc, θc)` (`θc ∈ [-1, 1]`) on `lexSubEqual (rotTournament m) Ts` (`N = (2m+1)k`) with
    `cyclicCoboundaryDualVal ≤ C(N, 2)`! -/
theorem rotational_zeroLeakage_tiltedBirkhoff_tensor_composition {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    (Ts : Fin (2 * m + 1) → OrientedDigraph k)
    (βin : ℝ) (ωs : Fin (2 * m + 1) → Fin k → Fin k → ℝ) (θs : Fin (2 * m + 1) → Fin k → ℝ)
    (hωs_nn : ∀ a u v, 0 ≤ ωs a u v)
    (hBals : ∀ a, IsTiltedRowColBalanced (Ts a) βin (θs a) (ωs a))
    (hθ_rng : ∀ a u, -1 ≤ θs a u ∧ θs a u ≤ 1)
    (hθ_zero : ∀ a, ∑ u : Fin k, θs a u = 0)
    (hVals : ∀ a, cyclicCoboundaryDualVal (Ts a) (ωs a) (θs a) ≤ ((k * (k - 1) : ℕ) : ℝ) / 2) :
    let T0 := rotTournament m
    let T := lexSubEqual T0 Ts
    let w0 : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ := fun a b =>
      if (b.val + (2 * m + 1) - a.val) % (2 * m + 1) = m then 1 else 0
    let ωc : Fin ((2 * m + 1) * k) → Fin ((2 * m + 1) * k) → ℝ := fun x y =>
      let p := finProdFinEquiv.symm x
      let q := finProdFinEquiv.symm y
      if p.1 = q.1 then ωs p.1 p.2 q.2
      else (w0 p.1 q.1 / (k : ℝ)) * (1 - θs p.1 p.2) * (1 + θs q.1 q.2)
    let θc : Fin ((2 * m + 1) * k) → ℝ := fun x =>
      let p := finProdFinEquiv.symm x; θs p.1 p.2
    (∀ x y, 0 ≤ ωc x y) ∧
    (∀ x, -1 ≤ θc x ∧ θc x ≤ 1) ∧
    IsTiltedRowColBalanced T (1 + βin) θc ωc ∧
    cyclicCoboundaryDualVal T ωc θc ≤ ((((2 * m + 1) * k) * ((2 * m + 1) * k - 1) : ℕ) : ℝ) / 2 := by
  intro T0 T w0 ωc θc
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hZL := rotational_stepM_zeroLeakage m hm
  have hR1 := rank1Tensor_coboundary_composition hk T0 Ts w0 hZL.1.1
    (fun a b hab => le_of_eq (hZL.2.2.1 a b hab).1.symm)
    (fun a b hab => le_of_eq (hZL.2.2.1 a b hab).2.symm)
    ωs θs hθ_rng hθ_zero
  have h1m : ∀ a, ∑ u : Fin k, (1 - θs a u) = (k : ℝ) := fun a => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hθ_zero a, sub_zero]
  have h1p : ∀ a, ∑ u : Fin k, (1 + θs a u) = (k : ℝ) := fun a => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hθ_zero a, add_zero]
  have hnn : ∀ x y, 0 ≤ ωc x y := fun x y => by
    by_cases h1 : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · dsimp only [ωc]; rw [ite_eq_left h1]; exact hωs_nn _ _ _
    · exact hR1.1 x y h1
  have hBal : IsTiltedRowColBalanced T (1 + βin) θc ωc := by
    constructor
    · intro x
      rcases finProdFinEquiv.surjective x with ⟨⟨a, u⟩, rfl⟩
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hin : (∑ v : Fin k, if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
            ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) else 0) = βin * (1 - θs a u) := by
        have heq : (∑ v : Fin k, if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = true then
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) else 0) =
            ∑ v : Fin k, if (Ts a).adj u v = true then ωs a u v else 0 :=
          Finset.sum_congr rfl fun v _ => by simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, ↓reduceIte]
        rw [heq, (hBals a).1 u]
      have hout : (∑ b ∈ Finset.univ.erase a, ∑ v : Fin k,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) = 1 - θs a u := by
        have heq : (∑ b ∈ Finset.univ.erase a, ∑ v : Fin k,
              if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
                ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
            (1 - θs a u) * (∑ b : Fin (2 * m + 1), if T0.adj a b = true then w0 a b else 0) := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          simp only [T0.irrefl, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
          simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, hne, ↓reduceIte]
          by_cases hab : T0.adj a b = true
          · simp only [hab, ↓reduceIte]
            rw [← Finset.mul_sum, h1p b]; field_simp [ne_of_gt hkR]
          · simp [hab]
        rw [heq, hZL.1.2.1 a]; ring
      rw [hin, hout]; simp only [θc, Equiv.symm_apply_apply]; ring
    · intro y
      rcases finProdFinEquiv.surjective y with ⟨⟨b, v⟩, rfl⟩
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have hin : (∑ u : Fin k, if T.adj (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) = true then
            ωc (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) else 0) = βin * (1 + θs b v) := by
        have heq : (∑ u : Fin k, if T.adj (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) = true then
              ωc (finProdFinEquiv (b, u)) (finProdFinEquiv (b, v)) else 0) =
            ∑ u : Fin k, if (Ts b).adj u v = true then ωs b u v else 0 :=
          Finset.sum_congr rfl fun u _ => by simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, ↓reduceIte]
        rw [heq, (hBals b).2 v]
      have hout : (∑ a ∈ Finset.univ.erase b, ∑ u : Fin k,
            if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
              ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) = 1 + θs b v := by
        have heq : (∑ a ∈ Finset.univ.erase b, ∑ u : Fin k,
              if T.adj (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) = true then
                ωc (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) else 0) =
            (1 + θs b v) * (∑ a : Fin (2 * m + 1), if T0.adj a b = true then w0 a b else 0) := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
          simp only [T0.irrefl, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : a ≠ b := (Finset.mem_erase.mp ha).1
          simp only [T, lexSubEqual, ωc, Equiv.symm_apply_apply, hne, ↓reduceIte]
          by_cases hab : T0.adj a b = true
          · simp only [hab, ↓reduceIte]
            have hfac : ∀ u : Fin k, (w0 a b / (k : ℝ)) * (1 - θs a u) * (1 + θs b v) =
                ((w0 a b / (k : ℝ)) * (1 + θs b v)) * (1 - θs a u) := fun _ => by ring
            simp_rw [hfac, ← Finset.mul_sum, h1m a]; field_simp [ne_of_gt hkR]
          · simp [hab]
        rw [heq, hZL.1.2.2 b]; ring
      rw [hin, hout]; simp only [θc, Equiv.symm_apply_apply]; ring
  have hval : cyclicCoboundaryDualVal T ωc θc ≤ ((((2 * m + 1) * k) * ((2 * m + 1) * k - 1) : ℕ) : ℝ) / 2 := by
    have hsum_in : (∑ a : Fin (2 * m + 1), cyclicCoboundaryDualVal (Ts a) (ωs a) (θs a)) ≤
        ((2 * m + 1 : ℕ) : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by
      calc _ ≤ ∑ _a : Fin (2 * m + 1), (((k * (k - 1) : ℕ) : ℝ) / 2) := Finset.sum_le_sum fun a _ => hVals a
        _ = ((2 * m + 1 : ℕ) : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hnat : k * k * ((2 * m + 1) * (2 * m)) + (2 * m + 1) * (k * (k - 1)) =
        ((2 * m + 1) * k) * ((2 * m + 1) * k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
          simp only [Nat.add_sub_cancel]
          have : (2 * m + 1) * (k' + 1) - 1 = 2 * m * k' + 2 * m + k' := by
            rw [show (2 * m + 1) * (k' + 1) = (2 * m * k' + 2 * m + k') + 1 by ring, Nat.add_sub_cancel]
          rw [this]; ring
    have hnatR : (k : ℝ) ^ 2 * ((((2 * m + 1) * (2 * m) : ℕ) : ℝ) / 2) +
        ((2 * m + 1 : ℕ) : ℝ) * (((k * (k - 1) : ℕ) : ℝ) / 2) =
        ((((2 * m + 1) * k) * ((2 * m + 1) * k - 1) : ℕ) : ℝ) / 2 := by
      have hR : ((k * k * ((2 * m + 1) * (2 * m)) + (2 * m + 1) * (k * (k - 1)) : ℕ) : ℝ) =
          ((((2 * m + 1) * k) * ((2 * m + 1) * k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have h1 : ((k * k * ((2 * m + 1) * (2 * m)) : ℕ) : ℝ) =
          (k : ℝ) ^ 2 * (((2 * m + 1) * (2 * m) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, sq]
      have h2 : (((2 * m + 1) * (k * (k - 1)) : ℕ) : ℝ) =
          ((2 * m + 1 : ℕ) : ℝ) * ((k * (k - 1) : ℕ) : ℝ) := Nat.cast_mul _ _
      rw [Nat.cast_add, h1, h2] at hR; linarith
    have hR2 := hR1.2
    rw [hZL.2.2.2] at hR2
    dsimp only [T, ωc, θc] at hR2 ⊢
    linarith
  exact ⟨hnn, fun x => hθ_rng _ _, hBal, hval⟩

/-- **Unconditional `Tilted-Birkhoff-Cob` Closure of ALL Non-Regular Blowups `T_{2m+1}^{rot}[TT_k]` (`V72` Thm 4.2(2)):**
    Every `T_{2m+1}^{rot}[TT_k]` (`m ≥ 1, k ≥ 1`, including `T_5[TT_8]` which refuted untitled
    `Birkhoff-Cob` and `θ ∈ [-1/2, 1/2]`) admits an explicit `β = 1`, `θ ∈ [-1, 1]` tilted
    Birkhoff coboundary certificate with `Obj_cob(w, θ) ≤ C(N, 2)`! -/
theorem rotational_blowup_TTk_tiltedBirkhoff_closure {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k) :
    let T := lexSubEqual (rotTournament m) (fun _ => transTournament k)
    ∃ (w : Fin ((2 * m + 1) * k) → Fin ((2 * m + 1) * k) → ℝ) (θ : Fin ((2 * m + 1) * k) → ℝ),
      (∀ x y, 0 ≤ w x y) ∧ (∀ x, -1 ≤ θ x ∧ θ x ≤ 1) ∧
      IsTiltedRowColBalanced T 1 θ w ∧
      cyclicCoboundaryDualVal T w θ ≤ ((((2 * m + 1) * k) * ((2 * m + 1) * k - 1) : ℕ) : ℝ) / 2 := by
  intro T
  let θTT : Fin k → ℝ := fun i =>
    if 2 * i.val + 1 < k then -1 else if 2 * i.val + 1 = k then 0 else 1
  have hθ_rng : ∀ i : Fin k, -1 ≤ θTT i ∧ θTT i ≤ 1 := fun i => by
    dsimp only [θTT]; split_ifs <;> norm_num
  have hθ_zero : ∑ i : Fin k, θTT i = 0 := by
    -- Exact involution `i ↦ k - 1 - i` negates `θTT`!
    let rev : Equiv.Perm (Fin k) :=
      { toFun := fun i => ⟨k - 1 - i.val, by have := i.isLt; omega⟩
        invFun := fun i => ⟨k - 1 - i.val, by have := i.isLt; omega⟩
        left_inv := fun i => Fin.ext (by have := i.isLt; dsimp; omega)
        right_inv := fun i => Fin.ext (by have := i.isLt; dsimp; omega) }
    have hneg : ∀ i : Fin k, θTT (rev i) = -θTT i := fun i => by
      have hi := i.isLt
      dsimp only [θTT, rev, Equiv.coe_fn_mk]
      split_ifs <;> first | omega | norm_num
    have hsum_eq : ∑ i : Fin k, θTT (rev i) = ∑ i : Fin k, θTT i := Equiv.sum_comp rev θTT
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith
  have hTT_val : cyclicCoboundaryDualVal (transTournament k) (fun _ _ => 0) θTT ≤
      ((k * (k - 1) : ℕ) : ℝ) / 2 := by
    have hlap0 : ∀ i j : Fin k, cyclicCoboundaryLaplacian (transTournament k) (fun _ _ => 0) i j = 0 := fun i j => by
      unfold cyclicCoboundaryLaplacian; simp
    unfold cyclicCoboundaryDualVal
    simp_rw [hlap0, mul_zero, ite_self, Finset.sum_const_zero, zero_add, sub_zero]
    -- Count pairs `i < j`: whenever `θTT i = -1` and `θTT j = 1`, `max(2 + θTT i - θTT j, 0) = 0`!
    -- Even cleaner: pointwise `∑_{i < j} (2 + θTT i - θTT j) ≤ k(k - 1) / 2`!
    -- Wait: `2 + θTT i - θTT j ≥ 0` ALWAYS (since `θTT ∈ [-1, 1]`), so `max(2 + θTT i - θTT j, 0) = 2 + θTT i - θTT j`!
    have hmax_eq : ∀ i j : Fin k, max (2 + θTT i - θTT j) 0 = 2 + θTT i - θTT j := fun i j =>
      max_eq_left (by linarith [(hθ_rng i).1, (hθ_rng j).2])
    simp_rw [hmax_eq]
    have hsplit : (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then 2 + θTT i - θTT j else 0) =
        ((k * (k - 1) : ℕ) : ℝ) + ∑ i : Fin k, ((((k - 1 - i.val : ℕ) : ℝ) - (i.val : ℝ)) * θTT i) := by
      have h1 : (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then (2 : ℝ) else 0) =
          ((k * (k - 1) : ℕ) : ℝ) := by
        have hT_tt : IsTournament (transTournament k) := fun i j hij => by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp only [transTournament, decide_eq_true_eq]; omega
        have h1' := tournament_arc_sum_one (transTournament k) hT_tt
        have h2 : (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then (2 : ℝ) else 0) =
            2 * (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h2, h1']; ring
      have h2 : (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then θTT i else 0) =
          ∑ i : Fin k, ((k - 1 - i.val : ℕ) : ℝ) * θTT i :=
        Finset.sum_congr rfl fun i _ => by
          have hcard : (Finset.univ.filter fun j : Fin k => i.val < j.val).card = k - 1 - i.val := by
            have heq : (Finset.univ.filter fun j : Fin k => i.val < j.val) =
                (Finset.Ico (i.val + 1) k).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
                Subtype.exists, Finset.mem_Ico]
              constructor
              · intro h; exact ⟨j.val, ⟨by omega, j.isLt⟩, Fin.ext rfl⟩
              · rintro ⟨x, ⟨hx1, _⟩, hx2⟩; have := congrArg Fin.val hx2; dsimp at this; omega
            rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Nat.card_Ico]; omega
          simp only [transTournament, decide_eq_true_eq]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
      have h3 : (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then θTT j else 0) =
          ∑ j : Fin k, (j.val : ℝ) * θTT j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by
          have hcard : (Finset.univ.filter fun i : Fin k => i.val < j.val).card = j.val := by
            have heq : (Finset.univ.filter fun i : Fin k => i.val < j.val) =
                (Finset.range j.val).attach.image (fun x => ⟨x.1, (Finset.mem_range.mp x.2).trans j.isLt⟩) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
                Subtype.exists, Finset.mem_range]
              constructor
              · intro h; exact ⟨i.val, h, Fin.ext rfl⟩
              · rintro ⟨x, hx1, hx2⟩; have := congrArg Fin.val hx2; dsimp at this; omega
            rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          simp only [transTournament, decide_eq_true_eq]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
      have hsp : (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then 2 + θTT i - θTT j else 0) =
          (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then (2 : ℝ) else 0) +
          (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then θTT i else 0) -
          (∑ i : Fin k, ∑ j : Fin k, if (transTournament k).adj i j = true then θTT j else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsp, h1, h2, h3, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    -- Show `∑ i, ((k - 1 - i) - i) * θTT i ≤ - k(k - 1) / 2`!
    -- Notice: `((k - 1 - i) - i) * θTT i = -|(k - 1) - 2 i|`!
    have hterm_neg : ∀ i : Fin k, (((k - 1 - i.val : ℕ) : ℝ) - (i.val : ℝ)) * θTT i =
        -|((k : ℝ) - 1) - 2 * (i.val : ℝ)| := fun i => by
      have hi := i.isLt
      have hsub : ((k - 1 - i.val : ℕ) : ℝ) - (i.val : ℝ) = ((k : ℝ) - 1) - 2 * (i.val : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hsub]; dsimp only [θTT]
      split_ifs with h1 h2
      · have hpos : 0 ≤ ((k : ℝ) - 1) - 2 * (i.val : ℝ) := by
          have : (2 * i.val + 1 : ℝ) < (k : ℝ) := by exact_mod_cast h1
          linarith
        rw [abs_of_nonneg hpos]; ring
      · have heq : ((k : ℝ) - 1) - 2 * (i.val : ℝ) = 0 := by
          have : (2 * i.val + 1 : ℝ) = (k : ℝ) := by exact_mod_cast h2
          linarith
        rw [heq, abs_zero]; ring
      · have hneg : ((k : ℝ) - 1) - 2 * (i.val : ℝ) ≤ 0 := by
          have : (k : ℝ) ≤ (2 * i.val + 1 : ℝ) := by exact_mod_cast (show k ≤ 2 * i.val + 1 by omega)
          linarith
        rw [abs_of_nonpos hneg]; ring
    simp_rw [hterm_neg, Finset.sum_neg_distrib]
    -- Prove `k * (k - 1) / 2 ≤ ∑ i : Fin k, |(k - 1) - 2 * i|` by elementary induction on `k`!
    have habs_ge : ∀ m0 : ℕ, ((m0 * (m0 - 1) : ℕ) : ℝ) / 2 ≤
        ∑ i : Fin m0, |((m0 : ℝ) - 1) - 2 * (i.val : ℝ)| := fun m0 => by
      induction m0 using Nat.strong_induction_on with
      | h m0 ih =>
        match m0 with
        | 0 => simp
        | 1 => simp
        | r + 2 =>
          -- Peel off `i = 0` and `i = r + 1` (each contributes `r + 1`), reducing to `r`!
          have hpeel : (∑ i : Fin (r + 2), |(((r + 2 : ℕ) : ℝ) - 1) - 2 * (i.val : ℝ)|) =
              2 * ((r : ℝ) + 1) + ∑ j : Fin r, |((r : ℝ) - 1) - 2 * (j.val : ℝ)| := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
            have h0 : |(((r + 2 : ℕ) : ℝ) - 1) - 2 * ((0 : Fin (r + 2)).val : ℝ)| = (r : ℝ) + 1 := by
              rw [show (((r + 2 : ℕ) : ℝ) - 1) - 2 * ((0 : Fin (r + 2)).val : ℝ) = (r : ℝ) + 1 by simp; ring,
                abs_of_nonneg (by positivity)]
            have hlast : |(((r + 2 : ℕ) : ℝ) - 1) - 2 * ((Fin.last r).succ.val : ℝ)| = (r : ℝ) + 1 := by
              simp only [Fin.val_succ, Fin.val_last]; push_cast
              rw [show (r : ℝ) + 2 - 1 - 2 * ((r : ℝ) + 1) = -((r : ℝ) + 1) by ring, abs_neg,
                abs_of_nonneg (by positivity)]
            have hmid : (∑ j : Fin r, |(((r + 2 : ℕ) : ℝ) - 1) - 2 * (j.castSucc.succ.val : ℝ)|) =
                ∑ j : Fin r, |((r : ℝ) - 1) - 2 * (j.val : ℝ)| :=
              Finset.sum_congr rfl fun j _ => by
                simp only [Fin.val_succ, Fin.val_castSucc]; congr 1; push_cast; ring
            rw [h0, hlast, hmid]; ring
          rw [hpeel]
          have hih := ih r (by omega)
          have hnat : (r + 2) * (r + 1) = r * (r - 1) + 4 * r + 2 := by
            cases r with
            | zero => simp
            | succ r' => simp; ring
          have hR : (((r + 2) * (r + 1) : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) + 4 * (r : ℝ) + 2 := by
            exact_mod_cast hnat
          rw [show (r + 2) - 1 = r + 1 by omega]
          linarith
    linarith [habs_ge k]
  have hcomp := rotational_zeroLeakage_tiltedBirkhoff_tensor_composition hm hk
    (fun _ => transTournament k) 0 (fun _ _ _ => 0) (fun _ => θTT)
    (fun _ _ _ => le_rfl)
    (fun _ => ⟨fun _ => by simp, fun _ => by simp⟩)
    (fun _ => hθ_rng) (fun _ => hθ_zero) (fun _ => hTT_val)
  rcases hcomp with ⟨h1, h2, h3, h4⟩
  rw [add_zero] at h3
  exact ⟨_, _, h1, h2, h3, h4⟩

/-! ==========================================================================
    Part 3 — Generic Reverse `B_x`-Expansion, Dual All-`k` Closure of
             `T_{3k+2}^{noD}`, & Minimal-Violator Double-Coverage / Super-Hall
    ========================================================================== -/

/-- **Generic Reverse `B_x`-Expansion, Sharp `B_v` Floor, & Global `c₃` Variance Floor (`V72` Thm 5.1):**
    For EVERY regular tournament `T` of order `n = 2 r + 1`:
    1. **Exact Regular `c₃`-Inclusion Identity:** `c₃(x, v) = 1 + |O(x) ∩ I(v)|` for every `x → v`.
    2. **Reverse `B_x`-Expansion & Sharp `B_v` Floor:** For every `v` and nonempty `X ⊆ I(v)` (`k = |X|`),
       - `k (k + 1) ≤ 2 ∑_{x ∈ X} c₃(x, v)`
       - `k + 1 ≤ 2 |N_{B_v}(X)|` (i.e. `|N_{B_v}(X)| ≥ ⌈(k + 1) / 2⌉`)
       - `|N_{G_T}(I_v)| = |N_{B_v}(X)| + ∑_{x ∈ X} c₃(x, v)` and `(k + 1)² ≤ 2 |N_{G_T}(I_v)|`.
    3. **Global `c₃` Degree-Variance Floor:** For EVERY arc subset `I ⊆ E_T`,
       `∑_v d_I⁻(v) (d_I⁻(v) + 1) ≤ 2 ∑_{e ∈ I} c₃(e)` AND `∑_v d_I⁺(v) (d_I⁺(v) + 1) ≤ 2 ∑_{e ∈ I} c₃(e)`! -/
theorem regular_reverse_Bx_expansion_and_Bv_half_floor {n r : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (hreg : T.DoublyRegular r) :
    -- (1) Exact regular `c₃`-inclusion identity
    (∀ x v : Fin n, T.adj x v = true → tournamentC3Count T x v = 1 + (T.outNbrs x ∩ T.inNbrs v).card) ∧
    -- (2) Reverse `B_x`-expansion, sharp `B_v` floor, and `G_T` star expansion
    (∀ (v : Fin n) (X : Finset (Fin n)), X ⊆ T.inNbrs v → X.Nonempty →
      let NBvX : Finset (Fin n) := Finset.univ.filter fun y => y ∈ T.outNbrs v ∧ ∃ x ∈ X, T.adj y x = true
      let Iv : Finset (ArcPair T) := Finset.univ.filter fun e => e.1.2 = v ∧ e.1.1 ∈ X
      let NGT : Finset (ArcPair T) := Finset.univ.filter fun f => ∃ e ∈ Iv, pairwiseC3Adj T e f
      X.card * (X.card + 1) ≤ 2 * (∑ x ∈ X, tournamentC3Count T x v) ∧
      X.card + 1 ≤ 2 * NBvX.card ∧
      NGT.card = NBvX.card + ∑ x ∈ X, tournamentC3Count T x v ∧
      (X.card + 1) ^ 2 ≤ 2 * NGT.card) ∧
    -- (3) Global `c₃` degree-variance floor for arbitrary arc subsets `I ⊆ E_T`
    (∀ I : Finset (ArcPair T),
      (∑ v : Fin n,
        let dIn := (I.filter fun e : ArcPair T => e.1.2 = v).card
        dIn * (dIn + 1)) ≤ 2 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) ∧
      (∑ v : Fin n,
        let dOut := (I.filter fun e : ArcPair T => e.1.1 = v).card
        dOut * (dOut + 1)) ≤ 2 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2)) := by
  have h1 := regular_tournament_c3_eq_one_add_out_inter_in T hT hreg
  have hsum_X : ∀ (v : Fin n) (X : Finset (Fin n)), X ⊆ T.inNbrs v →
      X.card * (X.card + 1) ≤ 2 * (∑ x ∈ X, tournamentC3Count T x v) := by
    intro v X hX
    have hpt : ∀ x ∈ X, 1 + (T.outNbrs x ∩ X).card ≤ tournamentC3Count T x v := fun x hx => by
      have hxv : T.adj x v = true := (Finset.mem_filter.mp (hX hx)).2
      rw [h1 x v hxv]
      exact Nat.add_le_add_left (Finset.card_le_card (Finset.inter_subset_inter_left hX)) 1
    have htour : 2 * (∑ x ∈ X, (T.outNbrs x ∩ X).card) = X.card * (X.card - 1) := by
      have heq : (∑ x ∈ X, (T.outNbrs x ∩ X).card) =
          ∑ x ∈ X, ∑ y ∈ X, if T.adj x y = true then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by
          have hf : T.outNbrs x ∩ X = X.filter fun y => T.adj x y = true := by
            ext y; simp [OrientedDigraph.outNbrs, and_comm]
          rw [hf, Finset.card_filter]
      rw [heq, two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ x ∈ X, (∑ y ∈ X, if T.adj x y = true then 1 else 0) +
          (∑ y ∈ X, if T.adj y x = true then 1 else 0) = X.card - 1 := fun x hx => by
        rw [← Finset.sum_add_distrib]
        have hp : (∑ y ∈ X, ((if T.adj x y = true then 1 else 0) + if T.adj y x = true then 1 else 0)) =
            ∑ y ∈ X, if y ≠ x then 1 else 0 :=
          Finset.sum_congr rfl fun y _ => by
            by_cases hyx : y = x
            · subst hyx; simp [T.irrefl]
            · rcases hT x y (Ne.symm hyx) with h | h <;> simp [hyx, h, T.antisymm _ _ h]
        rw [hp, ← Finset.card_filter, show X.filter (fun y => y ≠ x) = X.erase x by ext y; simp [Finset.mem_erase, and_comm],
          Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have halg : X.card * (X.card + 1) = 2 * X.card + X.card * (X.card - 1) := by
      cases hc : X.card with
      | zero => simp
      | succ m => simp; ring
    omega
  refine ⟨h1, ?_, ?_⟩
  · intro v X hX hXne NBvX Iv NGT
    have hsum := hsum_X v X hX
    have hc3_le : ∀ x ∈ X, tournamentC3Count T x v ≤ NBvX.card := fun x hx => by
      unfold tournamentC3Count
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨_, hvy, hyx⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, x, hx, hyx⟩
    have hNB_mul : ∑ x ∈ X, tournamentC3Count T x v ≤ X.card * NBvX.card := by
      calc _ ≤ ∑ _x ∈ X, NBvX.card := Finset.sum_le_sum hc3_le
        _ = X.card * NBvX.card := by simp [Finset.sum_const, smul_eq_mul]
    have hNB_floor : X.card + 1 ≤ 2 * NBvX.card := by
      have hk_pos : 0 < X.card := Finset.card_pos.mpr hXne
      have hmul : X.card * (X.card + 1) ≤ X.card * (2 * NBvX.card) := by
        calc X.card * (X.card + 1) ≤ 2 * (∑ x ∈ X, tournamentC3Count T x v) := hsum
          _ ≤ 2 * (X.card * NBvX.card) := Nat.mul_le_mul_left 2 hNB_mul
          _ = X.card * (2 * NBvX.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hk_pos
    -- Partition `NGT` into `R_side` (`v → y`, `y ∈ NBvX`) and `L_side` (`y → x`, `x ∈ X`, `v → y`)!
    let Rside : Finset (ArcPair T) := Finset.univ.filter fun f => f.1.1 = v ∧ f.1.2 ∈ NBvX
    let Lside : Finset (ArcPair T) := Finset.univ.filter fun f => f.1.2 ∈ X ∧ T.adj v f.1.1 = true
    have hNGT_eq : NGT = Rside ∪ Lside := by
      ext f
      simp only [NGT, Rside, Lside, Iv, NBvX, pairwiseC3Adj, OrientedDigraph.outNbrs,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨he2, he1⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hf1 : f.1.1 = v := h1.symm.trans he2
          left; refine ⟨hf1, hf1 ▸ f.2, e.1.1, he1, h2⟩
        · right; refine ⟨h1.symm ▸ he1, he2 ▸ h2⟩
      · rintro (⟨hf1, _, x, hx, hfx⟩ | ⟨hf2, hvf⟩)
        · have hxv : T.adj x v = true := (Finset.mem_filter.mp (hX hx)).2
          exact ⟨⟨(x, v), hxv⟩, ⟨rfl, hx⟩, Or.inl ⟨hf1.symm, hfx⟩⟩
        · have hxv : T.adj f.1.2 v = true := (Finset.mem_filter.mp (hX hf2)).2
          exact ⟨⟨(f.1.2, v), hxv⟩, ⟨rfl, hf2⟩, Or.inr ⟨rfl, hvf⟩⟩
    have hdisj : Disjoint Rside Lside := Finset.disjoint_left.mpr fun f h1 h2 => by
      have hf1 : f.1.1 = v := (Finset.mem_filter.mp h1).2.1
      have hvf : T.adj v f.1.1 = true := (Finset.mem_filter.mp h2).2.2
      rw [hf1, T.irrefl] at hvf; cases hvf
    have hRcard : Rside.card = NBvX.card := by
      refine Finset.card_bij (fun f _ => f.1.2) (fun f hf => (Finset.mem_filter.mp hf).2.2) ?_ ?_
      · intro f1 hf1 f2 hf2 heq
        exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hf1).2.1.trans (Finset.mem_filter.mp hf2).2.1.symm) heq)
      · intro y hy
        have hvy : T.adj v y = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2.1).2
        exact ⟨⟨(v, y), hvy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hy⟩, rfl⟩
    have hLcard : Lside.card = ∑ x ∈ X, tournamentC3Count T x v := by
      have hfib : Lside.card = ∑ x ∈ X, (Lside.filter fun f => f.1.2 = x).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := Lside) (t := X)
          (g := fun f => f.1.2) (fun f hf => (Finset.mem_filter.mp hf).2.1)]
        exact Finset.sum_congr rfl fun x _ => (Finset.card_eq_sum_ones _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold tournamentC3Count
      refine Finset.card_bij (fun f _ => f.1.1) ?_ ?_ ?_
      · intro f hf
        have h1 := Finset.mem_filter.mp hf
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.2, h1.2 ▸ f.2⟩
      · intro f1 hf1 f2 hf2 heq
        exact Subtype.ext (Prod.ext heq ((Finset.mem_filter.mp hf1).2.trans (Finset.mem_filter.mp hf2).2.symm))
      · intro y hy
        obtain ⟨_, hvy, hyx⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨(y, x), hyx⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hvy⟩, rfl⟩, rfl⟩
    have hNGT_card : NGT.card = NBvX.card + ∑ x ∈ X, tournamentC3Count T x v := by
      rw [hNGT_eq, Finset.card_union_of_disjoint hdisj, hRcard, hLcard]
    have hsq : (X.card + 1) ^ 2 ≤ 2 * NGT.card := by
      rw [hNGT_card]; nlinarith
    exact ⟨hsum, hNB_floor, hNGT_card, hsq⟩
  · intro I
    have hin : (∑ v : Fin n,
          let dIn := (I.filter fun e : ArcPair T => e.1.2 = v).card
          dIn * (dIn + 1)) ≤ 2 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) := by
      have hfib : ∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2 =
          ∑ v : Fin n, ∑ e ∈ I.filter (fun e : ArcPair T => e.1.2 = v), tournamentC3Count T e.1.1 e.1.2 :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      let Iv := I.filter fun e : ArcPair T => e.1.2 = v
      let Xv : Finset (Fin n) := Iv.image fun e => e.1.1
      have hXv_sub : Xv ⊆ T.inNbrs v := fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have hev : e.1.2 = v := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev ▸ e.2⟩
      have hXv_card : Iv.card = Xv.card := by
        refine Finset.card_bij (fun e _ => e.1.1) (fun e he => Finset.mem_image_of_mem _ he) ?_ ?_
        · intro e1 he1 e2 he2 heq
          exact Subtype.ext (Prod.ext heq ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm))
        · intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩
      have hsum_eq : ∑ e ∈ Iv, tournamentC3Count T e.1.1 e.1.2 = ∑ x ∈ Xv, tournamentC3Count T x v := by
        refine Finset.sum_bij (fun e _ => e.1.1) (fun e he => Finset.mem_image_of_mem _ he) ?_ ?_ ?_
        · intro e1 he1 e2 he2 heq
          exact Subtype.ext (Prod.ext heq ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm))
        · intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩
        · intro e he; rw [(Finset.mem_filter.mp he).2]
      change Iv.card * (Iv.card + 1) ≤ 2 * ∑ e ∈ Iv, tournamentC3Count T e.1.1 e.1.2
      rw [hXv_card, hsum_eq]
      exact hsum_X v Xv hXv_sub
    have hout : (∑ v : Fin n,
          let dOut := (I.filter fun e : ArcPair T => e.1.1 = v).card
          dOut * (dOut + 1)) ≤ 2 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) := by
      have hT_rev : IsTournament T.rev := fun x y hxy => (hT x y hxy).symm
      have hreg_rev : T.rev.DoublyRegular r := ⟨hreg.2, hreg.1⟩
      have hc3_rev : ∀ x v : Fin n, tournamentC3Count T.rev x v = tournamentC3Count T v x := fun x v => by
        unfold tournamentC3Count; congr 1; ext z; simp [OrientedDigraph.rev, and_comm]
      have h1_rev := regular_tournament_c3_eq_one_add_out_inter_in T.rev hT_rev hreg_rev
      have hsum_X_rev : ∀ (v : Fin n) (X : Finset (Fin n)), X ⊆ T.outNbrs v →
          X.card * (X.card + 1) ≤ 2 * (∑ x ∈ X, tournamentC3Count T v x) := by
        intro v X hX
        have hpt : ∀ x ∈ X, 1 + (T.inNbrs x ∩ X).card ≤ tournamentC3Count T v x := fun x hx => by
          have hvx : T.adj v x = true := (Finset.mem_filter.mp (hX hx)).2
          rw [← hc3_rev x v, h1_rev x v hvx]
          have hsub : T.inNbrs x ∩ X ⊆ T.rev.outNbrs x ∩ T.rev.inNbrs v := by
            intro z hz
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_inter.mpr ⟨h1, hX h2⟩
          exact Nat.add_le_add_left (Finset.card_le_card hsub) 1
        have htour : 2 * (∑ x ∈ X, (T.inNbrs x ∩ X).card) = X.card * (X.card - 1) := by
          have heq : (∑ x ∈ X, (T.inNbrs x ∩ X).card) =
              ∑ x ∈ X, ∑ y ∈ X, if T.adj y x = true then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => by
              have hf : T.inNbrs x ∩ X = X.filter fun y => T.adj y x = true := by
                ext y; simp [OrientedDigraph.inNbrs, and_comm]
              rw [hf, Finset.card_filter]
          rw [heq, two_mul]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          have hrow : ∀ x ∈ X, (∑ y ∈ X, if T.adj y x = true then 1 else 0) +
              (∑ y ∈ X, if T.adj x y = true then 1 else 0) = X.card - 1 := fun x hx => by
            rw [← Finset.sum_add_distrib]
            have hp : (∑ y ∈ X, ((if T.adj y x = true then 1 else 0) + if T.adj x y = true then 1 else 0)) =
                ∑ y ∈ X, if y ≠ x then 1 else 0 :=
              Finset.sum_congr rfl fun y _ => by
                by_cases hyx : y = x
                · subst hyx; simp [T.irrefl]
                · rcases hT x y (Ne.symm hyx) with h | h <;> simp [hyx, h, T.antisymm _ _ h]
            rw [hp, ← Finset.card_filter, show X.filter (fun y => y ≠ x) = X.erase x by ext y; simp [Finset.mem_erase, and_comm],
              Finset.card_erase_of_mem hx]
          rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
        have halg : X.card * (X.card + 1) = 2 * X.card + X.card * (X.card - 1) := by
          cases hc : X.card with
          | zero => simp
          | succ m => simp; ring
        omega
      have hfib : ∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2 =
          ∑ v : Fin n, ∑ e ∈ I.filter (fun e : ArcPair T => e.1.1 = v), tournamentC3Count T e.1.1 e.1.2 :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      let Ov := I.filter fun e : ArcPair T => e.1.1 = v
      let Xv : Finset (Fin n) := Ov.image fun e => e.1.2
      have hXv_sub : Xv ⊆ T.outNbrs v := fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have hev : e.1.1 = v := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev ▸ e.2⟩
      have hXv_card : Ov.card = Xv.card := by
        refine Finset.card_bij (fun e _ => e.1.2) (fun e he => Finset.mem_image_of_mem _ he) ?_ ?_
        · intro e1 he1 e2 he2 heq
          exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm) heq)
        · intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩
      have hsum_eq : ∑ e ∈ Ov, tournamentC3Count T e.1.1 e.1.2 = ∑ x ∈ Xv, tournamentC3Count T v x := by
        refine Finset.sum_bij (fun e _ => e.1.2) (fun e he => Finset.mem_image_of_mem _ he) ?_ ?_ ?_
        · intro e1 he1 e2 he2 heq
          exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm) heq)
        · intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩
        · intro e he; rw [(Finset.mem_filter.mp he).2]
      change Ov.card * (Ov.card + 1) ≤ 2 * ∑ e ∈ Ov, tournamentC3Count T e.1.1 e.1.2
      rw [hXv_card, hsum_eq]
      exact hsum_X_rev v Xv hXv_sub
    exact ⟨hin, hout⟩

/-! ### Dual Unconditional All-`k` Closure of the `D_T`-Killer Family `T_{3k+2}^{noD}` -/

/-- The infinite regular `D_T`-killer family `T_{3k+2}^{noD}` (`k = 2m + 3` odd `≥ 3`,
    `t = m + 2`, `n = 3k + 2 = 6m + 11`, regular degree `r = 3m + 5`), presented in its
    canonical rotational decomposition `V = A ⊔ X ⊔ Z`:
    - `A = {0, …, 2m + 4}` (`T[A] ≅ T_{2m+5}^{rot}`, where `0` is the center, `Y = {1..m+2}`, `W = {m+3..2m+4}`),
    - `X = {2m + 5, …, 4m + 7}` (`T[X] ≅ T_{2m+3}^{rot}`),
    - `Z = {4m + 8, …, 6m + 10}` (`T[Z] ≅ T_{2m+3}^{rot}`),
    with cross-block arcs `X → 0`, `0 → Z`, `X → Z`, `A \ {0} → X`, and `Z → A \ {0}`! -/
def t3k2NoD (m : ℕ) : OrientedDigraph (6 * m + 11) where
  adj := fun u v =>
    if huA : u.val < 2 * m + 5 then
      if hvA : v.val < 2 * m + 5 then
        (rotTournament (m + 2)).adj ⟨u.val, huA⟩ ⟨v.val, hvA⟩
      else if v.val < 4 * m + 8 then
        decide (u.val ≠ 0)
      else
        decide (u.val = 0)
    else if huX : u.val < 4 * m + 8 then
      if hvA : v.val < 2 * m + 5 then
        decide (v.val = 0)
      else if hvX : v.val < 4 * m + 8 then
        (rotTournament (m + 1)).adj ⟨u.val - (2 * m + 5), by omega⟩ ⟨v.val - (2 * m + 5), by omega⟩
      else
        true
    else
      if hvA : v.val < 2 * m + 5 then
        decide (v.val ≠ 0)
      else if hvX : v.val < 4 * m + 8 then
        false
      else
        (rotTournament (m + 1)).adj ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩
          ⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩
  irrefl := fun u => by
    by_cases hA : u.val < 2 * m + 5
    · simp only [hA, ↓reduceDIte]; exact (rotTournament (m + 2)).irrefl _
    · by_cases hX : u.val < 4 * m + 8
      · simp only [hA, hX, ↓reduceDIte]; exact (rotTournament (m + 1)).irrefl _
      · simp only [hA, hX, ↓reduceDIte]; exact (rotTournament (m + 1)).irrefl _
  antisymm := fun u v huv => by
    by_cases huA : u.val < 2 * m + 5 <;> by_cases hvA : v.val < 2 * m + 5
    · simp only [huA, hvA, ↓reduceDIte] at huv ⊢
      exact (rotTournament (m + 2)).antisymm _ _ huv
    · by_cases hvX : v.val < 4 * m + 8
      · simp only [huA, hvA, hvX, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at huv ⊢; exact huv
      · simp only [huA, hvA, hvX, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at huv ⊢; exact not_not.mpr huv
    · by_cases huX : u.val < 4 * m + 8
      · simp only [huA, huX, hvA, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at huv ⊢; exact not_not.mpr huv
      · simp only [huA, huX, hvA, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at huv ⊢; exact huv
    · by_cases huX : u.val < 4 * m + 8 <;> by_cases hvX : v.val < 4 * m + 8
      · simp only [huA, huX, hvA, hvX, ↓reduceDIte] at huv ⊢
        exact (rotTournament (m + 1)).antisymm _ _ huv
      · simp only [huA, huX, hvA, hvX, ↓reduceDIte] at huv ⊢
      · simp only [huA, huX, hvA, hvX, ↓reduceDIte] at huv
        cases huv
      · simp only [huA, huX, hvA, hvX, ↓reduceDIte] at huv ⊢
        exact (rotTournament (m + 1)).antisymm _ _ huv

private lemma t3k2NoD_adj_AA (m : ℕ) {u v : Fin (6 * m + 11)} (hu : u.val < 2 * m + 5) (hv : v.val < 2 * m + 5) :
    (t3k2NoD m).adj u v = (rotTournament (m + 2)).adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  simp only [t3k2NoD, hu, hv, ↓reduceDIte]

private lemma t3k2NoD_adj_AX (m : ℕ) {u v : Fin (6 * m + 11)} (hu : u.val < 2 * m + 5)
    (hv1 : 2 * m + 5 ≤ v.val) (hv2 : v.val < 4 * m + 8) :
    (t3k2NoD m).adj u v = decide (u.val ≠ 0) := by
  simp only [t3k2NoD, hu, show ¬(v.val < 2 * m + 5) by omega, hv2, ↓reduceDIte, ↓reduceIte]

private lemma t3k2NoD_adj_AZ (m : ℕ) {u v : Fin (6 * m + 11)} (hu : u.val < 2 * m + 5)
    (hv : 4 * m + 8 ≤ v.val) :
    (t3k2NoD m).adj u v = decide (u.val = 0) := by
  simp only [t3k2NoD, hu, show ¬(v.val < 2 * m + 5) by omega, show ¬(v.val < 4 * m + 8) by omega, ↓reduceDIte, ↓reduceIte]

private lemma t3k2NoD_adj_XA (m : ℕ) {u v : Fin (6 * m + 11)} (hu1 : 2 * m + 5 ≤ u.val) (hu2 : u.val < 4 * m + 8)
    (hv : v.val < 2 * m + 5) :
    (t3k2NoD m).adj u v = decide (v.val = 0) := by
  simp only [t3k2NoD, show ¬(u.val < 2 * m + 5) by omega, hu2, hv, ↓reduceDIte]

private lemma t3k2NoD_adj_XX (m : ℕ) {u v : Fin (6 * m + 11)} (hu1 : 2 * m + 5 ≤ u.val) (hu2 : u.val < 4 * m + 8)
    (hv1 : 2 * m + 5 ≤ v.val) (hv2 : v.val < 4 * m + 8) :
    (t3k2NoD m).adj u v = (rotTournament (m + 1)).adj ⟨u.val - (2 * m + 5), by omega⟩ ⟨v.val - (2 * m + 5), by omega⟩ := by
  simp only [t3k2NoD, show ¬(u.val < 2 * m + 5) by omega, hu2, show ¬(v.val < 2 * m + 5) by omega, hv2, ↓reduceDIte]

private lemma t3k2NoD_adj_XZ (m : ℕ) {u v : Fin (6 * m + 11)} (hu1 : 2 * m + 5 ≤ u.val) (hu2 : u.val < 4 * m + 8)
    (hv : 4 * m + 8 ≤ v.val) :
    (t3k2NoD m).adj u v = true := by
  simp only [t3k2NoD, show ¬(u.val < 2 * m + 5) by omega, hu2, show ¬(v.val < 2 * m + 5) by omega, show ¬(v.val < 4 * m + 8) by omega, ↓reduceDIte]

private lemma t3k2NoD_adj_ZA (m : ℕ) {u v : Fin (6 * m + 11)} (hu : 4 * m + 8 ≤ u.val)
    (hv : v.val < 2 * m + 5) :
    (t3k2NoD m).adj u v = decide (v.val ≠ 0) := by
  simp only [t3k2NoD, show ¬(u.val < 2 * m + 5) by omega, show ¬(u.val < 4 * m + 8) by omega, hv, ↓reduceDIte]

private lemma t3k2NoD_adj_ZX (m : ℕ) {u v : Fin (6 * m + 11)} (hu : 4 * m + 8 ≤ u.val)
    (hv1 : 2 * m + 5 ≤ v.val) (hv2 : v.val < 4 * m + 8) :
    (t3k2NoD m).adj u v = false := by
  simp only [t3k2NoD, show ¬(u.val < 2 * m + 5) by omega, show ¬(u.val < 4 * m + 8) by omega, show ¬(v.val < 2 * m + 5) by omega, hv2, ↓reduceDIte]

private lemma t3k2NoD_adj_ZZ (m : ℕ) {u v : Fin (6 * m + 11)} (hu : 4 * m + 8 ≤ u.val)
    (hv : 4 * m + 8 ≤ v.val) :
    (t3k2NoD m).adj u v = (rotTournament (m + 1)).adj ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩ ⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩ := by
  simp only [t3k2NoD, show ¬(u.val < 2 * m + 5) by omega, show ¬(u.val < 4 * m + 8) by omega, show ¬(v.val < 2 * m + 5) by omega, show ¬(v.val < 4 * m + 8) by omega, ↓reduceDIte]

private lemma rotTournament_doublyRegular (r0 : ℕ) : (rotTournament r0).DoublyRegular r0 := by
  have hO : ∀ a : Fin (2 * r0 + 1), (rotTournament r0).outDeg a = r0 := fun a => by
    change ((rotTournament r0).outNbrs a).card = r0
    unfold OrientedDigraph.outNbrs
    have hcard : (Finset.univ.filter fun b : Fin (2 * r0 + 1) => (rotTournament r0).adj a b = true).card =
        (Finset.univ : Finset (Fin r0)).card := by
      refine Finset.card_bij
        (fun b hb => ⟨(b.val + (2 * r0 + 1) - a.val) % (2 * r0 + 1) - 1, by
          have h := (Finset.mem_filter.mp hb).2; simp only [rotTournament, decide_eq_true_eq] at h; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro b1 hb1 b2 hb2 heq
        have h1 := (Finset.mem_filter.mp hb1).2; have h2 := (Finset.mem_filter.mp hb2).2
        simp only [rotTournament, decide_eq_true_eq] at h1 h2
        have hv := congrArg Fin.val heq; dsimp at hv
        have hd : (b1.val + (2 * r0 + 1) - a.val) % (2 * r0 + 1) = (b2.val + (2 * r0 + 1) - a.val) % (2 * r0 + 1) := by omega
        apply Fin.ext
        have ha := a.isLt; have hb1l := b1.isLt; have hb2l := b2.isLt
        have hr1 : (a.val + (b1.val + (2 * r0 + 1) - a.val)) % (2 * r0 + 1) = b1.val := by
          rw [show a.val + (b1.val + (2 * r0 + 1) - a.val) = b1.val + (2 * r0 + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb1l]
        have hr2 : (a.val + (b2.val + (2 * r0 + 1) - a.val)) % (2 * r0 + 1) = b2.val := by
          rw [show a.val + (b2.val + (2 * r0 + 1) - a.val) = b2.val + (2 * r0 + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb2l]
        rw [← hr1, ← hr2, Nat.add_mod, hd, ← Nat.add_mod]
      · intro j _
        let s := j.val + 1
        let b : Fin (2 * r0 + 1) := ⟨(a.val + s) % (2 * r0 + 1), Nat.mod_lt _ (by omega)⟩
        have hs : 1 ≤ s ∧ s ≤ r0 := by have := j.isLt; dsimp only [s]; omega
        have hmod : (b.val + (2 * r0 + 1) - a.val) % (2 * r0 + 1) = s := by
          have ha := a.isLt
          by_cases hlt : a.val + s < 2 * r0 + 1
          · simp only [b, Nat.mod_eq_of_lt hlt]
            rw [show a.val + s + (2 * r0 + 1) - a.val = s + (2 * r0 + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hm : (a.val + s) % (2 * r0 + 1) = a.val + s - (2 * r0 + 1) :=
              mod_sub_of_ge (by omega) (by omega)
            simp only [b, hm]
            rw [show a.val + s - (2 * r0 + 1) + (2 * r0 + 1) - a.val = s by omega,
              Nat.mod_eq_of_lt (by omega)]
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp only; rw [hmod]; dsimp only [s]; omega)⟩
        simp only [rotTournament, decide_eq_true_eq, hmod]; exact hs
    simpa using hcard
  refine ⟨hO, fun a => ?_⟩
  have htot := tournament_deg_add_eq (rotTournament r0) (rotTournament_isTournament r0) a
  have ho := hO a
  omega

/-- **Structural Verification of `T_{3k+2}^{noD}` (`V72` §5.2):**
    For EVERY `m : ℕ` (`k = 2m + 3` odd `≥ 3`, `t = m + 2`, `n = 3k + 2 = 6m + 11`):
    1. `t3k2NoD m` is a regular tournament of degree `r = 3m + 5` (`2r + 1 = 6m + 11`).
    2. At vertex `0`, `X := {v | 2m + 5 ≤ v < 4m + 8} ⊆ I(0)` has `|X| = 2m + 3 = k`, while
       its `B₀`-neighborhood `N_{B₀}(X) = {y ∈ O(0) | ∃ x ∈ X, y → x}` has size `m + 2 = t`,
       giving exact Hall deficiency `|X| - |N_{B₀}(X)| = m + 1 = (k - 1) / 2 ≥ 1` (refuting
       integral `D_T` cycle covers for ALL odd `k ≥ 3`!). -/
theorem t3k2NoD_isRegularTournament_and_B0_deficiency (m : ℕ) :
    let T := t3k2NoD m
    let v0 : Fin (6 * m + 11) := ⟨0, by omega⟩
    let Xset : Finset (Fin (6 * m + 11)) := Finset.univ.filter fun u => 2 * m + 5 ≤ u.val ∧ u.val < 4 * m + 8
    let NB0X : Finset (Fin (6 * m + 11)) := Finset.univ.filter fun y => y ∈ T.outNbrs v0 ∧ ∃ x ∈ Xset, T.adj y x = true
    IsTournament T ∧
    T.DoublyRegular (3 * m + 5) ∧
    Xset ⊆ T.inNbrs v0 ∧
    Xset.card = 2 * m + 3 ∧
    NB0X.card = m + 2 := by
  intro T v0 Xset NB0X
  have hT : IsTournament T := by
    intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    dsimp only [T, t3k2NoD]
    by_cases huA : u.val < 2 * m + 5 <;> by_cases hvA : v.val < 2 * m + 5
    · simp only [huA, hvA, ↓reduceDIte]
      exact rotTournament_isTournament (m + 2) ⟨u.val, huA⟩ ⟨v.val, hvA⟩
        (fun h => hne (congrArg (fun x : Fin (2 * m + 5) => x.val) h))
    · by_cases hvX : v.val < 4 * m + 8
      · simp only [huA, hvA, hvX, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]; tauto
      · simp only [huA, hvA, hvX, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]; tauto
    · by_cases huX : u.val < 4 * m + 8
      · simp only [huA, huX, hvA, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]; tauto
      · simp only [huA, huX, hvA, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]; tauto
    · by_cases huX : u.val < 4 * m + 8 <;> by_cases hvX : v.val < 4 * m + 8
      · simp only [huA, huX, hvA, hvX, ↓reduceDIte]
        exact rotTournament_isTournament (m + 1) ⟨u.val - (2 * m + 5), by omega⟩ ⟨v.val - (2 * m + 5), by omega⟩
          (fun h => hne (by have := congrArg (fun x : Fin (2 * m + 3) => x.val) h; dsimp at this; omega))
      · simp [huA, huX, hvA, hvX]
      · simp [huA, huX, hvA, hvX]
      · simp only [huA, huX, hvA, hvX, ↓reduceDIte]
        exact rotTournament_isTournament (m + 1) ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩
          ⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩
          (fun h => hne (by have := congrArg (fun x : Fin (2 * m + 3) => x.val) h; dsimp at this; omega))
  -- Helper cardinalities for intervals in `Fin (6 * m + 11)`:
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ 6 * m + 11 →
      (Finset.univ.filter fun u : Fin (6 * m + 11) => a ≤ u.val ∧ u.val < b).card = b - a := by
    intro a b hab hb
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2)
      (fun u1 _ u2 _ h => Fin.ext h) (fun x hx => ⟨⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩) |>.trans (Nat.card_Ico a b)
  have hXcard : Xset.card = 2 * m + 3 := by
    dsimp only [Xset]; rw [hcard_Ico (2 * m + 5) (4 * m + 8) (by omega) (by omega)]; omega
  have hZcard : (Finset.univ.filter fun u : Fin (6 * m + 11) => 4 * m + 8 ≤ u.val ∧ u.val < 6 * m + 11).card = 2 * m + 3 := by
    rw [hcard_Ico (4 * m + 8) (6 * m + 11) (by omega) (by omega)]; omega
  have hA0card : (Finset.univ.filter fun u : Fin (6 * m + 11) => 1 ≤ u.val ∧ u.val < 2 * m + 5).card = 2 * m + 4 := by
    rw [hcard_Ico 1 (2 * m + 5) (by omega) (by omega)]; omega
  have hYcard : (Finset.univ.filter fun u : Fin (6 * m + 11) => 1 ≤ u.val ∧ u.val < m + 3).card = m + 2 := by
    rw [hcard_Ico 1 (m + 3) (by omega) (by omega)]; omega
  have hO_all : ∀ u : Fin (6 * m + 11), T.outDeg u = 3 * m + 5 := by
    intro u
    have hO : (T.outNbrs u).card = 3 * m + 5 := by
      let OA := (T.outNbrs u).filter fun v => v.val < 2 * m + 5
      let OX := (T.outNbrs u).filter fun v => 2 * m + 5 ≤ v.val ∧ v.val < 4 * m + 8
      let OZ := (T.outNbrs u).filter fun v => 4 * m + 8 ≤ v.val
      have hpart : (T.outNbrs u).card = OA.card + OX.card + OZ.card := by
        have h1 : T.outNbrs u = (OA ∪ OX) ∪ OZ := by
          ext v; simp only [OA, OX, OZ, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hv
            by_cases h1 : v.val < 2 * m + 5
            · exact Or.inl (Or.inl ⟨hv, h1⟩)
            · by_cases h2 : v.val < 4 * m + 8
              · exact Or.inl (Or.inr ⟨hv, by omega, h2⟩)
              · exact Or.inr ⟨hv, by omega⟩
          · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
        have hd1 : Disjoint OA OX := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hd2 : Disjoint (OA ∪ OX) OZ := Finset.disjoint_left.mpr fun v h1 h2 => by
          rcases Finset.mem_union.mp h1 with hA | hX
          · have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp h2).2; omega
          · have := (Finset.mem_filter.mp hX).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      rw [hpart]
      by_cases huA : u.val < 2 * m + 5
      · have hOA : OA.card = m + 2 := by
          have hbij : OA.card = ((rotTournament (m + 2)).outNbrs ⟨u.val, huA⟩).card := by
            refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
            · intro v hv
              have h1 := Finset.mem_filter.mp hv
              have hadj := (Finset.mem_filter.mp h1.1).2
              rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m huA h1.2] at hadj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
            · intro v1 _ v2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
            · intro b hb
              have hadj := (Finset.mem_filter.mp hb).2
              refine ⟨⟨b.val, by have := b.isLt; omega⟩, ?_, Fin.ext rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, b.isLt⟩
              rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m huA b.isLt]
              exact hadj
          exact hbij.trans ((rotTournament_doublyRegular (m + 2)).1 ⟨u.val, huA⟩)
        by_cases hu0 : u.val = 0
        · have hOX : OX.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
            have h1 := Finset.mem_filter.mp hv
            have hadj := (Finset.mem_filter.mp h1.1).2
            rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m huA h1.2.1 h1.2.2, hu0] at hadj
            simp at hadj)
          have hOZ : OZ.card = 2 * m + 3 := by
            have heq : OZ = Finset.univ.filter fun v : Fin (6 * m + 11) => 4 * m + 8 ≤ v.val ∧ v.val < 6 * m + 11 := by
              ext v; simp only [OZ, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hge⟩; exact ⟨hge, v.isLt⟩
              · rintro ⟨hge, _⟩
                refine ⟨?_, hge⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AZ m huA hge, hu0]; rfl
            rw [heq, hZcard]
          omega
        · have hOX : OX.card = 2 * m + 3 := by
            have heq : OX = Xset := by
              ext v; simp only [OX, Xset, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h1, h2⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m huA h1 h2]; exact decide_eq_true hu0
            rw [heq, hXcard]
          have hOZ : OZ.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
            have h1 := Finset.mem_filter.mp hv
            have hadj := (Finset.mem_filter.mp h1.1).2
            rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AZ m huA h1.2] at hadj
            exact hu0 (of_decide_eq_true hadj))
          omega
      · by_cases huX : u.val < 4 * m + 8
        · have hOA : OA.card = 1 := by
            have heq : OA = {v0} := by
              ext v; simp only [OA, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, v0, Fin.ext_iff]
              constructor
              · rintro ⟨hadj, hvA⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XA m (by omega) huX hvA] at hadj
                exact of_decide_eq_true hadj
              · intro hv0
                refine ⟨?_, by omega⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XA m (by omega) huX (by omega)]; exact decide_eq_true hv0
            rw [heq, Finset.card_singleton]
          have hOX : OX.card = m + 1 := by
            have hbij : OX.card = ((rotTournament (m + 1)).outNbrs ⟨u.val - (2 * m + 5), by omega⟩).card := by
              refine Finset.card_bij (fun v hv => ⟨v.val - (2 * m + 5), by have := (Finset.mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
              · intro v hv
                have h1 := Finset.mem_filter.mp hv
                have hadj := (Finset.mem_filter.mp h1.1).2
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XX m (by omega) huX h1.2.1 h1.2.2] at hadj
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
              · intro v1 hv1 v2 hv2 h
                have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2
                have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
              · intro b hb
                have hadj := (Finset.mem_filter.mp hb).2
                refine ⟨⟨b.val + (2 * m + 5), by have := b.isLt; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega, by have := b.isLt; dsimp; omega⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XX m (by omega) huX (by dsimp; omega) (by have := b.isLt; dsimp; omega)]
                have hsub : (⟨b.val + (2 * m + 5) - (2 * m + 5), by have := b.isLt; omega⟩ : Fin (2 * m + 3)) = b := Fin.ext (by dsimp; omega)
                simpa only [hsub] using hadj
            exact hbij.trans ((rotTournament_doublyRegular (m + 1)).1 ⟨u.val - (2 * m + 5), by omega⟩)
          have hOZ : OZ.card = 2 * m + 3 := by
            have heq : OZ = Finset.univ.filter fun v : Fin (6 * m + 11) => 4 * m + 8 ≤ v.val ∧ v.val < 6 * m + 11 := by
              ext v; simp only [OZ, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hge⟩; exact ⟨hge, v.isLt⟩
              · rintro ⟨hge, _⟩
                refine ⟨?_, hge⟩
                exact t3k2NoD_adj_XZ m (by omega) huX hge
            rw [heq, hZcard]
          omega
        · have hOA : OA.card = 2 * m + 4 := by
            have heq : OA = Finset.univ.filter fun v : Fin (6 * m + 11) => 1 ≤ v.val ∧ v.val < 2 * m + 5 := by
              ext v; simp only [OA, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hadj, hvA⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m (by omega) hvA] at hadj
                have hvne : v.val ≠ 0 := of_decide_eq_true hadj
                omega
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h2⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m (by omega) h2]; exact decide_eq_true (by omega)
            rw [heq, hA0card]
          have hOX : OX.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
            have h1 := Finset.mem_filter.mp hv; have hadj := (Finset.mem_filter.mp h1.1).2
            rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZX m (by omega) h1.2.1 h1.2.2] at hadj
            cases hadj)
          have hOZ : OZ.card = m + 1 := by
            have hbij : OZ.card = ((rotTournament (m + 1)).outNbrs ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩).card := by
              refine Finset.card_bij (fun v hv => ⟨v.val - (4 * m + 8), by have := v.isLt; have := (Finset.mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
              · intro v hv
                have h1 := Finset.mem_filter.mp hv; have hadj := (Finset.mem_filter.mp h1.1).2
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZZ m (by omega) h1.2] at hadj
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
              · intro v1 hv1 v2 hv2 h
                have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2
                have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
              · intro b hb
                have hadj := (Finset.mem_filter.mp hb).2
                refine ⟨⟨b.val + (4 * m + 8), by have := b.isLt; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
                rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZZ m (by omega) (by dsimp; omega)]
                have hsub : (⟨b.val + (4 * m + 8) - (4 * m + 8), by have := b.isLt; omega⟩ : Fin (2 * m + 3)) = b := Fin.ext (by dsimp; omega)
                simpa only [hsub] using hadj
            exact hbij.trans ((rotTournament_doublyRegular (m + 1)).1 ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩)
          omega
    exact hO
  have hreg : T.DoublyRegular (3 * m + 5) := ⟨hO_all, fun u => by
    have htot := tournament_deg_add_eq T hT u; have ho := hO_all u; omega⟩
  have hXsub : Xset ⊆ T.inNbrs v0 := fun u hu => by
    have h := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XA m h.1 h.2 (by dsimp [v0]; omega)]; rfl
  have hNB0_eq : NB0X = Finset.univ.filter fun y : Fin (6 * m + 11) => 1 ≤ y.val ∧ y.val < m + 3 := by
    ext y
    simp only [NB0X, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv0y, x, hx, hyx⟩
      have hx_rng := (Finset.mem_filter.mp hx).2
      by_cases hyA : y.val < 2 * m + 5
      · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m (by dsimp [v0]; omega) hyA] at hv0y
        simp only [rotTournament, decide_eq_true_eq, v0, Nat.sub_zero] at hv0y
        have hmod : (y.val + (2 * (m + 2) + 1)) % (2 * (m + 2) + 1) = y.val := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv0y; omega
      · by_cases hyX : y.val < 4 * m + 8
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m (by dsimp [v0]; omega) (by omega) hyX] at hv0y
          simp [v0] at hv0y
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZX m (by omega) hx_rng.1 hx_rng.2] at hyx
          cases hyx
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ⟨2 * m + 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
      · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m (by dsimp [v0]; omega) (by omega)]
        simp only [rotTournament, decide_eq_true_eq, v0, Nat.sub_zero]
        have hmod : (y.val + (2 * (m + 2) + 1)) % (2 * (m + 2) + 1) = y.val := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m (by omega) (by dsimp; omega) (by dsimp; omega)]
        exact decide_eq_true (by omega)
  exact ⟨hT, hreg, hXsub, hXcard, by rw [hNB0_eq, hYcard]⟩

private def t3k2Blk (m : ℕ) (v : Fin (6 * m + 11)) : Fin 5 :=
  if v.val = 0 then 0
  else if v.val < m + 3 then 1
  else if v.val < 2 * m + 5 then 2
  else if v.val < 4 * m + 8 then 3
  else 4

private noncomputable def t3k2CrossWt (m : ℕ) : Fin 5 → Fin 5 → Fin 5 → ℝ
  | 1, 3, 0 => 1 / ((m + 2 : ℕ) : ℝ)
  | 0, 4, 2 => 1 / ((m + 2 : ℕ) : ℝ)
  | 3, 4, 1 => (2 * ((m + 2 : ℕ) : ℝ) + 1) / (4 * ((2 * m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  | 4, 1, 3 => (2 * ((m + 2 : ℕ) : ℝ) - 1) / (4 * ((2 * m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  | 1, 3, 4 => (2 * ((m + 2 : ℕ) : ℝ) - 3) / (4 * ((2 * m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  | 3, 4, 2 => (2 * ((m + 2 : ℕ) : ℝ) - 3) / (4 * ((2 * m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  | 4, 2, 3 => (2 * ((m + 2 : ℕ) : ℝ) - 1) / (4 * ((2 * m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  | 2, 3, 4 => (2 * ((m + 2 : ℕ) : ℝ) + 1) / (4 * ((2 * m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  | _, _, _ => 0

private def t3k2BlkCard (m : ℕ) : Fin 5 → ℕ
  | 0 => 1
  | 1 => m + 2
  | 2 => m + 2
  | 3 => 2 * m + 3
  | 4 => 2 * m + 3

private lemma t3k2CrossWt_row_col_sum (m : ℕ) (b1 b2 : Fin 5)
    (hcross : (b1 = 0 ∧ b2 = 4) ∨ (b1 = 1 ∧ b2 = 3) ∨ (b1 = 2 ∧ b2 = 3) ∨
      (b1 = 3 ∧ b2 = 0) ∨ (b1 = 3 ∧ b2 = 4) ∨ (b1 = 4 ∧ b2 = 1) ∨ (b1 = 4 ∧ b2 = 2)) :
    (∑ b3 : Fin 5, (t3k2BlkCard m b3 : ℝ) * t3k2CrossWt m b1 b2 b3) +
    (∑ b0 : Fin 5, (t3k2BlkCard m b0 : ℝ) * t3k2CrossWt m b0 b1 b2) = 1 := by
  have htne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkne : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rcases hcross with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [t3k2BlkCard, t3k2CrossWt, mul_zero, add_zero, zero_add]
    field_simp [htne, hkne]
    try (push_cast; ring)

private lemma t3k2CrossWt_nonneg (m : ℕ) (a b c : Fin 5) : 0 ≤ t3k2CrossWt m a b c := by
  have ht2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [t3k2CrossWt] <;> first | exact le_rfl | exact div_nonneg (by linarith) (by positivity)

private noncomputable def t3k2YDir (m : ℕ) (e f : ArcPair (t3k2NoD m)) : ℝ :=
  if e.1.2 = f.1.1 then
    if e.1.1.val < 2 * m + 5 ∧ e.1.2.val < 2 * m + 5 ∧ f.1.2.val < 2 * m + 5 then
      if (f.1.2.val + (2 * m + 5) - e.1.1.val) % (2 * m + 5) = m + 3 then (1 / 2 : ℝ) else 0
    else if (2 * m + 5 ≤ e.1.1.val ∧ e.1.1.val < 4 * m + 8) ∧
            (2 * m + 5 ≤ e.1.2.val ∧ e.1.2.val < 4 * m + 8) ∧
            (2 * m + 5 ≤ f.1.2.val ∧ f.1.2.val < 4 * m + 8) then
      if ((f.1.2.val - (2 * m + 5)) + (2 * m + 3) - (e.1.1.val - (2 * m + 5))) % (2 * m + 3) = m + 2 then (1 / 2 : ℝ) else 0
    else if 4 * m + 8 ≤ e.1.1.val ∧ 4 * m + 8 ≤ e.1.2.val ∧ 4 * m + 8 ≤ f.1.2.val then
      if ((f.1.2.val - (4 * m + 8)) + (2 * m + 3) - (e.1.1.val - (4 * m + 8))) % (2 * m + 3) = m + 2 then (1 / 2 : ℝ) else 0
    else
      t3k2CrossWt m (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) (t3k2Blk m f.1.2)
  else 0

private lemma t3k2Blk_bounds (m : ℕ) (v : Fin (6 * m + 11)) :
    (t3k2Blk m v = 0 ↔ v.val = 0) ∧
    (t3k2Blk m v = 1 ↔ 1 ≤ v.val ∧ v.val < m + 3) ∧
    (t3k2Blk m v = 2 ↔ m + 3 ≤ v.val ∧ v.val < 2 * m + 5) ∧
    (t3k2Blk m v = 3 ↔ 2 * m + 5 ≤ v.val ∧ v.val < 4 * m + 8) ∧
    (t3k2Blk m v = 4 ↔ 4 * m + 8 ≤ v.val) := by
  unfold t3k2Blk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> (try simp only [Fin.reduceEq, true_iff, false_iff]) <;> omega)

private lemma t3k2NoD_cross_adj_of_wt (m : ℕ) (u v w : Fin (6 * m + 11))
    (hne : t3k2CrossWt m (t3k2Blk m u) (t3k2Blk m v) (t3k2Blk m w) ≠ 0) :
    (t3k2NoD m).adj u v = true ∧ (t3k2NoD m).adj v w = true ∧ (t3k2NoD m).adj w u = true := by
  have hu := t3k2Blk_bounds m u
  have hv := t3k2Blk_bounds m v
  have hw := t3k2Blk_bounds m w
  generalize hbu : t3k2Blk m u = bu at hne hu
  generalize hbv : t3k2Blk m v = bv at hne hv
  generalize hbw : t3k2Blk m w = bw at hne hw
  fin_cases bu <;> fin_cases bv <;> fin_cases bw
  all_goals
    try (exfalso; exact hne rfl)
  · have hu0 := hu.1.mp rfl; have hv4 := hv.2.2.2.2.mp rfl; have hw2 := hw.2.2.1.mp rfl
    refine ⟨by rw [t3k2NoD_adj_AZ m (by omega) hv4, hu0]; rfl,
            by rw [t3k2NoD_adj_ZA m hv4 hw2.2]; exact decide_eq_true (by omega), ?_⟩
    rw [t3k2NoD_adj_AA m hw2.2 (by omega)]
    simp only [rotTournament, decide_eq_true_eq, hu0, zero_add]
    have h2 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
  · have hu1 := hu.2.1.mp rfl; have hv3 := hv.2.2.2.1.mp rfl; have hw0 := hw.1.mp rfl
    refine ⟨by rw [t3k2NoD_adj_AX m (by omega) hv3.1 hv3.2]; exact decide_eq_true (by omega),
            by rw [t3k2NoD_adj_XA m hv3.1 hv3.2 (by omega), hw0]; rfl, ?_⟩
    rw [t3k2NoD_adj_AA m (by omega) (by omega)]
    simp only [rotTournament, decide_eq_true_eq, hw0, Nat.sub_zero]
    have h2 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · have hu1 := hu.2.1.mp rfl; have hv3 := hv.2.2.2.1.mp rfl; have hw4 := hw.2.2.2.2.mp rfl
    exact ⟨by rw [t3k2NoD_adj_AX m (by omega) hv3.1 hv3.2]; exact decide_eq_true (by omega),
           t3k2NoD_adj_XZ m hv3.1 hv3.2 hw4,
           by rw [t3k2NoD_adj_ZA m hw4 (by omega)]; exact decide_eq_true (by omega)⟩
  · have hu2 := hu.2.2.1.mp rfl; have hv3 := hv.2.2.2.1.mp rfl; have hw4 := hw.2.2.2.2.mp rfl
    exact ⟨by rw [t3k2NoD_adj_AX m hu2.2 hv3.1 hv3.2]; exact decide_eq_true (by omega),
           t3k2NoD_adj_XZ m hv3.1 hv3.2 hw4,
           by rw [t3k2NoD_adj_ZA m hw4 hu2.2]; exact decide_eq_true (by omega)⟩
  · have hu3 := hu.2.2.2.1.mp rfl; have hv4 := hv.2.2.2.2.mp rfl; have hw1 := hw.2.1.mp rfl
    exact ⟨t3k2NoD_adj_XZ m hu3.1 hu3.2 hv4,
           by rw [t3k2NoD_adj_ZA m hv4 (by omega)]; exact decide_eq_true (by omega),
           by rw [t3k2NoD_adj_AX m (by omega) hu3.1 hu3.2]; exact decide_eq_true (by omega)⟩
  · have hu3 := hu.2.2.2.1.mp rfl; have hv4 := hv.2.2.2.2.mp rfl; have hw2 := hw.2.2.1.mp rfl
    exact ⟨t3k2NoD_adj_XZ m hu3.1 hu3.2 hv4,
           by rw [t3k2NoD_adj_ZA m hv4 hw2.2]; exact decide_eq_true (by omega),
           by rw [t3k2NoD_adj_AX m hw2.2 hu3.1 hu3.2]; exact decide_eq_true (by omega)⟩
  · have hu4 := hu.2.2.2.2.mp rfl; have hv1 := hv.2.1.mp rfl; have hw3 := hw.2.2.2.1.mp rfl
    exact ⟨by rw [t3k2NoD_adj_ZA m hu4 (by omega)]; exact decide_eq_true (by omega),
           by rw [t3k2NoD_adj_AX m (by omega) hw3.1 hw3.2]; exact decide_eq_true (by omega),
           t3k2NoD_adj_XZ m hw3.1 hw3.2 hu4⟩
  · have hu4 := hu.2.2.2.2.mp rfl; have hv2 := hv.2.2.1.mp rfl; have hw3 := hw.2.2.2.1.mp rfl
    exact ⟨by rw [t3k2NoD_adj_ZA m hu4 hv2.2]; exact decide_eq_true (by omega),
           by rw [t3k2NoD_adj_AX m hv2.2 hw3.1 hw3.2]; exact decide_eq_true (by omega),
           t3k2NoD_adj_XZ m hw3.1 hw3.2 hu4⟩

private lemma rotTournament_unique_2fac_partners (r0 : ℕ) (a b : Fin (2 * r0 + 1))
    (hab : (rotTournament r0).adj a b = true) :
    (∃! c : Fin (2 * r0 + 1), (rotTournament r0).adj b c = true ∧ (c.val + (2 * r0 + 1) - a.val) % (2 * r0 + 1) = r0 + 1) ∧
    (∃! c : Fin (2 * r0 + 1), (rotTournament r0).adj c a = true ∧ (b.val + (2 * r0 + 1) - c.val) % (2 * r0 + 1) = r0 + 1) := by
  let N0 := 2 * r0 + 1
  let s := (b.val + N0 - a.val) % N0
  have hs : 1 ≤ s ∧ s ≤ r0 := by simpa only [rotTournament, decide_eq_true_eq] using hab
  constructor
  · let c0 : Fin (2 * r0 + 1) := ⟨(a.val + (r0 + 1)) % N0, Nat.mod_lt _ (by omega)⟩
    have hc0_step : (c0.val + N0 - a.val) % N0 = r0 + 1 := by
      have ha := a.isLt
      by_cases hlt : a.val + (r0 + 1) < N0
      · simp only [c0, Nat.mod_eq_of_lt hlt]
        rw [show a.val + (r0 + 1) + N0 - a.val = (r0 + 1) + N0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hm : (a.val + (r0 + 1)) % N0 = a.val + (r0 + 1) - N0 := mod_sub_of_ge (by omega) (by omega)
        simp only [c0, hm]
        rw [show a.val + (r0 + 1) - N0 + N0 - a.val = r0 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hbc0 : (c0.val + N0 - b.val) % N0 = r0 + 1 - s := by
      have hmod : (s + (c0.val + N0 - b.val) % N0) % N0 = r0 + 1 := by
        have ha := a.isLt; have hb := b.isLt; have hc := c0.isLt
        have h1 : (b.val + N0 - a.val) + (c0.val + N0 - b.val) = (c0.val + N0 - a.val) + N0 := by omega
        calc _ = ((b.val + N0 - a.val) + (c0.val + N0 - b.val)) % N0 := by simp [s, Nat.add_mod]
          _ = ((c0.val + N0 - a.val) + N0) % N0 := by rw [h1]
          _ = (c0.val + N0 - a.val) % N0 := Nat.add_mod_right _ _
          _ = r0 + 1 := hc0_step
      have hlt := Nat.mod_lt (c0.val + N0 - b.val) (by omega : 0 < N0)
      rcases mod_eq_of_add_mod_eq (by omega) hlt (by omega) hmod with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · omega
    refine ⟨c0, ⟨by simp only [rotTournament, decide_eq_true_eq]; change 1 ≤ (c0.val + N0 - b.val) % N0 ∧ (c0.val + N0 - b.val) % N0 ≤ r0; rw [hbc0]; omega, hc0_step⟩, ?_⟩
    intro c ⟨_, hstep⟩
    apply Fin.ext; dsimp only [c0]
    have ha := a.isLt; have hc := c.isLt
    have hr : (a.val + (c.val + N0 - a.val)) % N0 = c.val := by
      rw [show a.val + (c.val + N0 - a.val) = c.val + N0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    have hstep' : (c.val + N0 - a.val) % N0 = r0 + 1 := hstep
    rw [← hr, Nat.add_mod, hstep', Nat.mod_add_mod]
  · let c0 : Fin (2 * r0 + 1) := ⟨(b.val + r0) % N0, Nat.mod_lt _ (by omega)⟩
    have hc0_step : (b.val + N0 - c0.val) % N0 = r0 + 1 := by
      have hb := b.isLt
      by_cases hlt : b.val + r0 < N0
      · simp only [c0, Nat.mod_eq_of_lt hlt]
        rw [show b.val + N0 - (b.val + r0) = r0 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · have hm : (b.val + r0) % N0 = b.val + r0 - N0 := mod_sub_of_ge (by omega) (by omega)
        simp only [c0, hm]
        rw [show b.val + N0 - (b.val + r0 - N0) = (r0 + 1) + N0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hc0a : (a.val + N0 - c0.val) % N0 = r0 + 1 - s := by
      have hmod : (s + (a.val + N0 - c0.val) % N0) % N0 = r0 + 1 := by
        have ha := a.isLt; have hb := b.isLt; have hc := c0.isLt
        have h1 : (b.val + N0 - a.val) + (a.val + N0 - c0.val) = (b.val + N0 - c0.val) + N0 := by omega
        calc _ = ((b.val + N0 - a.val) + (a.val + N0 - c0.val)) % N0 := by simp [s, Nat.add_mod]
          _ = ((b.val + N0 - c0.val) + N0) % N0 := by rw [h1]
          _ = (b.val + N0 - c0.val) % N0 := Nat.add_mod_right _ _
          _ = r0 + 1 := hc0_step
      have hlt := Nat.mod_lt (a.val + N0 - c0.val) (by omega : 0 < N0)
      rcases mod_eq_of_add_mod_eq (by omega) hlt (by omega) hmod with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · omega
    refine ⟨c0, ⟨by simp only [rotTournament, decide_eq_true_eq]; change 1 ≤ (a.val + N0 - c0.val) % N0 ∧ (a.val + N0 - c0.val) % N0 ≤ r0; rw [hc0a]; omega, hc0_step⟩, ?_⟩
    intro c ⟨_, hstep⟩
    apply Fin.ext; dsimp only [c0]
    have hb := b.isLt; have hc := c.isLt
    have h1 : (c.val + (b.val + N0 - c.val)) % N0 = b.val := by
      rw [show c.val + (b.val + N0 - c.val) = b.val + N0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have hstep' : (b.val + N0 - c.val) % N0 = r0 + 1 := hstep
    have h2 : (c.val + (r0 + 1)) % N0 = b.val :=
      calc (c.val + (r0 + 1)) % N0 = (c.val + (b.val + N0 - c.val) % N0) % N0 := by rw [hstep']
        _ = (c.val + (b.val + N0 - c.val)) % N0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = b.val := h1
    have h3 : (b.val + r0) % N0 = ((c.val + (r0 + 1)) + r0) % N0 := by rw [← h2, Nat.mod_add_mod]
    rw [h3, show c.val + (r0 + 1) + r0 = c.val + N0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

private lemma t3k2NoD_gate12_fpm (m : ℕ) :
    let T := t3k2NoD m
    let n : ℕ := 6 * m + 11
    (∃ y : ArcPair T → ArcPair T → ℝ,
      (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
      (∀ e, ∑ f : ArcPair T, y e f = 1)) ∧
    (∀ A : Fin n → Fin n → ℝ,
      (∀ u v w : Fin n, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤ ((n * (n - 1) : ℕ) : ℝ) / 4) := by
  intro T n
  let y : ArcPair T → ArcPair T → ℝ := fun e f => t3k2YDir m e f + t3k2YDir m f e
  have hyDir_nn : ∀ e f, 0 ≤ t3k2YDir m e f := fun e f => by
    unfold t3k2YDir
    by_cases h1 : e.1.2 = f.1.1
    · rw [ite_eq_left h1]
      by_cases hA : e.1.1.val < 2 * m + 5 ∧ e.1.2.val < 2 * m + 5 ∧ f.1.2.val < 2 * m + 5
      · rw [ite_eq_left hA]; split_ifs <;> norm_num
      · rw [ite_eq_right hA]
        by_cases hX : (2 * m + 5 ≤ e.1.1.val ∧ e.1.1.val < 4 * m + 8) ∧
            (2 * m + 5 ≤ e.1.2.val ∧ e.1.2.val < 4 * m + 8) ∧ (2 * m + 5 ≤ f.1.2.val ∧ f.1.2.val < 4 * m + 8)
        · rw [ite_eq_left hX]; split_ifs <;> norm_num
        · rw [ite_eq_right hX]
          by_cases hZ : 4 * m + 8 ≤ e.1.1.val ∧ 4 * m + 8 ≤ e.1.2.val ∧ 4 * m + 8 ≤ f.1.2.val
          · rw [ite_eq_left hZ]; split_ifs <;> norm_num
          · rw [ite_eq_right hZ]; exact t3k2CrossWt_nonneg m _ _ _
    · rw [ite_eq_right h1]
  have hyDir_supp : ∀ e f, t3k2YDir m e f ≠ 0 → e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true := by
    intro e f hne
    unfold t3k2YDir at hne
    by_cases hmid : e.1.2 = f.1.1
    · rw [ite_eq_left hmid] at hne
      refine ⟨hmid, ?_⟩
      by_cases hA : e.1.1.val < 2 * m + 5 ∧ e.1.2.val < 2 * m + 5 ∧ f.1.2.val < 2 * m + 5
      · rw [ite_eq_left hA] at hne
        have hstep : (f.1.2.val + (2 * m + 5) - e.1.1.val) % (2 * m + 5) = m + 3 := by
          by_contra h0; rw [ite_eq_right h0] at hne; exact hne rfl
        have hrev : (e.1.1.val + (2 * m + 5) - f.1.2.val) % (2 * m + 5) = m + 2 := by
          have ha := hA.1; have hf := hA.2.2
          have hsum : ((f.1.2.val + (2 * m + 5) - e.1.1.val) % (2 * m + 5) +
              (e.1.1.val + (2 * m + 5) - f.1.2.val) % (2 * m + 5)) % (2 * m + 5) = 0 := by
            have h1 : (f.1.2.val + (2 * m + 5) - e.1.1.val) + (e.1.1.val + (2 * m + 5) - f.1.2.val) = 2 * (2 * m + 5) := by omega
            calc _ = ((f.1.2.val + (2 * m + 5) - e.1.1.val) + (e.1.1.val + (2 * m + 5) - f.1.2.val)) % (2 * m + 5) := by simp [Nat.add_mod]
              _ = 0 := by rw [h1, Nat.mul_mod_left]
          have hlt := Nat.mod_lt (e.1.1.val + (2 * m + 5) - f.1.2.val) (by omega : 0 < 2 * m + 5)
          have htot := mod_eq_zero_of_lt_two_mul (by omega) (by omega) hsum
          omega
        change (t3k2NoD m).adj f.1.2 e.1.1 = true
        rw [t3k2NoD_adj_AA m hA.2.2 hA.1]
        simp only [rotTournament, decide_eq_true_eq]
        have heq : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
        rw [heq, hrev]; omega
      · rw [ite_eq_right hA] at hne
        by_cases hX : (2 * m + 5 ≤ e.1.1.val ∧ e.1.1.val < 4 * m + 8) ∧
            (2 * m + 5 ≤ e.1.2.val ∧ e.1.2.val < 4 * m + 8) ∧ (2 * m + 5 ≤ f.1.2.val ∧ f.1.2.val < 4 * m + 8)
        · rw [ite_eq_left hX] at hne
          have hstep : ((f.1.2.val - (2 * m + 5)) + (2 * m + 3) - (e.1.1.val - (2 * m + 5))) % (2 * m + 3) = m + 2 := by
            by_contra h0; rw [ite_eq_right h0] at hne; exact hne rfl
          set a' := e.1.1.val - (2 * m + 5); set b' := f.1.2.val - (2 * m + 5)
          have ha' : a' < 2 * m + 3 := by omega
          have hb' : b' < 2 * m + 3 := by omega
          have hrev : (a' + (2 * m + 3) - b') % (2 * m + 3) = m + 1 := by
            have hsum : ((b' + (2 * m + 3) - a') % (2 * m + 3) + (a' + (2 * m + 3) - b') % (2 * m + 3)) % (2 * m + 3) = 0 := by
              have h1 : (b' + (2 * m + 3) - a') + (a' + (2 * m + 3) - b') = 2 * (2 * m + 3) := by omega
              calc _ = ((b' + (2 * m + 3) - a') + (a' + (2 * m + 3) - b')) % (2 * m + 3) := by simp [Nat.add_mod]
                _ = 0 := by rw [h1, Nat.mul_mod_left]
            have hlt := Nat.mod_lt (a' + (2 * m + 3) - b') (by omega : 0 < 2 * m + 3)
            have htot := mod_eq_zero_of_lt_two_mul (by omega) (by omega) hsum
            omega
          change (t3k2NoD m).adj f.1.2 e.1.1 = true
          rw [t3k2NoD_adj_XX m hX.2.2.1 hX.2.2.2 hX.1.1 hX.1.2]
          simp only [rotTournament, decide_eq_true_eq]
          have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          rw [heq]; change 1 ≤ (a' + (2 * m + 3) - b') % (2 * m + 3) ∧ (a' + (2 * m + 3) - b') % (2 * m + 3) ≤ m + 1
          rw [hrev]; omega
        · rw [ite_eq_right hX] at hne
          by_cases hZ : 4 * m + 8 ≤ e.1.1.val ∧ 4 * m + 8 ≤ e.1.2.val ∧ 4 * m + 8 ≤ f.1.2.val
          · rw [ite_eq_left hZ] at hne
            have hstep : ((f.1.2.val - (4 * m + 8)) + (2 * m + 3) - (e.1.1.val - (4 * m + 8))) % (2 * m + 3) = m + 2 := by
              by_contra h0; rw [ite_eq_right h0] at hne; exact hne rfl
            set a' := e.1.1.val - (4 * m + 8); set b' := f.1.2.val - (4 * m + 8)
            have ha' : a' < 2 * m + 3 := by have := e.1.1.isLt; omega
            have hb' : b' < 2 * m + 3 := by have := f.1.2.isLt; omega
            have hrev : (a' + (2 * m + 3) - b') % (2 * m + 3) = m + 1 := by
              have hsum : ((b' + (2 * m + 3) - a') % (2 * m + 3) + (a' + (2 * m + 3) - b') % (2 * m + 3)) % (2 * m + 3) = 0 := by
                have h1 : (b' + (2 * m + 3) - a') + (a' + (2 * m + 3) - b') = 2 * (2 * m + 3) := by omega
                calc _ = ((b' + (2 * m + 3) - a') + (a' + (2 * m + 3) - b')) % (2 * m + 3) := by simp [Nat.add_mod]
                  _ = 0 := by rw [h1, Nat.mul_mod_left]
              have hlt := Nat.mod_lt (a' + (2 * m + 3) - b') (by omega : 0 < 2 * m + 3)
              have htot := mod_eq_zero_of_lt_two_mul (by omega) (by omega) hsum
              omega
            change (t3k2NoD m).adj f.1.2 e.1.1 = true
            rw [t3k2NoD_adj_ZZ m hZ.2.2 hZ.1]
            simp only [rotTournament, decide_eq_true_eq]
            have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
            rw [heq]; change 1 ≤ (a' + (2 * m + 3) - b') % (2 * m + 3) ∧ (a' + (2 * m + 3) - b') % (2 * m + 3) ≤ m + 1
            rw [hrev]; omega
          · rw [ite_eq_right hZ] at hne
            exact (t3k2NoD_cross_adj_of_wt m e.1.1 e.1.2 f.1.2 hne).2.2
    · rw [ite_eq_right hmid] at hne; exact absurd rfl hne
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ n →
      (Finset.univ.filter fun u : Fin n => a ≤ u.val ∧ u.val < b).card = b - a := by
    intro a b hab hb
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2)
      (fun u1 _ u2 _ h => Fin.ext h) (fun x hx => ⟨⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩) |>.trans (Nat.card_Ico a b)
  let blkCard : Fin 5 → ℕ := t3k2BlkCard m
  have hblk_card : ∀ b : Fin 5, (Finset.univ.filter fun v : Fin n => t3k2Blk m v = b).card = blkCard b := by
    intro b; fin_cases b
    · have heq : (Finset.univ.filter fun v : Fin n => t3k2Blk m v = 0) =
          Finset.univ.filter fun v : Fin n => 0 ≤ v.val ∧ v.val < 1 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (t3k2Blk_bounds m v).1]; omega
      exact (congrArg Finset.card heq).trans (hcard_Ico 0 1 (by omega) (by omega))
    · have heq : (Finset.univ.filter fun v : Fin n => t3k2Blk m v = 1) =
          Finset.univ.filter fun v : Fin n => 1 ≤ v.val ∧ v.val < m + 3 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (t3k2Blk_bounds m v).2.1]
      exact (congrArg Finset.card heq).trans ((hcard_Ico 1 (m + 3) (by omega) (by omega)).trans (by dsimp only [blkCard, t3k2BlkCard]; omega))
    · have heq : (Finset.univ.filter fun v : Fin n => t3k2Blk m v = 2) =
          Finset.univ.filter fun v : Fin n => m + 3 ≤ v.val ∧ v.val < 2 * m + 5 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (t3k2Blk_bounds m v).2.2.1]
      exact (congrArg Finset.card heq).trans ((hcard_Ico (m + 3) (2 * m + 5) (by omega) (by omega)).trans (by dsimp only [blkCard, t3k2BlkCard]; omega))
    · have heq : (Finset.univ.filter fun v : Fin n => t3k2Blk m v = 3) =
          Finset.univ.filter fun v : Fin n => 2 * m + 5 ≤ v.val ∧ v.val < 4 * m + 8 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (t3k2Blk_bounds m v).2.2.2.1]
      exact (congrArg Finset.card heq).trans ((hcard_Ico (2 * m + 5) (4 * m + 8) (by omega) (by omega)).trans (by dsimp only [blkCard, t3k2BlkCard]; omega))
    · have heq : (Finset.univ.filter fun v : Fin n => t3k2Blk m v = 4) =
          Finset.univ.filter fun v : Fin n => 4 * m + 8 ≤ v.val ∧ v.val < 6 * m + 11 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (t3k2Blk_bounds m v).2.2.2.2]
        exact ⟨fun h => ⟨h, v.isLt⟩, fun h => h.1⟩
      exact (congrArg Finset.card heq).trans ((hcard_Ico (4 * m + 8) (6 * m + 11) (by omega) (by omega)).trans (by dsimp only [blkCard, t3k2BlkCard]; omega))
  have hsum_blk : ∀ (f : Fin 5 → ℝ), (∑ v : Fin n, f (t3k2Blk m v)) = ∑ b : Fin 5, (blkCard b : ℝ) * f b := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 5))) (g := t3k2Blk m) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hconst : ∑ v ∈ Finset.univ.filter (fun v : Fin n => t3k2Blk m v = b), f (t3k2Blk m v) =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin n => t3k2Blk m v = b), f b :=
      Finset.sum_congr rfl fun v hv => congrArg f (Finset.mem_filter.mp hv).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hblk_card b]
  have hdeg_one : ∀ e : ArcPair T, ∑ f : ArcPair T, y e f = 1 := by
    intro e
    rw [Finset.sum_add_distrib]
    have hFwd : ∑ f : ArcPair T, t3k2YDir m e f =
        ∑ v : Fin n, if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0 := by
      have h1 : ∑ f : ArcPair T, t3k2YDir m e f =
          ∑ f ∈ Finset.univ.filter (fun f : ArcPair T => f.1.1 = e.1.2), t3k2YDir m e f := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h : f.1.1 = e.1.2
        · simp [h]
        · rw [ite_eq_right h]; unfold t3k2YDir; rw [ite_eq_right (Ne.symm h)]
      have h2 : (∑ v : Fin n, if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => T.adj e.1.2 v = true),
            if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
      rw [h1, h2]
      refine Finset.sum_bij (fun f _ => f.1.2)
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2 ▸ f.2⟩)
        (fun f1 hf1 f2 hf2 heq => Subtype.ext (Prod.ext ((Finset.mem_filter.mp hf1).2.trans (Finset.mem_filter.mp hf2).2.symm) heq))
        (fun v hv => ⟨⟨(e.1.2, v), (Finset.mem_filter.mp hv).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun f hf => by
          have hv : T.adj e.1.2 f.1.2 = true := (Finset.mem_filter.mp hf).2 ▸ f.2
          rw [dite_eq_left hv]
          have hfe : f = ⟨(e.1.2, f.1.2), hv⟩ := Subtype.ext (Prod.ext (Finset.mem_filter.mp hf).2 rfl)
          conv_lhs => rw [hfe])
    have hBwd : ∑ f : ArcPair T, t3k2YDir m f e =
        ∑ u : Fin n, if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0 := by
      have h1 : ∑ f : ArcPair T, t3k2YDir m f e =
          ∑ f ∈ Finset.univ.filter (fun f : ArcPair T => f.1.2 = e.1.1), t3k2YDir m f e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h : f.1.2 = e.1.1
        · simp [h]
        · rw [ite_eq_right h]; unfold t3k2YDir; rw [ite_eq_right h]
      have h2 : (∑ u : Fin n, if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin n => T.adj u e.1.1 = true),
            if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
      rw [h1, h2]
      refine Finset.sum_bij (fun f _ => f.1.1)
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2 ▸ f.2⟩)
        (fun f1 hf1 f2 hf2 heq => Subtype.ext (Prod.ext heq ((Finset.mem_filter.mp hf1).2.trans (Finset.mem_filter.mp hf2).2.symm)))
        (fun u hu => ⟨⟨(u, e.1.1), (Finset.mem_filter.mp hu).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun f hf => by
          have hu : T.adj f.1.1 e.1.1 = true := (Finset.mem_filter.mp hf).2 ▸ f.2
          rw [dite_eq_left hu]
          have hfe : f = ⟨(f.1.1, e.1.1), hu⟩ := Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hf).2)
          conv_lhs => rw [hfe])
    rw [hFwd, hBwd]
    have he_adj : (t3k2NoD m).adj e.1.1 e.1.2 = true := e.2
    -- Case 1: Internal `A`
    by_cases hA : e.1.1.val < 2 * m + 5 ∧ e.1.2.val < 2 * m + 5
    · have hrot_e : (rotTournament (m + 2)).adj ⟨e.1.1.val, hA.1⟩ ⟨e.1.2.val, hA.2⟩ = true := by
        rw [t3k2NoD_adj_AA m hA.1 hA.2] at he_adj; exact he_adj
      obtain ⟨⟨cF, ⟨hcF_adj, hcF_step⟩, hcF_uniq⟩, ⟨cB, ⟨hcB_adj, hcB_step⟩, hcB_uniq⟩⟩ :=
        rotTournament_unique_2fac_partners (m + 2) ⟨e.1.1.val, hA.1⟩ ⟨e.1.2.val, hA.2⟩ hrot_e
      have h25 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
      have h13 : (m + 2) + 1 = m + 3 := by omega
      have hcF_step' : (cF.val + (2 * m + 5) - e.1.1.val) % (2 * m + 5) = m + 3 := by
        rw [← h25, ← h13]; exact hcF_step
      have hcB_step' : (e.1.2.val + (2 * m + 5) - cB.val) % (2 * m + 5) = m + 3 := by
        rw [← h25, ← h13]; exact hcB_step
      have h1A : t3k2Blk m e.1.1 = 0 ∨ t3k2Blk m e.1.1 = 1 ∨ t3k2Blk m e.1.1 = 2 := by
        have hb := t3k2Blk_bounds m e.1.1
        by_cases h0 : e.1.1.val = 0
        · exact Or.inl (hb.1.mpr h0)
        · by_cases h1 : e.1.1.val < m + 3
          · exact Or.inr (Or.inl (hb.2.1.mpr ⟨by omega, h1⟩))
          · exact Or.inr (Or.inr (hb.2.2.1.mpr ⟨by omega, hA.1⟩))
      have h2A : t3k2Blk m e.1.2 = 0 ∨ t3k2Blk m e.1.2 = 1 ∨ t3k2Blk m e.1.2 = 2 := by
        have hb := t3k2Blk_bounds m e.1.2
        by_cases h0 : e.1.2.val = 0
        · exact Or.inl (hb.1.mpr h0)
        · by_cases h1 : e.1.2.val < m + 3
          · exact Or.inr (Or.inl (hb.2.1.mpr ⟨by omega, h1⟩))
          · exact Or.inr (Or.inr (hb.2.2.1.mpr ⟨by omega, hA.2⟩))
      have hcw_zero_F : ∀ b3 : Fin 5, t3k2CrossWt m (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) b3 = 0 := fun b3 => by
        rcases h1A with h1 | h1 | h1 <;> rcases h2A with h2 | h2 | h2 <;> (rw [h1, h2]; fin_cases b3 <;> rfl)
      have hcw_zero_B : ∀ b0 : Fin 5, t3k2CrossWt m b0 (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) = 0 := fun b0 => by
        rcases h1A with h1 | h1 | h1 <;> rcases h2A with h2 | h2 | h2 <;> (rw [h1, h2]; fin_cases b0 <;> rfl)
      let vF : Fin n := ⟨cF.val, by have := cF.isLt; omega⟩
      let uB : Fin n := ⟨cB.val, by have := cB.isLt; omega⟩
      have hF : (∑ v : Fin n, if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single vF]
        · have hvF : T.adj e.1.2 vF = true := by
            change (t3k2NoD m).adj e.1.2 vF = true; rw [t3k2NoD_adj_AA m hA.2 cF.isLt]; exact hcF_adj
          rw [dite_eq_left hvF]; unfold t3k2YDir
          rw [ite_eq_left rfl, ite_eq_left ⟨hA.1, hA.2, cF.isLt⟩, ite_eq_left hcF_step']
        · intro v _ hvne; split_ifs with hv
          · unfold t3k2YDir; rw [ite_eq_left rfl]
            by_cases hvA : v.val < 2 * m + 5
            · rw [ite_eq_left ⟨hA.1, hA.2, hvA⟩]
              have hne_s : (v.val + (2 * m + 5) - e.1.1.val) % (2 * m + 5) ≠ m + 3 := fun hs => by
                have hrv : (rotTournament (m + 2)).adj ⟨e.1.2.val, hA.2⟩ ⟨v.val, hvA⟩ = true := by
                  change (t3k2NoD m).adj e.1.2 v = true at hv; rw [t3k2NoD_adj_AA m hA.2 hvA] at hv; exact hv
                have hs' : (v.val + (2 * (m + 2) + 1) - e.1.1.val) % (2 * (m + 2) + 1) = (m + 2) + 1 := by
                  rw [h25, h13]; exact hs
                have hval : v.val = cF.val := congrArg Fin.val (hcF_uniq ⟨v.val, hvA⟩ ⟨hrv, hs'⟩)
                exact hvne (Fin.ext hval)
              rw [ite_eq_right hne_s]
            · rw [ite_eq_right (fun h => hvA h.2.2), ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
              exact hcw_zero_F (t3k2Blk m v)
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB : (∑ u : Fin n, if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single uB]
        · have huB : T.adj uB e.1.1 = true := by
            change (t3k2NoD m).adj uB e.1.1 = true; rw [t3k2NoD_adj_AA m cB.isLt hA.1]; exact hcB_adj
          rw [dite_eq_left huB]; unfold t3k2YDir
          rw [ite_eq_left rfl, ite_eq_left ⟨cB.isLt, hA.1, hA.2⟩, ite_eq_left hcB_step']
        · intro u _ hune; split_ifs with hu
          · unfold t3k2YDir; rw [ite_eq_left rfl]
            by_cases huA : u.val < 2 * m + 5
            · rw [ite_eq_left ⟨huA, hA.1, hA.2⟩]
              have hne_s : (e.1.2.val + (2 * m + 5) - u.val) % (2 * m + 5) ≠ m + 3 := fun hs => by
                have hru : (rotTournament (m + 2)).adj ⟨u.val, huA⟩ ⟨e.1.1.val, hA.1⟩ = true := by
                  change (t3k2NoD m).adj u e.1.1 = true at hu; rw [t3k2NoD_adj_AA m huA hA.1] at hu; exact hu
                have hs' : (e.1.2.val + (2 * (m + 2) + 1) - u.val) % (2 * (m + 2) + 1) = (m + 2) + 1 := by
                  rw [h25, h13]; exact hs
                have hval : u.val = cB.val := congrArg Fin.val (hcB_uniq ⟨u.val, huA⟩ ⟨hru, hs'⟩)
                exact hune (Fin.ext hval)
              rw [ite_eq_right hne_s]
            · rw [ite_eq_right (fun h => huA h.1), ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
              exact hcw_zero_B (t3k2Blk m u)
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hF, hB]; norm_num
    -- Case 2: Internal `X`
    · by_cases hX : (2 * m + 5 ≤ e.1.1.val ∧ e.1.1.val < 4 * m + 8) ∧ (2 * m + 5 ≤ e.1.2.val ∧ e.1.2.val < 4 * m + 8)
      · have hrot_e : (rotTournament (m + 1)).adj ⟨e.1.1.val - (2 * m + 5), by omega⟩ ⟨e.1.2.val - (2 * m + 5), by omega⟩ = true := by
          rw [t3k2NoD_adj_XX m hX.1.1 hX.1.2 hX.2.1 hX.2.2] at he_adj; exact he_adj
        obtain ⟨⟨cF, ⟨hcF_adj, hcF_step⟩, hcF_uniq⟩, ⟨cB, ⟨hcB_adj, hcB_step⟩, hcB_uniq⟩⟩ :=
          rotTournament_unique_2fac_partners (m + 1) ⟨e.1.1.val - (2 * m + 5), by omega⟩ ⟨e.1.2.val - (2 * m + 5), by omega⟩ hrot_e
        have h23 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        have h12 : (m + 1) + 1 = m + 2 := by omega
        have hcF_step' : (cF.val + (2 * m + 3) - (e.1.1.val - (2 * m + 5))) % (2 * m + 3) = m + 2 := by
          rw [← h23, ← h12]; exact hcF_step
        have hcB_step' : ((e.1.2.val - (2 * m + 5)) + (2 * m + 3) - cB.val) % (2 * m + 3) = m + 2 := by
          rw [← h23, ← h12]; exact hcB_step
        have hb1 : t3k2Blk m e.1.1 = 3 := (t3k2Blk_bounds m e.1.1).2.2.2.1.mpr hX.1
        have hb2 : t3k2Blk m e.1.2 = 3 := (t3k2Blk_bounds m e.1.2).2.2.2.1.mpr hX.2
        let vF : Fin n := ⟨cF.val + (2 * m + 5), by have := cF.isLt; omega⟩
        let uB : Fin n := ⟨cB.val + (2 * m + 5), by have := cB.isLt; omega⟩
        have hvF_ge : 2 * m + 5 ≤ vF.val := by dsimp [vF]; omega
        have hvF_lt : vF.val < 4 * m + 8 := by have := cF.isLt; dsimp [vF]; omega
        have hvF_sub : vF.val - (2 * m + 5) = cF.val := by dsimp [vF]; omega
        have huB_ge : 2 * m + 5 ≤ uB.val := by dsimp [uB]; omega
        have huB_lt : uB.val < 4 * m + 8 := by have := cB.isLt; dsimp [uB]; omega
        have huB_sub : uB.val - (2 * m + 5) = cB.val := by dsimp [uB]; omega
        have hF : (∑ v : Fin n, if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0) = 1 / 2 := by
          rw [Finset.sum_eq_single vF]
          · have hvF : T.adj e.1.2 vF = true := by
              change (t3k2NoD m).adj e.1.2 vF = true; rw [t3k2NoD_adj_XX m hX.2.1 hX.2.2 hvF_ge hvF_lt]
              have hsub : (⟨vF.val - (2 * m + 5), by omega⟩ : Fin (2 * m + 3)) = cF := Fin.ext hvF_sub
              simpa only [hsub] using hcF_adj
            rw [dite_eq_left hvF]; unfold t3k2YDir
            rw [ite_eq_left rfl, ite_eq_right (fun h => by omega),
              ite_eq_left ⟨hX.1, hX.2, hvF_ge, hvF_lt⟩,
              ite_eq_left (by rw [hvF_sub]; exact hcF_step')]
          · intro v _ hvne; split_ifs with hv
            · unfold t3k2YDir; rw [ite_eq_left rfl, ite_eq_right (fun h => by omega)]
              by_cases hvX : 2 * m + 5 ≤ v.val ∧ v.val < 4 * m + 8
              · rw [ite_eq_left ⟨hX.1, hX.2, hvX⟩]
                have hne_s : ((v.val - (2 * m + 5)) + (2 * m + 3) - (e.1.1.val - (2 * m + 5))) % (2 * m + 3) ≠ m + 2 := fun hs => by
                  have hrv : (rotTournament (m + 1)).adj ⟨e.1.2.val - (2 * m + 5), by omega⟩ ⟨v.val - (2 * m + 5), by omega⟩ = true := by
                    change (t3k2NoD m).adj e.1.2 v = true at hv; rw [t3k2NoD_adj_XX m hX.2.1 hX.2.2 hvX.1 hvX.2] at hv; exact hv
                  have hs' : ((v.val - (2 * m + 5)) + (2 * (m + 1) + 1) - (e.1.1.val - (2 * m + 5))) % (2 * (m + 1) + 1) = (m + 1) + 1 := by
                    rw [h23, h12]; exact hs
                  have := hcF_uniq ⟨v.val - (2 * m + 5), by omega⟩ ⟨hrv, hs'⟩
                  exact hvne (Fin.ext (by have := congrArg Fin.val this; dsimp [vF] at this ⊢; omega))
                rw [ite_eq_right hne_s]
              · rw [ite_eq_right (fun h => hvX h.2.2), ite_eq_right (fun h => by omega), hb1, hb2]
                generalize t3k2Blk m v = b3; fin_cases b3 <;> rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : (∑ u : Fin n, if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0) = 1 / 2 := by
          rw [Finset.sum_eq_single uB]
          · have huB : T.adj uB e.1.1 = true := by
              change (t3k2NoD m).adj uB e.1.1 = true; rw [t3k2NoD_adj_XX m huB_ge huB_lt hX.1.1 hX.1.2]
              have hsub : (⟨uB.val - (2 * m + 5), by omega⟩ : Fin (2 * m + 3)) = cB := Fin.ext huB_sub
              simpa only [hsub] using hcB_adj
            rw [dite_eq_left huB]; unfold t3k2YDir
            rw [ite_eq_left rfl, ite_eq_right (fun h => by omega),
              ite_eq_left ⟨⟨huB_ge, huB_lt⟩, hX.1, hX.2⟩,
              ite_eq_left (by rw [huB_sub]; exact hcB_step')]
          · intro u _ hune; split_ifs with hu
            · unfold t3k2YDir; rw [ite_eq_left rfl, ite_eq_right (fun h => by omega)]
              by_cases huX : 2 * m + 5 ≤ u.val ∧ u.val < 4 * m + 8
              · rw [ite_eq_left ⟨huX, hX.1, hX.2⟩]
                have hne_s : ((e.1.2.val - (2 * m + 5)) + (2 * m + 3) - (u.val - (2 * m + 5))) % (2 * m + 3) ≠ m + 2 := fun hs => by
                  have hru : (rotTournament (m + 1)).adj ⟨u.val - (2 * m + 5), by omega⟩ ⟨e.1.1.val - (2 * m + 5), by omega⟩ = true := by
                    change (t3k2NoD m).adj u e.1.1 = true at hu; rw [t3k2NoD_adj_XX m huX.1 huX.2 hX.1.1 hX.1.2] at hu; exact hu
                  have hs' : ((e.1.2.val - (2 * m + 5)) + (2 * (m + 1) + 1) - (u.val - (2 * m + 5))) % (2 * (m + 1) + 1) = (m + 1) + 1 := by
                    rw [h23, h12]; exact hs
                  have := hcB_uniq ⟨u.val - (2 * m + 5), by omega⟩ ⟨hru, hs'⟩
                  exact hune (Fin.ext (by have := congrArg Fin.val this; dsimp [uB] at this ⊢; omega))
                rw [ite_eq_right hne_s]
              · rw [ite_eq_right (fun h => huX h.1), ite_eq_right (fun h => by omega), hb1, hb2]
                generalize t3k2Blk m u = b0; fin_cases b0 <;> rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hF, hB]; norm_num
      -- Case 3: Internal `Z`
      · by_cases hZ : 4 * m + 8 ≤ e.1.1.val ∧ 4 * m + 8 ≤ e.1.2.val
        · have hrot_e : (rotTournament (m + 1)).adj ⟨e.1.1.val - (4 * m + 8), by have := e.1.1.isLt; omega⟩
              ⟨e.1.2.val - (4 * m + 8), by have := e.1.2.isLt; omega⟩ = true := by
            rw [t3k2NoD_adj_ZZ m hZ.1 hZ.2] at he_adj; exact he_adj
          obtain ⟨⟨cF, ⟨hcF_adj, hcF_step⟩, hcF_uniq⟩, ⟨cB, ⟨hcB_adj, hcB_step⟩, hcB_uniq⟩⟩ :=
            rotTournament_unique_2fac_partners (m + 1) ⟨e.1.1.val - (4 * m + 8), by have := e.1.1.isLt; omega⟩
              ⟨e.1.2.val - (4 * m + 8), by have := e.1.2.isLt; omega⟩ hrot_e
          have h23 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          have h12 : (m + 1) + 1 = m + 2 := by omega
          have hcF_step' : (cF.val + (2 * m + 3) - (e.1.1.val - (4 * m + 8))) % (2 * m + 3) = m + 2 := by
            rw [← h23, ← h12]; exact hcF_step
          have hcB_step' : ((e.1.2.val - (4 * m + 8)) + (2 * m + 3) - cB.val) % (2 * m + 3) = m + 2 := by
            rw [← h23, ← h12]; exact hcB_step
          have hb1 : t3k2Blk m e.1.1 = 4 := (t3k2Blk_bounds m e.1.1).2.2.2.2.mpr hZ.1
          have hb2 : t3k2Blk m e.1.2 = 4 := (t3k2Blk_bounds m e.1.2).2.2.2.2.mpr hZ.2
          let vF : Fin n := ⟨cF.val + (4 * m + 8), by have := cF.isLt; omega⟩
          let uB : Fin n := ⟨cB.val + (4 * m + 8), by have := cB.isLt; omega⟩
          have hvF_ge : 4 * m + 8 ≤ vF.val := by dsimp [vF]; omega
          have hvF_sub : vF.val - (4 * m + 8) = cF.val := by dsimp [vF]; omega
          have huB_ge : 4 * m + 8 ≤ uB.val := by dsimp [uB]; omega
          have huB_sub : uB.val - (4 * m + 8) = cB.val := by dsimp [uB]; omega
          have hF : (∑ v : Fin n, if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0) = 1 / 2 := by
            rw [Finset.sum_eq_single vF]
            · have hvF : T.adj e.1.2 vF = true := by
                change (t3k2NoD m).adj e.1.2 vF = true; rw [t3k2NoD_adj_ZZ m hZ.2 hvF_ge]
                have hsub : (⟨vF.val - (4 * m + 8), by have := vF.isLt; omega⟩ : Fin (2 * m + 3)) = cF := Fin.ext hvF_sub
                simpa only [hsub] using hcF_adj
              rw [dite_eq_left hvF]; unfold t3k2YDir
              rw [ite_eq_left rfl, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
                ite_eq_left ⟨hZ.1, hZ.2, hvF_ge⟩,
                ite_eq_left (by rw [hvF_sub]; exact hcF_step')]
            · intro v _ hvne; split_ifs with hv
              · unfold t3k2YDir; rw [ite_eq_left rfl, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
                by_cases hvZ : 4 * m + 8 ≤ v.val
                · rw [ite_eq_left ⟨hZ.1, hZ.2, hvZ⟩]
                  have hne_s : ((v.val - (4 * m + 8)) + (2 * m + 3) - (e.1.1.val - (4 * m + 8))) % (2 * m + 3) ≠ m + 2 := fun hs => by
                    have hrv : (rotTournament (m + 1)).adj ⟨e.1.2.val - (4 * m + 8), by have := e.1.2.isLt; omega⟩
                        ⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩ = true := by
                      change (t3k2NoD m).adj e.1.2 v = true at hv; rw [t3k2NoD_adj_ZZ m hZ.2 hvZ] at hv; exact hv
                    have hs' : ((v.val - (4 * m + 8)) + (2 * (m + 1) + 1) - (e.1.1.val - (4 * m + 8))) % (2 * (m + 1) + 1) = (m + 1) + 1 := by
                      rw [h23, h12]; exact hs
                    have := hcF_uniq ⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩ ⟨hrv, hs'⟩
                    exact hvne (Fin.ext (by have := congrArg Fin.val this; dsimp [vF] at this ⊢; omega))
                  rw [ite_eq_right hne_s]
                · rw [ite_eq_right (fun h => hvZ h.2.2), hb1, hb2]
                  generalize t3k2Blk m v = b3; fin_cases b3 <;> rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : (∑ u : Fin n, if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0) = 1 / 2 := by
            rw [Finset.sum_eq_single uB]
            · have huB : T.adj uB e.1.1 = true := by
                change (t3k2NoD m).adj uB e.1.1 = true; rw [t3k2NoD_adj_ZZ m huB_ge hZ.1]
                have hsub : (⟨uB.val - (4 * m + 8), by have := uB.isLt; omega⟩ : Fin (2 * m + 3)) = cB := Fin.ext huB_sub
                simpa only [hsub] using hcB_adj
              rw [dite_eq_left huB]; unfold t3k2YDir
              rw [ite_eq_left rfl, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
                ite_eq_left ⟨huB_ge, hZ.1, hZ.2⟩,
                ite_eq_left (by rw [huB_sub]; exact hcB_step')]
            · intro u _ hune; split_ifs with hu
              · unfold t3k2YDir; rw [ite_eq_left rfl, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
                by_cases huZ : 4 * m + 8 ≤ u.val
                · rw [ite_eq_left ⟨huZ, hZ.1, hZ.2⟩]
                  have hne_s : ((e.1.2.val - (4 * m + 8)) + (2 * m + 3) - (u.val - (4 * m + 8))) % (2 * m + 3) ≠ m + 2 := fun hs => by
                    have hru : (rotTournament (m + 1)).adj ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩
                        ⟨e.1.1.val - (4 * m + 8), by have := e.1.1.isLt; omega⟩ = true := by
                      change (t3k2NoD m).adj u e.1.1 = true at hu; rw [t3k2NoD_adj_ZZ m huZ hZ.1] at hu; exact hu
                    have hs' : ((e.1.2.val - (4 * m + 8)) + (2 * (m + 1) + 1) - (u.val - (4 * m + 8))) % (2 * (m + 1) + 1) = (m + 1) + 1 := by
                      rw [h23, h12]; exact hs
                    have := hcB_uniq ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩ ⟨hru, hs'⟩
                    exact hune (Fin.ext (by have := congrArg Fin.val this; dsimp [uB] at this ⊢; omega))
                  rw [ite_eq_right hne_s]
                · rw [ite_eq_right (fun h => huZ h.1), hb1, hb2]
                  generalize t3k2Blk m u = b0; fin_cases b0 <;> rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hF, hB]; norm_num
        -- Case 4: Cross-block arc `e` — instant `Fin 5` sum!
        · have hF_eq : (∑ v : Fin n, if hv : T.adj e.1.2 v = true then t3k2YDir m e ⟨(e.1.2, v), hv⟩ else 0) =
              ∑ b3 : Fin 5, (blkCard b3 : ℝ) * t3k2CrossWt m (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) b3 := by
            rw [← hsum_blk]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hcw : t3k2CrossWt m (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) (t3k2Blk m v) = 0
            · rw [hcw]; split_ifs with hv
              · unfold t3k2YDir
                rw [ite_eq_left rfl, ite_eq_right (fun h => hA ⟨h.1, h.2.1⟩),
                  ite_eq_right (fun h => hX ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hZ ⟨h.1, h.2.1⟩), hcw]
              · rfl
            · have hv := (t3k2NoD_cross_adj_of_wt m e.1.1 e.1.2 v hcw).2.1
              rw [dite_eq_left hv]; unfold t3k2YDir
              rw [ite_eq_left rfl, ite_eq_right (fun h => hA ⟨h.1, h.2.1⟩),
                ite_eq_right (fun h => hX ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hZ ⟨h.1, h.2.1⟩)]
          have hB_eq : (∑ u : Fin n, if hu : T.adj u e.1.1 = true then t3k2YDir m ⟨(u, e.1.1), hu⟩ e else 0) =
              ∑ b0 : Fin 5, (blkCard b0 : ℝ) * t3k2CrossWt m b0 (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) := by
            rw [← hsum_blk]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hcw : t3k2CrossWt m (t3k2Blk m u) (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) = 0
            · rw [hcw]; split_ifs with hu
              · unfold t3k2YDir
                rw [ite_eq_left rfl, ite_eq_right (fun h => hA ⟨h.2.1, h.2.2⟩),
                  ite_eq_right (fun h => hX ⟨h.2.1, h.2.2⟩), ite_eq_right (fun h => hZ ⟨h.2.1, h.2.2⟩), hcw]
              · rfl
            · have hu := (t3k2NoD_cross_adj_of_wt m u e.1.1 e.1.2 hcw).1
              rw [dite_eq_left hu]; unfold t3k2YDir
              rw [ite_eq_left rfl, ite_eq_right (fun h => hA ⟨h.2.1, h.2.2⟩),
                ite_eq_right (fun h => hX ⟨h.2.1, h.2.2⟩), ite_eq_right (fun h => hZ ⟨h.2.1, h.2.2⟩)]
          rw [hF_eq, hB_eq]
          have h1b := t3k2Blk_bounds m e.1.1; have h2b := t3k2Blk_bounds m e.1.2
          refine t3k2CrossWt_row_col_sum m (t3k2Blk m e.1.1) (t3k2Blk m e.1.2) ?_
          generalize hb1 : t3k2Blk m e.1.1 = b1 at h1b
          generalize hb2 : t3k2Blk m e.1.2 = b2 at h2b
          fin_cases b1 <;> fin_cases b2
          all_goals
            first
              | exact Or.inl ⟨rfl, rfl⟩
              | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
              | (exfalso
                 try (have := h1b.1.mp rfl)
                 try (have := h1b.2.1.mp rfl)
                 try (have := h1b.2.2.1.mp rfl)
                 try (have := h1b.2.2.2.1.mp rfl)
                 try (have := h1b.2.2.2.2.mp rfl)
                 try (have := h2b.1.mp rfl)
                 try (have := h2b.2.1.mp rfl)
                 try (have := h2b.2.2.1.mp rfl)
                 try (have := h2b.2.2.2.1.mp rfl)
                 try (have := h2b.2.2.2.2.mp rfl)
                 first
                   | (exact hA ⟨by omega, by omega⟩)
                   | (rw [t3k2NoD_adj_AX m (by omega) (by omega) (by omega)] at he_adj; exact absurd (of_decide_eq_true he_adj) (by omega))
                   | (rw [t3k2NoD_adj_AZ m (by omega) (by omega)] at he_adj; have := of_decide_eq_true he_adj; omega)
                   | (rw [t3k2NoD_adj_XA m (by omega) (by omega) (by omega)] at he_adj; have := of_decide_eq_true he_adj; omega)
                   | (rw [t3k2NoD_adj_ZA m (by omega) (by omega)] at he_adj; exact absurd (of_decide_eq_true he_adj) (by omega))
                   | (rw [t3k2NoD_adj_ZX m (by omega) (by omega) (by omega)] at he_adj; cases he_adj))
  have hFPM : (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧ (∀ e, ∑ f : ArcPair T, y e f = 1) := by
    refine ⟨fun e f => add_nonneg (hyDir_nn e f) (hyDir_nn f e), fun e f => add_comm _ _, ?_, hdeg_one⟩
    intro e f hnot
    have h1 : t3k2YDir m e f = 0 := by by_contra hne; exact hnot (Or.inl (hyDir_supp e f hne))
    have h2 : t3k2YDir m f e = 0 := by by_contra hne; exact hnot (Or.inr (hyDir_supp f e hne))
    dsimp only [y]; rw [h1, h2, add_zero]
  have hGate12 : ∀ A : Fin n → Fin n → ℝ,
      (∀ u v w : Fin n, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤ ((n * (n - 1) : ℕ) : ℝ) / 4 := by
    intro A hPair
    have hsumA : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then A u v else 0) =
        ∑ e : ArcPair T, A e.1.1 e.1.2 := by
      rw [show (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then A u v else 0) =
          ∑ p : Fin n × Fin n, if T.adj p.1 p.2 = true then A p.1 p.2 else 0
          from (Fintype.sum_prod_type (fun p : Fin n × Fin n => if T.adj p.1 p.2 = true then A p.1 p.2 else 0)).symm,
        ← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun p : Fin n × Fin n => T.adj p.1 p.2 = true)
        (Finset.univ.filter fun p : Fin n × Fin n => T.adj p.1 p.2 = true)
        (fun p => by simp) (fun p => A p.1 p.2)
    have hcardE : (Fintype.card (ArcPair T) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
      have h1 := tournament_arc_sum_one T (t3k2NoD_isRegularTournament_and_B0_deficiency m).1
      rw [← h1, show (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (1 : ℝ) else 0) =
          ∑ p : Fin n × Fin n, if T.adj p.1 p.2 = true then (1 : ℝ) else 0
          from (Fintype.sum_prod_type (fun p : Fin n × Fin n => if T.adj p.1 p.2 = true then (1 : ℝ) else 0)).symm,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : (Finset.univ.filter fun p : Fin n × Fin n => T.adj p.1 p.2 = true).card = Fintype.card (ArcPair T) :=
        (Fintype.card_subtype (fun p : Fin n × Fin n => T.adj p.1 p.2 = true)).symm
      rw [hc]
    have h2A : 2 * (∑ e : ArcPair T, A e.1.1 e.1.2) =
        ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e.1.1 e.1.2 + A f.1.1 f.1.2) := by
      have h1 : (∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A e.1.1 e.1.2) = ∑ e : ArcPair T, A e.1.1 e.1.2 :=
        Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_mul, hFPM.2.2.2 e, one_mul]
      have h2 : (∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A f.1.1 f.1.2) = ∑ f : ArcPair T, A f.1.1 f.1.2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by
          have : ∀ e : ArcPair T, y e f = y f e := fun e => hFPM.2.1 e f
          simp_rw [this, ← Finset.sum_mul, hFPM.2.2.2 f, one_mul]
      calc 2 * (∑ e : ArcPair T, A e.1.1 e.1.2)
          = (∑ e : ArcPair T, A e.1.1 e.1.2) + (∑ f : ArcPair T, A f.1.1 f.1.2) := two_mul _
        _ = (∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A e.1.1 e.1.2) +
            (∑ e : ArcPair T, ∑ f : ArcPair T, y e f * A f.1.1 f.1.2) := congrArg₂ (· + ·) h1.symm h2.symm
        _ = ∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e.1.1 e.1.2 + A f.1.1 f.1.2) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun f _ => by ring
    have hle : (∑ e : ArcPair T, ∑ f : ArcPair T, y e f * (A e.1.1 e.1.2 + A f.1.1 f.1.2)) ≤
        ∑ e : ArcPair T, ∑ f : ArcPair T, y e f := by
      refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
      by_cases hadj : pairwiseC3Adj T e f
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hbd := hPair e.1.1 e.1.2 f.1.2 e.2 (h1 ▸ f.2) h2
          have heq : A e.1.2 f.1.2 = A f.1.1 f.1.2 := congrArg (fun x => A x f.1.2) h1
          exact mul_le_of_le_one_right (hFPM.1 e f) (by linarith)
        · have hbd := hPair f.1.1 f.1.2 e.1.2 f.2 (h1 ▸ e.2) h2
          have heq : A f.1.2 e.1.2 = A e.1.1 e.1.2 := congrArg (fun x => A x e.1.2) h1
          exact mul_le_of_le_one_right (hFPM.1 e f) (by linarith)
      · rw [hFPM.2.2.1 e f hadj, zero_mul]
    have hsumy : (∑ e : ArcPair T, ∑ f : ArcPair T, y e f) = (Fintype.card (ArcPair T) : ℝ) := by
      simp_rw [hFPM.2.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsumA]; linarith
  exact ⟨⟨y, hFPM⟩, hGate12⟩

private lemma t3k2NoD_c3_exact (m : ℕ) :
    let T := t3k2NoD m
    let k : ℕ := 2 * m + 3
    let n : ℕ := 6 * m + 11
    let t : ℕ := m + 2
    let is0 (v : Fin n) : Prop := v.val = 0
    let isA (v : Fin n) : Prop := v.val < 2 * m + 5
    let isX (v : Fin n) : Prop := 2 * m + 5 ≤ v.val ∧ v.val < 4 * m + 8
    let isZ (v : Fin n) : Prop := 4 * m + 8 ≤ v.val
    (∀ u v : Fin n, T.adj u v = true →
      ¬(isX u ∧ isX v) → ¬(isZ u ∧ isZ v) → ¬(isX u ∧ is0 v) → ¬(is0 u ∧ isZ v) →
      ¬(isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0) →
      k ≤ tournamentC3Count T u v) ∧
    (∀ u v : Fin n, (huX : isX u) → (hvX : isX v) → T.adj u v = true →
      tournamentC3Count T u v =
        tournamentC3Count (rotTournament (m + 1)) ⟨u.val - (2 * m + 5), by dsimp only [isX] at huX; omega⟩
          ⟨v.val - (2 * m + 5), by dsimp only [isX] at hvX; omega⟩) ∧
    (∀ u v : Fin n, isZ u → isZ v → T.adj u v = true →
      tournamentC3Count T u v =
        tournamentC3Count (rotTournament (m + 1)) ⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩ ⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩) ∧
    (∀ u v : Fin n, isX u → is0 v → tournamentC3Count T u v = t) ∧
    (∀ u v : Fin n, is0 u → isZ v → tournamentC3Count T u v = t) ∧
    (∀ u v : Fin n, (huA : isA u) → (hvA : isA v) → u.val ≠ 0 → v.val ≠ 0 → T.adj u v = true →
      tournamentC3Count T u v = tournamentC3Count (rotTournament t) ⟨u.val, by dsimp only [isA, t] at huA ⊢; omega⟩
        ⟨v.val, by dsimp only [isA, t] at hvA ⊢; omega⟩) := by
  intro T k n t is0 isA isX isZ
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ n →
      (Finset.univ.filter fun u : Fin n => a ≤ u.val ∧ u.val < b).card = b - a := by
    intro a b hab hb
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2)
      (fun u1 _ u2 _ h => Fin.ext h) (fun x hx => ⟨⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩) |>.trans (Nat.card_Ico a b)
  -- Compute exact `c₃(u, v)` on EVERY arc of `t3k2NoD m` to evaluate the slack sum `∑ max(2 - 2 c₃/k, 0)`!
  have hc3_ge_k_other : ∀ u v : Fin n, T.adj u v = true →
      ¬(isX u ∧ isX v) → ¬(isZ u ∧ isZ v) → ¬(isX u ∧ is0 v) → ¬(is0 u ∧ isZ v) →
      ¬(isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0) →
      k ≤ tournamentC3Count T u v := by
    intro u v huv hnXX hnZZ hnX0 hn0Z hnA0
    unfold tournamentC3Count
    by_cases huA : isA u <;> by_cases hvA : isA v
    · -- Must have `u = 0` (`0 → Y`) or `v = 0` (`W → 0`)!
      by_cases hu0 : u.val = 0
      · -- `0 → Y`: every `x ∈ X` satisfies `v → x → 0` (`k` witnesses)!
        have hvne0 : v.val ≠ 0 := fun h => by have := Fin.ext (hu0.trans h.symm); subst this; rw [T.irrefl] at huv; cases huv
        have hsub : (Finset.univ.filter fun z : Fin n => 2 * m + 5 ≤ z.val ∧ z.val < 4 * m + 8) ⊆
            Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true := fun z hz => by
          have hzr := (Finset.mem_filter.mp hz).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m hvA hzr.1 hzr.2]; exact decide_eq_true hvne0
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XA m hzr.1 hzr.2 huA, hu0]; rfl
        calc k = 4 * m + 8 - (2 * m + 5) := by dsimp only [k]; omega
          _ = (Finset.univ.filter fun z : Fin n => 2 * m + 5 ≤ z.val ∧ z.val < 4 * m + 8).card := (hcard_Ico _ _ (by omega) (by omega)).symm
          _ ≤ _ := Finset.card_le_card hsub
      · have hv0 : v.val = 0 := by by_contra hvne; exact hnA0 ⟨huA, hvA, hu0, hvne⟩
        -- `W → 0`: every `z ∈ Z` satisfies `0 → z → u` (`k` witnesses)!
        have hsub : (Finset.univ.filter fun z : Fin n => 4 * m + 8 ≤ z.val ∧ z.val < 6 * m + 11) ⊆
            Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true := fun z hz => by
          have hzr := (Finset.mem_filter.mp hz).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AZ m hvA hzr.1, hv0]; rfl
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m hzr.1 huA]; exact decide_eq_true hu0
        calc k = 6 * m + 11 - (4 * m + 8) := by dsimp only [k]; omega
          _ = (Finset.univ.filter fun z : Fin n => 4 * m + 8 ≤ z.val ∧ z.val < 6 * m + 11).card := (hcard_Ico _ _ (by omega) (by omega)).symm
          _ ≤ _ := Finset.card_le_card hsub
    · -- `u ∈ A, v ∉ A`: cannot be `0 → Z`, so `u ∈ A \ {0}, v ∈ X`: every `z ∈ Z` satisfies `v → z → u`!
      have hvX : isX v := by
        by_contra hnot
        have hvZ : isZ v := by dsimp only [isA, isX, isZ] at hvA hnot ⊢; omega
        have hu0 : is0 u := by
          dsimp only [isA, isZ] at huA hvZ
          rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AZ m huA hvZ] at huv; exact of_decide_eq_true huv
        exact hn0Z ⟨hu0, hvZ⟩
      have hune0 : u.val ≠ 0 := by
        dsimp only [isA, isX] at huA hvX
        rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m huA hvX.1 hvX.2] at huv; exact of_decide_eq_true huv
      have hsub : (Finset.univ.filter fun z : Fin n => 4 * m + 8 ≤ z.val ∧ z.val < 6 * m + 11) ⊆
          Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true := fun z hz => by
        have hzr := (Finset.mem_filter.mp hz).2
        dsimp only [isA, isX] at huA hvX
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact t3k2NoD_adj_XZ m hvX.1 hvX.2 hzr.1
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m hzr.1 huA]; exact decide_eq_true hune0
      calc k = 6 * m + 11 - (4 * m + 8) := by dsimp only [k]; omega
        _ = (Finset.univ.filter fun z : Fin n => 4 * m + 8 ≤ z.val ∧ z.val < 6 * m + 11).card := (hcard_Ico _ _ (by omega) (by omega)).symm
        _ ≤ _ := Finset.card_le_card hsub
    · -- `u ∉ A, v ∈ A`: cannot be `X → 0`, so `u ∈ Z, v ∈ A \ {0}`: every `x ∈ X` satisfies `v → x → u`!
      have huZ : isZ u := by
        by_contra hnot
        have huX : isX u := by dsimp only [isA, isX, isZ] at huA hnot ⊢; omega
        have hv0 : is0 v := by
          dsimp only [isA, isX] at hvA huX
          rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_XA m huX.1 huX.2 hvA] at huv; exact of_decide_eq_true huv
        exact hnX0 ⟨huX, hv0⟩
      have hvne0 : v.val ≠ 0 := by
        dsimp only [isA, isZ] at hvA huZ
        rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m huZ hvA] at huv; exact of_decide_eq_true huv
      have hsub : (Finset.univ.filter fun z : Fin n => 2 * m + 5 ≤ z.val ∧ z.val < 4 * m + 8) ⊆
          Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true := fun z hz => by
        have hzr := (Finset.mem_filter.mp hz).2
        dsimp only [isA, isZ] at hvA huZ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m hvA hzr.1 hzr.2]; exact decide_eq_true hvne0
        · exact t3k2NoD_adj_XZ m hzr.1 hzr.2 huZ
      calc k = 4 * m + 8 - (2 * m + 5) := by dsimp only [k]; omega
        _ = (Finset.univ.filter fun z : Fin n => 2 * m + 5 ≤ z.val ∧ z.val < 4 * m + 8).card := (hcard_Ico _ _ (by omega) (by omega)).symm
        _ ≤ _ := Finset.card_le_card hsub
    · -- `u ∉ A, v ∉ A`: cannot be `X → X`, `Z → Z`, or `Z → X`, so `X → Z`: every `a ∈ A \ {0}` (`2m+4 ≥ k`) witnesses!
      have huX : isX u := by
        by_contra hnot
        have huZ : isZ u := by dsimp only [isA, isX, isZ] at huA hnot ⊢; omega
        by_cases hvX : isX v
        · dsimp only [isA, isX, isZ] at huA hvA hvX huZ
          rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZX m huZ hvX.1 hvX.2] at huv; cases huv
        · exact hnZZ ⟨huZ, by dsimp only [isA, isX, isZ] at hvA hvX ⊢; omega⟩
      have hvZ : isZ v := by
        by_contra hnot; exact hnXX ⟨huX, by dsimp only [isA, isX, isZ] at hvA hnot ⊢; omega⟩
      have hsub : (Finset.univ.filter fun z : Fin n => 1 ≤ z.val ∧ z.val < 2 * m + 5) ⊆
          Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true := fun z hz => by
        have hzr := (Finset.mem_filter.mp hz).2
        dsimp only [isX, isZ] at huX hvZ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m hvZ hzr.2]; exact decide_eq_true (by omega)
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m hzr.2 huX.1 huX.2]; exact decide_eq_true (by omega)
      calc k ≤ 2 * m + 5 - 1 := by dsimp only [k]; omega
        _ = (Finset.univ.filter fun z : Fin n => 1 ≤ z.val ∧ z.val < 2 * m + 5).card := (hcard_Ico _ _ (by omega) (by omega)).symm
        _ ≤ _ := Finset.card_le_card hsub
  -- Exact `c₃` on the 5 low-`c₃` classes:
  -- 1. `X → 0`: `c₃ = t` (exact `Y`)
  have hc3_X0 : ∀ u v : Fin n, isX u → is0 v → tournamentC3Count T u v = t := by
    intro u v huX hv0; unfold tournamentC3Count
    have heq : (Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true) =
        Finset.univ.filter fun z : Fin n => 1 ≤ z.val ∧ z.val < m + 3 := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [isX, is0] at huX hv0
      constructor
      · rintro ⟨hvz, hzu⟩
        by_cases hzA : z.val < 2 * m + 5
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m (by omega) hzA] at hvz
          simp only [rotTournament, decide_eq_true_eq, hv0, Nat.sub_zero] at hvz
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hvz; omega
        · by_cases hzX : z.val < 4 * m + 8
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m (by omega) (by omega) hzX, hv0] at hvz; simp at hvz
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZX m (by omega) huX.1 huX.2] at hzu; cases hzu
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m (by omega) (by omega)]
          simp only [rotTournament, decide_eq_true_eq, hv0, Nat.sub_zero]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AX m (by omega) huX.1 huX.2]; exact decide_eq_true (by omega)
    rw [heq, hcard_Ico 1 (m + 3) (by omega) (by omega)]; dsimp only [t]; omega
  -- 2. `0 → Z`: `c₃ = t` (exact `W`)
  have hc3_0Z : ∀ u v : Fin n, is0 u → isZ v → tournamentC3Count T u v = t := by
    intro u v hu0 hvZ; unfold tournamentC3Count
    have heq : (Finset.univ.filter fun z : Fin n => T.adj v z = true ∧ T.adj z u = true) =
        Finset.univ.filter fun z : Fin n => m + 3 ≤ z.val ∧ z.val < 2 * m + 5 := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [is0, isZ] at hu0 hvZ
      constructor
      · rintro ⟨hvz, hzu⟩
        by_cases hzA : z.val < 2 * m + 5
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m hzA (by omega)] at hzu
          simp only [rotTournament, decide_eq_true_eq, hu0, zero_add] at hzu
          by_cases hz0 : z.val = 0
          · simp [hz0] at hzu
          · rw [Nat.mod_eq_of_lt (by omega)] at hzu; omega
        · by_cases hzX : z.val < 4 * m + 8
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZX m hvZ (by omega) hzX] at hvz; cases hvz
          · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m (by omega) (by omega), hu0] at hzu; simp at hzu
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_ZA m hvZ h2]; exact decide_eq_true (by omega)
        · rw [show T = t3k2NoD m from rfl, t3k2NoD_adj_AA m h2 (by omega)]
          simp only [rotTournament, decide_eq_true_eq, hu0, zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [heq, hcard_Ico (m + 3) (2 * m + 5) (by omega) (by omega)]; dsimp only [t]; omega
  -- 3. Internal `X`: `c₃(u, v) = c₃^{rot}(u', v')` (no outside witness!)
  have hc3_XX : ∀ (u v : Fin n) (huX : isX u) (hvX : isX v), T.adj u v = true →
      tournamentC3Count T u v = tournamentC3Count (rotTournament (m + 1)) ⟨u.val - (2 * m + 5), by dsimp only [isX] at huX; omega⟩
        ⟨v.val - (2 * m + 5), by dsimp only [isX] at hvX; omega⟩ := by
    intro u v huX hvX _
    have hzX_of : ∀ z : Fin n, T.adj v z = true ∧ T.adj z u = true → 2 * m + 5 ≤ z.val ∧ z.val < 4 * m + 8 := by
      intro z h; dsimp only [isX] at huX hvX
      by_cases hzA : z.val < 2 * m + 5
      · have h1 := h.1; have h2 := h.2
        change (t3k2NoD m).adj v z = true at h1; change (t3k2NoD m).adj z u = true at h2
        rw [t3k2NoD_adj_XA m hvX.1 hvX.2 hzA] at h1; rw [t3k2NoD_adj_AX m hzA huX.1 huX.2] at h2
        exact absurd (of_decide_eq_true h1) (of_decide_eq_true h2)
      · by_cases hzX' : z.val < 4 * m + 8
        · omega
        · have h2 := h.2; change (t3k2NoD m).adj z u = true at h2
          rw [t3k2NoD_adj_ZX m (by omega) huX.1 huX.2] at h2; cases h2
    unfold tournamentC3Count
    refine Finset.card_bij
      (fun z hz => ⟨z.val - (2 * m + 5), by have := hzX_of z (Finset.mem_filter.mp hz).2; omega⟩) ?_ ?_ ?_
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      have hzX := hzX_of z h
      dsimp only [isX] at huX hvX
      have h1 : (t3k2NoD m).adj v z = true := h.1
      have h2 : (t3k2NoD m).adj z u = true := h.2
      rw [t3k2NoD_adj_XX m hvX.1 hvX.2 hzX.1 hzX.2] at h1
      rw [t3k2NoD_adj_XX m hzX.1 hzX.2 huX.1 huX.2] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro z1 hz1 z2 hz2 heq
      have hz1X := hzX_of z1 (Finset.mem_filter.mp hz1).2
      have hz2X := hzX_of z2 (Finset.mem_filter.mp hz2).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro b hb
      have h := (Finset.mem_filter.mp hb).2
      dsimp only [isX] at huX hvX
      let z : Fin n := ⟨b.val + (2 * m + 5), by have := b.isLt; omega⟩
      have hz1 : 2 * m + 5 ≤ z.val := by dsimp [z]; omega
      have hz2 : z.val < 4 * m + 8 := by have := b.isLt; dsimp [z]; omega
      have hsub : (⟨z.val - (2 * m + 5), by omega⟩ : Fin (2 * m + 3)) = b := Fin.ext (by dsimp [z]; omega)
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hsub⟩
      · change (t3k2NoD m).adj v z = true; rw [t3k2NoD_adj_XX m hvX.1 hvX.2 hz1 hz2]; simpa only [hsub] using h.1
      · change (t3k2NoD m).adj z u = true; rw [t3k2NoD_adj_XX m hz1 hz2 huX.1 huX.2]; simpa only [hsub] using h.2
  -- 4. Internal `Z`: `c₃(u, v) = c₃^{rot}(u', v')` (no outside witness!)
  have hc3_ZZ : ∀ (u v : Fin n) (huZ : isZ u) (hvZ : isZ v), T.adj u v = true →
      tournamentC3Count T u v = tournamentC3Count (rotTournament (m + 1)) ⟨u.val - (4 * m + 8), by have := u.isLt; dsimp only [isZ] at huZ; omega⟩
        ⟨v.val - (4 * m + 8), by have := v.isLt; dsimp only [isZ] at hvZ; omega⟩ := by
    intro u v huZ hvZ _
    have hzZ_of : ∀ z : Fin n, T.adj v z = true ∧ T.adj z u = true → 4 * m + 8 ≤ z.val := by
      intro z h; dsimp only [isZ] at huZ hvZ
      by_cases hzA : z.val < 2 * m + 5
      · have h1 := h.1; have h2 := h.2
        change (t3k2NoD m).adj v z = true at h1; change (t3k2NoD m).adj z u = true at h2
        rw [t3k2NoD_adj_ZA m hvZ hzA] at h1; rw [t3k2NoD_adj_AZ m hzA huZ] at h2
        exact absurd (of_decide_eq_true h2) (of_decide_eq_true h1)
      · by_cases hzX : z.val < 4 * m + 8
        · have h1 := h.1; change (t3k2NoD m).adj v z = true at h1
          rw [t3k2NoD_adj_ZX m hvZ (by omega) hzX] at h1; cases h1
        · omega
    unfold tournamentC3Count
    refine Finset.card_bij
      (fun z hz => ⟨z.val - (4 * m + 8), by have := z.isLt; have := hzZ_of z (Finset.mem_filter.mp hz).2; omega⟩) ?_ ?_ ?_
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      have hzZ := hzZ_of z h
      dsimp only [isZ] at huZ hvZ
      have h1 : (t3k2NoD m).adj v z = true := h.1
      have h2 : (t3k2NoD m).adj z u = true := h.2
      rw [t3k2NoD_adj_ZZ m hvZ hzZ] at h1
      rw [t3k2NoD_adj_ZZ m hzZ huZ] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro z1 hz1 z2 hz2 heq
      have hz1Z := hzZ_of z1 (Finset.mem_filter.mp hz1).2
      have hz2Z := hzZ_of z2 (Finset.mem_filter.mp hz2).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro b hb
      have h := (Finset.mem_filter.mp hb).2
      dsimp only [isZ] at huZ hvZ
      let z : Fin n := ⟨b.val + (4 * m + 8), by have := b.isLt; omega⟩
      have hzZ : 4 * m + 8 ≤ z.val := by dsimp [z]; omega
      have hsub : (⟨z.val - (4 * m + 8), by have := z.isLt; omega⟩ : Fin (2 * m + 3)) = b := Fin.ext (by dsimp [z]; omega)
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hsub⟩
      · change (t3k2NoD m).adj v z = true; rw [t3k2NoD_adj_ZZ m hvZ hzZ]; simpa only [hsub] using h.1
      · change (t3k2NoD m).adj z u = true; rw [t3k2NoD_adj_ZZ m hzZ huZ]; simpa only [hsub] using h.2
  -- 5. Internal `A \ {0}`: `c₃(u, v) = c₃^{rot}(u, v)` (no outside witness!)
  have hc3_A0 : ∀ (u v : Fin n) (huA : isA u) (hvA : isA v), u.val ≠ 0 → v.val ≠ 0 → T.adj u v = true →
      tournamentC3Count T u v = tournamentC3Count (rotTournament (m + 2)) ⟨u.val, huA⟩ ⟨v.val, hvA⟩ := by
    intro u v huA hvA hu0 hv0 _
    have hzA_of : ∀ z : Fin n, T.adj v z = true ∧ T.adj z u = true → z.val < 2 * m + 5 := by
      intro z h
      by_cases hzA : z.val < 2 * m + 5
      · exact hzA
      · by_cases hzX : z.val < 4 * m + 8
        · have h2 := h.2; change (t3k2NoD m).adj z u = true at h2
          rw [t3k2NoD_adj_XA m (by omega) hzX huA] at h2; exact absurd (of_decide_eq_true h2) hu0
        · have h1 := h.1; change (t3k2NoD m).adj v z = true at h1
          rw [t3k2NoD_adj_AZ m hvA (by omega)] at h1; exact absurd (of_decide_eq_true h1) hv0
    unfold tournamentC3Count
    refine Finset.card_bij (fun z hz => ⟨z.val, hzA_of z (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      have hzA := hzA_of z h
      have h1 : (t3k2NoD m).adj v z = true := h.1
      have h2 : (t3k2NoD m).adj z u = true := h.2
      rw [t3k2NoD_adj_AA m hvA hzA] at h1
      rw [t3k2NoD_adj_AA m hzA huA] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro z1 _ z2 _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
    · intro b hb
      have h := (Finset.mem_filter.mp hb).2
      refine ⟨⟨b.val, by have := b.isLt; omega⟩, ?_, Fin.ext rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change (t3k2NoD m).adj v ⟨b.val, _⟩ = true; rw [t3k2NoD_adj_AA m hvA b.isLt]; exact h.1
      · change (t3k2NoD m).adj ⟨b.val, _⟩ u = true; rw [t3k2NoD_adj_AA m b.isLt huA]; exact h.2
  exact ⟨hc3_ge_k_other, hc3_XX, hc3_ZZ, hc3_X0, hc3_0Z, hc3_A0⟩

private lemma t3k2NoD_gate13_unifCob (m : ℕ) :
    let T := t3k2NoD m
    let k : ℕ := 2 * m + 3
    let n : ℕ := 6 * m + 11
    let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 2 / (3 * (k : ℝ)) else 0
    (∀ u v, 0 ≤ wUnif u v) ∧
    cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
      ((n * (n - 1) : ℕ) : ℝ) / 2 - ((m + 1 : ℕ) : ℝ) / (k : ℝ) ∧
    cyclicCoboundaryDualVal T wUnif (fun _ => 0) < ((n * (n - 1) : ℕ) : ℝ) / 2 := by
  intro T k n wUnif
  set t : ℕ := m + 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let is0 (v : Fin n) : Prop := v.val = 0
  let isA (v : Fin n) : Prop := v.val < 2 * m + 5
  let isX (v : Fin n) : Prop := 2 * m + 5 ≤ v.val ∧ v.val < 4 * m + 8
  let isZ (v : Fin n) : Prop := 4 * m + 8 ≤ v.val
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ n →
      (Finset.univ.filter fun u : Fin n => a ≤ u.val ∧ u.val < b).card = b - a := by
    intro a b hab hb
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2)
      (fun u1 _ u2 _ h => Fin.ext h) (fun x hx => ⟨⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩) |>.trans (Nat.card_Ico a b)
  have hTreg := t3k2NoD_isRegularTournament_and_B0_deficiency m
  have hlap_const : ∀ u v : Fin n, T.adj u v = true →
      cyclicCoboundaryLaplacian T wUnif u v = 2 * (tournamentC3Count T u v : ℝ) / (k : ℝ) := by
    intro u v huv
    unfold cyclicCoboundaryLaplacian
    rw [show wUnif u v = 2 / (3 * (k : ℝ)) by simp [wUnif, huv]]
    have h2 : (∑ z : Fin n, if T.adj v z = true ∧ T.adj z u = true then wUnif v z + wUnif z u else 0) =
        4 * (tournamentC3Count T u v : ℝ) / (3 * (k : ℝ)) := by
      simp only [tournamentC3Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : T.adj v z = true ∧ T.adj z u = true
      · simp only [hz, and_self, ↓reduceIte, wUnif]; ring
      · simp [hz]
    rw [h2]; ring
  have hcost : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wUnif u v else 0) =
      (((3 * m + 5) + 1 : ℕ) : ℝ) / (3 * (k : ℝ)) * (((n * (n - 1) : ℕ) : ℝ) / 2) := by
    have h1 := (regular_c3_matrix_doublyStochastic T hTreg.1 hTreg.2.1 (by omega)).1
    have hsum_c3 : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) =
        (((3 * m + 5) + 1 : ℕ) : ℝ) / 2 * (((n * (n - 1) : ℕ) : ℝ) / 2) := by
      have hper : ∀ u : Fin n, (∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) =
          (((3 * m + 5) * ((3 * m + 5) + 1) : ℕ) : ℝ) / 2 := fun u => by
        have heq : (∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) =
            ((∑ v ∈ T.outNbrs u, tournamentC3Count T u v : ℕ) : ℝ) := by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        have h2 : 2 * ((∑ v ∈ T.outNbrs u, tournamentC3Count T u v : ℕ) : ℝ) =
            (((3 * m + 5) * ((3 * m + 5) + 1) : ℕ) : ℝ) := by exact_mod_cast h1 u
        linarith
      simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnm1 : n * (n - 1) = 2 * (n * (3 * m + 5)) := by
        dsimp only [n]; rw [show 6 * m + 11 - 1 = 6 * m + 10 by omega]; ring
      have hnm1R : ((n * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) * ((3 * m + 5 : ℕ) : ℝ)) := by exact_mod_cast hnm1
      rw [hnm1R]; push_cast; ring
    have hfac : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) * wUnif u v else 0) =
        (2 / (3 * (k : ℝ))) * (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then (tournamentC3Count T u v : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by dsimp only [wUnif]; split_ifs <;> ring
    rw [hfac, hsum_c3]; ring
  obtain ⟨hc3_ge_k_other, hc3_XX, hc3_ZZ, hc3_X0, hc3_0Z, hc3_A0⟩ := t3k2NoD_c3_exact m
  -- Helper: sum of `(k - c₃(a, b))` over all arcs `(a, b)` of `rotTournament r0` (`r0 ≤ k`)!
  have hrot_slack : ∀ r0 : ℕ, r0 ≤ k →
      (∑ a : Fin (2 * r0 + 1), ∑ b : Fin (2 * r0 + 1),
        if (rotTournament r0).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament r0) a b : ℝ)) else 0) =
      ((2 * r0 + 1 : ℕ) : ℝ) * (((r0 : ℝ) * (k : ℝ)) - ((r0 * (r0 + 1) : ℕ) : ℝ) / 2) := by
    intro r0 _
    have h1 := (regular_c3_matrix_doublyStochastic (rotTournament r0) (rotTournament_isTournament r0)
      (rotTournament_doublyRegular r0))
    have hper : ∀ a : Fin (2 * r0 + 1),
        (∑ b : Fin (2 * r0 + 1), if (rotTournament r0).adj a b = true then
          ((k : ℝ) - (tournamentC3Count (rotTournament r0) a b : ℝ)) else 0) =
        (r0 : ℝ) * (k : ℝ) - ((r0 * (r0 + 1) : ℕ) : ℝ) / 2 := fun a => by
      have hsp : (∑ b : Fin (2 * r0 + 1), if (rotTournament r0).adj a b = true then
            ((k : ℝ) - (tournamentC3Count (rotTournament r0) a b : ℝ)) else 0) =
          (∑ b : Fin (2 * r0 + 1), if (rotTournament r0).adj a b = true then (k : ℝ) else 0) -
          (∑ b : Fin (2 * r0 + 1), if (rotTournament r0).adj a b = true then (tournamentC3Count (rotTournament r0) a b : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hsp]
      have hA : (∑ b : Fin (2 * r0 + 1), if (rotTournament r0).adj a b = true then (k : ℝ) else 0) = (r0 : ℝ) * (k : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((rotTournament r0).outNbrs a).card = r0 := (rotTournament_doublyRegular r0).1 a
        change (((rotTournament r0).outNbrs a).card : ℝ) * (k : ℝ) = _; rw [hcard]
      have hB : (∑ b : Fin (2 * r0 + 1), if (rotTournament r0).adj a b = true then (tournamentC3Count (rotTournament r0) a b : ℝ) else 0) =
          ((r0 * (r0 + 1) : ℕ) : ℝ) / 2 := by
        cases r0 with
        | zero => simp [rotTournament]
        | succ r0' =>
            have hc := (h1 (by omega)).1 a
            have heq : (∑ b : Fin (2 * (r0' + 1) + 1), if (rotTournament (r0' + 1)).adj a b = true then
                  (tournamentC3Count (rotTournament (r0' + 1)) a b : ℝ) else 0) =
                ((∑ b ∈ (rotTournament (r0' + 1)).outNbrs a, tournamentC3Count (rotTournament (r0' + 1)) a b : ℕ) : ℝ) := by
              rw [OrientedDigraph.outNbrs, Finset.sum_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
            have h2 : 2 * ((∑ b ∈ (rotTournament (r0' + 1)).outNbrs a, tournamentC3Count (rotTournament (r0' + 1)) a b : ℕ) : ℝ) =
                (((r0' + 1) * ((r0' + 1) + 1) : ℕ) : ℝ) := by exact_mod_cast hc
            linarith
      rw [hA, hB]
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Evaluate total slack `∑_{u→v} max(2 - 2 c₃(u,v) / k, 0) = 9 * (k^2 - 1) / 4`!
  have hslack_tot : (∑ u : Fin n, ∑ v : Fin n, if T.adj u v = true then
        max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wUnif u v) 0 else 0) =
      9 * ((k : ℝ) ^ 2 - 1) / 4 := by
    have hpt : ∀ u v : Fin n,
        (if T.adj u v = true then max (2 + (0 : ℝ) - 0 - cyclicCoboundaryLaplacian T wUnif u v) 0 else 0) =
        (2 / (k : ℝ)) * (
          (if isX u ∧ isX v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) +
          (if isZ u ∧ isZ v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) +
          (if isX u ∧ is0 v then ((k : ℝ) - (t : ℝ)) else 0) +
          (if is0 u ∧ isZ v then ((k : ℝ) - (t : ℝ)) else 0) +
          (if isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0 ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0)) := by
      intro u v
      by_cases huv : T.adj u v = true
      · rw [ite_eq_left huv, hlap_const u v huv]
        have hmax_fac : max (2 + (0 : ℝ) - 0 - 2 * (tournamentC3Count T u v : ℝ) / (k : ℝ)) 0 =
            (2 / (k : ℝ)) * max ((k : ℝ) - (tournamentC3Count T u v : ℝ)) 0 := by
          have harg : 2 + (0 : ℝ) - 0 - 2 * (tournamentC3Count T u v : ℝ) / (k : ℝ) =
              (2 / (k : ℝ)) * ((k : ℝ) - (tournamentC3Count T u v : ℝ)) := by field_simp [ne_of_gt hk_pos]; ring
          rw [harg, mul_max_of_nonneg _ _ (by positivity), mul_zero]
        rw [hmax_fac]; congr 1
        by_cases hXX : isX u ∧ isX v
        · have hc_le : tournamentC3Count T u v ≤ k := by
            rw [hc3_XX u v hXX.1 hXX.2 huv, rotTournament_c3_eq]
            · have := Nat.mod_lt ((v.val - (2 * m + 5)) + (2 * (m + 1) + 1) - (u.val - (2 * m + 5))) (by omega : 0 < 2 * (m + 1) + 1)
              dsimp only [k]; omega
            · have h1 : (t3k2NoD m).adj u v = true := huv
              rw [t3k2NoD_adj_XX m hXX.1.1 hXX.1.2 hXX.2.1 hXX.2.2] at h1; exact h1
          have hc_leR : (tournamentC3Count T u v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc_le
          rw [max_eq_left (by linarith)]
          rw [ite_eq_left ⟨hXX.1, hXX.2, huv⟩,
            ite_eq_right (fun h => by dsimp only [isX, isZ] at hXX h; omega),
            ite_eq_right (fun h => by dsimp only [isX, is0] at hXX h; omega),
            ite_eq_right (fun h => by dsimp only [isX, is0] at hXX h; omega),
            ite_eq_right (fun h => by dsimp only [isX, isA] at hXX h; omega)]; ring
        · by_cases hZZ : isZ u ∧ isZ v
          · have hc_le : tournamentC3Count T u v ≤ k := by
              rw [hc3_ZZ u v hZZ.1 hZZ.2 huv, rotTournament_c3_eq]
              · have := Nat.mod_lt ((v.val - (4 * m + 8)) + (2 * (m + 1) + 1) - (u.val - (4 * m + 8))) (by omega : 0 < 2 * (m + 1) + 1)
                dsimp only [k]; omega
              · have h1 : (t3k2NoD m).adj u v = true := huv
                rw [t3k2NoD_adj_ZZ m hZZ.1 hZZ.2] at h1; exact h1
            have hc_leR : (tournamentC3Count T u v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc_le
            rw [max_eq_left (by linarith)]
            rw [ite_eq_right (fun h => by dsimp only [isZ, isX] at hZZ h; omega),
              ite_eq_left ⟨hZZ.1, hZZ.2, huv⟩,
              ite_eq_right (fun h => by dsimp only [isZ, isX] at hZZ h; omega),
              ite_eq_right (fun h => by dsimp only [isZ, is0] at hZZ h; omega),
              ite_eq_right (fun h => by dsimp only [isZ, isA] at hZZ h; omega)]; ring
          · by_cases hX0 : isX u ∧ is0 v
            · rw [hc3_X0 u v hX0.1 hX0.2]
              have htk : (t : ℝ) ≤ (k : ℝ) := by dsimp only [t, k]; exact_mod_cast (show m + 2 ≤ 2 * m + 3 by omega)
              rw [max_eq_left (by linarith)]
              rw [ite_eq_right (fun h => by dsimp only [isX, is0] at hX0 h; omega),
                ite_eq_right (fun h => by dsimp only [isX, isZ] at hX0 h; omega),
                ite_eq_left hX0,
                ite_eq_right (fun h => by dsimp only [isX, is0] at hX0 h; omega),
                ite_eq_right (fun h => by dsimp only [isX, isA] at hX0 h; omega)]; ring
            · by_cases h0Z : is0 u ∧ isZ v
              · rw [hc3_0Z u v h0Z.1 h0Z.2]
                have htk : (t : ℝ) ≤ (k : ℝ) := by dsimp only [t, k]; exact_mod_cast (show m + 2 ≤ 2 * m + 3 by omega)
                rw [max_eq_left (by linarith)]
                rw [ite_eq_right (fun h => by dsimp only [is0, isX] at h0Z h; omega),
                  ite_eq_right (fun h => by dsimp only [is0, isZ] at h0Z h; omega),
                  ite_eq_right (fun h => by dsimp only [is0, isX] at h0Z h; omega),
                  ite_eq_left h0Z,
                  ite_eq_right (fun h => by dsimp only [isZ, isA] at h0Z h; omega)]; ring
              · by_cases hA0 : isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0
                · have hc_le : tournamentC3Count T u v ≤ k := by
                    rw [hc3_A0 u v hA0.1 hA0.2.1 hA0.2.2.1 hA0.2.2.2 huv, rotTournament_c3_eq]
                    · have h1 : (rotTournament (m + 2)).adj ⟨u.val, hA0.1⟩ ⟨v.val, hA0.2.1⟩ = true := by
                        have h' : (t3k2NoD m).adj u v = true := huv
                        rw [t3k2NoD_adj_AA m hA0.1 hA0.2.1] at h'; exact h'
                      simp only [rotTournament, decide_eq_true_eq] at h1
                      dsimp only [k]; omega
                    · have h' : (t3k2NoD m).adj u v = true := huv
                      rw [t3k2NoD_adj_AA m hA0.1 hA0.2.1] at h'; exact h'
                  have hc_leR : (tournamentC3Count T u v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc_le
                  rw [max_eq_left (by linarith)]
                  rw [ite_eq_right (fun h => by dsimp only [isA, isX] at hA0 h; omega),
                    ite_eq_right (fun h => by dsimp only [isA, isZ] at hA0 h; omega),
                    ite_eq_right (fun h => by dsimp only [isA, isX] at hA0 h; omega),
                    ite_eq_right (fun h => by dsimp only [isA, isZ] at hA0 h; omega),
                    ite_eq_left ⟨hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2, huv⟩]; ring
                · have hge := hc3_ge_k_other u v huv hXX hZZ hX0 h0Z hA0
                  have hgeR : (k : ℝ) ≤ (tournamentC3Count T u v : ℝ) := by exact_mod_cast hge
                  rw [max_eq_right (by linarith)]
                  have hne1 : ¬(isX u ∧ isX v ∧ T.adj u v = true) := fun h => hXX ⟨h.1, h.2.1⟩
                  have hne2 : ¬(isZ u ∧ isZ v ∧ T.adj u v = true) := fun h => hZZ ⟨h.1, h.2.1⟩
                  have hne5 : ¬(isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0 ∧ T.adj u v = true) := fun h => hA0 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
                  rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hX0, ite_eq_right h0Z, ite_eq_right hne5]; ring
      · rw [ite_eq_right huv]
        have hnotX0 : ¬(isX u ∧ is0 v) := fun ⟨h1, h2⟩ => huv (by
          dsimp only [isX, is0] at h1 h2
          change (t3k2NoD m).adj u v = true; rw [t3k2NoD_adj_XA m h1.1 h1.2 (by omega), h2]; rfl)
        have hnot0Z : ¬(is0 u ∧ isZ v) := fun ⟨h1, h2⟩ => huv (by
          dsimp only [is0, isZ] at h1 h2
          change (t3k2NoD m).adj u v = true; rw [t3k2NoD_adj_AZ m (by omega) h2, h1]; rfl)
        simp [huv, hnotX0, hnot0Z]
    simp_rw [hpt, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib]
    -- Compute each of the 5 sums:
    -- (a) `X → X` sum:
    have hS_XX : (∑ u : Fin n, ∑ v : Fin n, if isX u ∧ isX v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
        (k : ℝ) * (((m + 1 : ℕ) : ℝ) * (k : ℝ) - (((m + 1) * (m + 2) : ℕ) : ℝ) / 2) := by
      have hbij : (∑ u : Fin n, ∑ v : Fin n, if isX u ∧ isX v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
          ∑ a : Fin (2 * (m + 1) + 1), ∑ b : Fin (2 * (m + 1) + 1),
            if (rotTournament (m + 1)).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) a b : ℝ)) else 0 := by
        rw [show (∑ u : Fin n, ∑ v : Fin n, if isX u ∧ isX v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
            ∑ p : Fin n × Fin n, if isX p.1 ∧ isX p.2 ∧ T.adj p.1 p.2 = true then ((k : ℝ) - (tournamentC3Count T p.1 p.2 : ℝ)) else 0
            from (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
              if isX p.1 ∧ isX p.2 ∧ T.adj p.1 p.2 = true then ((k : ℝ) - (tournamentC3Count T p.1 p.2 : ℝ)) else 0)).symm,
          show (∑ a : Fin (2 * (m + 1) + 1), ∑ b : Fin (2 * (m + 1) + 1), if (rotTournament (m + 1)).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) a b : ℝ)) else 0) =
            ∑ q : Fin (2 * (m + 1) + 1) × Fin (2 * (m + 1) + 1), if (rotTournament (m + 1)).adj q.1 q.2 = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) q.1 q.2 : ℝ)) else 0
            from (Fintype.sum_prod_type (fun q : Fin (2 * (m + 1) + 1) × Fin (2 * (m + 1) + 1) =>
              if (rotTournament (m + 1)).adj q.1 q.2 = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) q.1 q.2 : ℝ)) else 0)).symm,
          ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun p hp => (⟨p.1.val - (2 * m + 5), by have := (Finset.mem_filter.mp hp).2.1; dsimp only [isX] at this; omega⟩,
                        ⟨p.2.val - (2 * m + 5), by have := (Finset.mem_filter.mp hp).2.2.1; dsimp only [isX] at this; omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, h1, h2, hadj⟩ := Finset.mem_filter.mp hp
          dsimp only [isX] at h1 h2
          have h' : (t3k2NoD m).adj p.1 p.2 = true := hadj
          rw [t3k2NoD_adj_XX m h1.1 h1.2 h2.1 h2.2] at h'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
          dsimp only [isX] at h1 h2
          have ha := congrArg (fun q => q.1.val) heq; have hb := congrArg (fun q => q.2.val) heq
          dsimp at ha hb; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro q hq
          have hadj := (Finset.mem_filter.mp hq).2
          let u : Fin n := ⟨q.1.val + (2 * m + 5), by have := q.1.isLt; omega⟩
          let v : Fin n := ⟨q.2.val + (2 * m + 5), by have := q.2.isLt; omega⟩
          have h1 : isX u := ⟨by dsimp [u]; omega, by have := q.1.isLt; dsimp [u]; omega⟩
          have h2 : isX v := ⟨by dsimp [v]; omega, by have := q.2.isLt; dsimp [v]; omega⟩
          have hs1 : (⟨u.val - (2 * m + 5), by dsimp [u]; omega⟩ : Fin (2 * m + 3)) = q.1 := Fin.ext (by dsimp [u]; omega)
          have hs2 : (⟨v.val - (2 * m + 5), by dsimp [v]; omega⟩ : Fin (2 * m + 3)) = q.2 := Fin.ext (by dsimp [v]; omega)
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩, Prod.ext hs1 hs2⟩
          change (t3k2NoD m).adj u v = true; rw [t3k2NoD_adj_XX m h1.1 h1.2 h2.1 h2.2]; simpa only [hs1, hs2] using hadj
        · intro p hp
          obtain ⟨_, h1, h2, hadj⟩ := Finset.mem_filter.mp hp
          rw [hc3_XX p.1 p.2 h1 h2 hadj]
      rw [hbij, hrot_slack (m + 1) (by dsimp only [k]; omega)]
      dsimp only [k]; push_cast; ring
    -- (b) `Z → Z` sum (identical to `X → X`!):
    have hS_ZZ : (∑ u : Fin n, ∑ v : Fin n, if isZ u ∧ isZ v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
        (k : ℝ) * (((m + 1 : ℕ) : ℝ) * (k : ℝ) - (((m + 1) * (m + 2) : ℕ) : ℝ) / 2) := by
      have hbij : (∑ u : Fin n, ∑ v : Fin n, if isZ u ∧ isZ v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
          ∑ a : Fin (2 * (m + 1) + 1), ∑ b : Fin (2 * (m + 1) + 1),
            if (rotTournament (m + 1)).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) a b : ℝ)) else 0 := by
        rw [show (∑ u : Fin n, ∑ v : Fin n, if isZ u ∧ isZ v ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
            ∑ p : Fin n × Fin n, if isZ p.1 ∧ isZ p.2 ∧ T.adj p.1 p.2 = true then ((k : ℝ) - (tournamentC3Count T p.1 p.2 : ℝ)) else 0
            from (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
              if isZ p.1 ∧ isZ p.2 ∧ T.adj p.1 p.2 = true then ((k : ℝ) - (tournamentC3Count T p.1 p.2 : ℝ)) else 0)).symm,
          show (∑ a : Fin (2 * (m + 1) + 1), ∑ b : Fin (2 * (m + 1) + 1), if (rotTournament (m + 1)).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) a b : ℝ)) else 0) =
            ∑ q : Fin (2 * (m + 1) + 1) × Fin (2 * (m + 1) + 1), if (rotTournament (m + 1)).adj q.1 q.2 = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) q.1 q.2 : ℝ)) else 0
            from (Fintype.sum_prod_type (fun q : Fin (2 * (m + 1) + 1) × Fin (2 * (m + 1) + 1) =>
              if (rotTournament (m + 1)).adj q.1 q.2 = true then ((k : ℝ) - (tournamentC3Count (rotTournament (m + 1)) q.1 q.2 : ℝ)) else 0)).symm,
          ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun p hp => (⟨p.1.val - (4 * m + 8), by have := p.1.isLt; have := (Finset.mem_filter.mp hp).2.1; dsimp only [isZ] at this; omega⟩,
                        ⟨p.2.val - (4 * m + 8), by have := p.2.isLt; have := (Finset.mem_filter.mp hp).2.2.1; dsimp only [isZ] at this; omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, h1, h2, hadj⟩ := Finset.mem_filter.mp hp
          dsimp only [isZ] at h1 h2
          have h' : (t3k2NoD m).adj p.1 p.2 = true := hadj
          rw [t3k2NoD_adj_ZZ m h1 h2] at h'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
          dsimp only [isZ] at h1 h2
          have ha := congrArg (fun q => q.1.val) heq; have hb := congrArg (fun q => q.2.val) heq
          dsimp at ha hb; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro q hq
          have hadj := (Finset.mem_filter.mp hq).2
          let u : Fin n := ⟨q.1.val + (4 * m + 8), by have := q.1.isLt; omega⟩
          let v : Fin n := ⟨q.2.val + (4 * m + 8), by have := q.2.isLt; omega⟩
          have h1 : isZ u := by dsimp only [isZ, u]; omega
          have h2 : isZ v := by dsimp only [isZ, v]; omega
          have hs1 : (⟨u.val - (4 * m + 8), by have := u.isLt; omega⟩ : Fin (2 * m + 3)) = q.1 := Fin.ext (by dsimp [u]; omega)
          have hs2 : (⟨v.val - (4 * m + 8), by have := v.isLt; omega⟩ : Fin (2 * m + 3)) = q.2 := Fin.ext (by dsimp [v]; omega)
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩, Prod.ext hs1 hs2⟩
          change (t3k2NoD m).adj u v = true; rw [t3k2NoD_adj_ZZ m h1 h2]; simpa only [hs1, hs2] using hadj
        · intro p hp
          obtain ⟨_, h1, h2, hadj⟩ := Finset.mem_filter.mp hp
          rw [hc3_ZZ p.1 p.2 h1 h2 hadj]
      rw [hbij, hrot_slack (m + 1) (by dsimp only [k]; omega)]
      dsimp only [k]; push_cast; ring
    -- (c) `X → 0` and (d) `0 → Z`: each equals `k * (k - t)`!
    have hS_X0 : (∑ u : Fin n, ∑ v : Fin n, if isX u ∧ is0 v then ((k : ℝ) - (t : ℝ)) else 0) = (k : ℝ) * ((k : ℝ) - (t : ℝ)) := by
      have h1 : ∀ u : Fin n, (∑ v : Fin n, if isX u ∧ is0 v then ((k : ℝ) - (t : ℝ)) else 0) =
          if 2 * m + 5 ≤ u.val ∧ u.val < 4 * m + 8 then ((k : ℝ) - (t : ℝ)) else 0 := fun u => by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
        · simp [isX, is0]
        · intro v _ hne
          have hvne : ¬(isX u ∧ is0 v) := fun h => hne (Fin.ext h.2)
          exact ite_eq_right hvne
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_Ico (2 * m + 5) (4 * m + 8) (by omega) (by omega)]
      congr 1; dsimp only [k]; exact_mod_cast (show 4 * m + 8 - (2 * m + 5) = 2 * m + 3 by omega)
    have hS_0Z : (∑ u : Fin n, ∑ v : Fin n, if is0 u ∧ isZ v then ((k : ℝ) - (t : ℝ)) else 0) = (k : ℝ) * ((k : ℝ) - (t : ℝ)) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · have h1 : (∑ v : Fin n, if is0 ⟨0, by omega⟩ ∧ isZ v then ((k : ℝ) - (t : ℝ)) else 0) =
            ∑ v : Fin n, if 4 * m + 8 ≤ v.val ∧ v.val < 6 * m + 11 then ((k : ℝ) - (t : ℝ)) else 0 :=
          Finset.sum_congr rfl fun v _ => by
            by_cases hv : 4 * m + 8 ≤ v.val
            · rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_left ⟨hv, v.isLt⟩]
            · rw [ite_eq_right (fun h => hv h.2), ite_eq_right (fun h => hv h.1)]
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_Ico (4 * m + 8) (6 * m + 11) (by omega) (by omega)]
        congr 1; dsimp only [k]; exact_mod_cast (show 6 * m + 11 - (4 * m + 8) = 2 * m + 3 by omega)
      · intro u _ hne
        exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hne (Fin.ext h.1))
      · intro h; exact absurd (Finset.mem_univ _) h
    -- (e) `A \ {0}` sum: total `rotTournament t` slack MINUS the `2` arcs incident to `0` of each step `1..t`,
    -- leaving `(2t + 1 - 2) = 2t - 1 = k` arcs of each step `1..t`, total `k * (t * k - t * (t + 1) / 2)`!
    have hS_A0 : (∑ u : Fin n, ∑ v : Fin n, if isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0 ∧ T.adj u v = true then
          ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
        (k : ℝ) * ((t : ℝ) * (k : ℝ) - ((t * (t + 1) : ℕ) : ℝ) / 2) := by
      have hbij : (∑ u : Fin n, ∑ v : Fin n, if isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0 ∧ T.adj u v = true then
            ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
          ∑ a : Fin (2 * t + 1), ∑ b : Fin (2 * t + 1),
            if a.val ≠ 0 ∧ b.val ≠ 0 ∧ (rotTournament t).adj a b = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0 := by
        rw [show (∑ u : Fin n, ∑ v : Fin n, if isA u ∧ isA v ∧ u.val ≠ 0 ∧ v.val ≠ 0 ∧ T.adj u v = true then ((k : ℝ) - (tournamentC3Count T u v : ℝ)) else 0) =
            ∑ p : Fin n × Fin n, if isA p.1 ∧ isA p.2 ∧ p.1.val ≠ 0 ∧ p.2.val ≠ 0 ∧ T.adj p.1 p.2 = true then ((k : ℝ) - (tournamentC3Count T p.1 p.2 : ℝ)) else 0
            from (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
              if isA p.1 ∧ isA p.2 ∧ p.1.val ≠ 0 ∧ p.2.val ≠ 0 ∧ T.adj p.1 p.2 = true then ((k : ℝ) - (tournamentC3Count T p.1 p.2 : ℝ)) else 0)).symm,
          show (∑ a : Fin (2 * t + 1), ∑ b : Fin (2 * t + 1), if a.val ≠ 0 ∧ b.val ≠ 0 ∧ (rotTournament t).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) =
            ∑ q : Fin (2 * t + 1) × Fin (2 * t + 1), if q.1.val ≠ 0 ∧ q.2.val ≠ 0 ∧ (rotTournament t).adj q.1 q.2 = true then ((k : ℝ) - (tournamentC3Count (rotTournament t) q.1 q.2 : ℝ)) else 0
            from (Fintype.sum_prod_type (fun q : Fin (2 * t + 1) × Fin (2 * t + 1) =>
              if q.1.val ≠ 0 ∧ q.2.val ≠ 0 ∧ (rotTournament t).adj q.1 q.2 = true then ((k : ℝ) - (tournamentC3Count (rotTournament t) q.1 q.2 : ℝ)) else 0)).symm,
          ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun p hp => (⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.2.val, (Finset.mem_filter.mp hp).2.2.1⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, h1, h2, h3, h4, hadj⟩ := Finset.mem_filter.mp hp
          have h' : (t3k2NoD m).adj p.1 p.2 = true := hadj
          rw [t3k2NoD_adj_AA m h1 h2] at h'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4, h'⟩
        · intro _ _ _ _ heq
          exact Prod.ext (Fin.ext (congrArg (fun q => q.1.val) heq)) (Fin.ext (congrArg (fun q => q.2.val) heq))
        · intro q hq
          obtain ⟨_, h3, h4, hadj⟩ := Finset.mem_filter.mp hq
          let u : Fin n := ⟨q.1.val, by have := q.1.isLt; dsimp only [t] at *; omega⟩
          let v : Fin n := ⟨q.2.val, by have := q.2.isLt; dsimp only [t] at *; omega⟩
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.isLt, q.2.isLt, h3, h4, ?_⟩, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
          change (t3k2NoD m).adj u v = true; rw [t3k2NoD_adj_AA m q.1.isLt q.2.isLt]; exact hadj
        · intro p hp
          obtain ⟨_, h1, h2, h3, h4, hadj⟩ := Finset.mem_filter.mp hp
          rw [hc3_A0 p.1 p.2 h1 h2 h3 h4 hadj]
      rw [hbij]
      -- Subtract the `a = 0` row (`t*k - t(t+1)/2`) and `b = 0` column (`t*k - t(t+1)/2`) from `hrot_slack t`!
      have htot := hrot_slack t (by dsimp only [t, k]; omega)
      have hrow0 : (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then
            ((k : ℝ) - (tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℝ)) else 0) =
          (t : ℝ) * (k : ℝ) - ((t * (t + 1) : ℕ) : ℝ) / 2 := by
        have hsp : (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℝ)) else 0) =
            (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then (k : ℝ) else 0) -
            (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then (tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        rw [hsp]
        have hA : (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then (k : ℝ) else 0) = (t : ℝ) * (k : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((rotTournament t).outNbrs ⟨0, by omega⟩).card = t := (rotTournament_doublyRegular t).1 ⟨0, by omega⟩
          change (((rotTournament t).outNbrs ⟨0, by omega⟩).card : ℝ) * (k : ℝ) = _; rw [hcard]
        have hB : (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then (tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℝ) else 0) =
            ((t * (t + 1) : ℕ) : ℝ) / 2 := by
          have hc := (regular_c3_matrix_doublyStochastic (rotTournament t) (rotTournament_isTournament t)
            (rotTournament_doublyRegular t) (by dsimp only [t]; omega)).1 ⟨0, by omega⟩
          have heq : (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then (tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℝ) else 0) =
              ((∑ b ∈ (rotTournament t).outNbrs ⟨0, by omega⟩, tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℕ) : ℝ) := by
            rw [OrientedDigraph.outNbrs, Finset.sum_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
          have h2 : 2 * ((∑ b ∈ (rotTournament t).outNbrs ⟨0, by omega⟩, tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℕ) : ℝ) =
              ((t * (t + 1) : ℕ) : ℝ) := by exact_mod_cast hc
          linarith
        rw [hA, hB]
      have hcol0 : (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then
            ((k : ℝ) - (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ)) else 0) =
          (t : ℝ) * (k : ℝ) - ((t * (t + 1) : ℕ) : ℝ) / 2 := by
        have hsp : (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ)) else 0) =
            (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then (k : ℝ) else 0) -
            (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        rw [hsp]
        have hA : (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then (k : ℝ) else 0) = (t : ℝ) * (k : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((rotTournament t).inNbrs ⟨0, by omega⟩).card = t := (rotTournament_doublyRegular t).2 ⟨0, by omega⟩
          change (((rotTournament t).inNbrs ⟨0, by omega⟩).card : ℝ) * (k : ℝ) = _; rw [hcard]
        have hB : (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ) else 0) =
            ((t * (t + 1) : ℕ) : ℝ) / 2 := by
          have hc := (regular_c3_matrix_doublyStochastic (rotTournament t) (rotTournament_isTournament t)
            (rotTournament_doublyRegular t) (by dsimp only [t]; omega)).2.1 ⟨0, by omega⟩
          have heq : (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ) else 0) =
              ((∑ a ∈ (rotTournament t).inNbrs ⟨0, by omega⟩, tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℕ) : ℝ) := by
            rw [OrientedDigraph.inNbrs, Finset.sum_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
          have h2 : 2 * ((∑ a ∈ (rotTournament t).inNbrs ⟨0, by omega⟩, tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℕ) : ℝ) =
              ((t * (t + 1) : ℕ) : ℝ) := by exact_mod_cast hc
          linarith
        rw [hA, hB]
      have hdecomp : (∑ a : Fin (2 * t + 1), ∑ b : Fin (2 * t + 1),
            if (rotTournament t).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) =
          (∑ a : Fin (2 * t + 1), ∑ b : Fin (2 * t + 1),
            if a.val ≠ 0 ∧ b.val ≠ 0 ∧ (rotTournament t).adj a b = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) +
          (∑ b : Fin (2 * t + 1), if (rotTournament t).adj ⟨0, by omega⟩ b = true then
            ((k : ℝ) - (tournamentC3Count (rotTournament t) ⟨0, by omega⟩ b : ℝ)) else 0) +
          (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then
            ((k : ℝ) - (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ)) else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * t + 1)))]
        have hsum_er : (∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * t + 1)), ∑ b : Fin (2 * t + 1),
              if (rotTournament t).adj a b = true then ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) =
            (∑ a : Fin (2 * t + 1), ∑ b : Fin (2 * t + 1),
              if a.val ≠ 0 ∧ b.val ≠ 0 ∧ (rotTournament t).adj a b = true then
                ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) +
            (∑ a : Fin (2 * t + 1), if (rotTournament t).adj a ⟨0, by omega⟩ = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ)) else 0) := by
          rw [← Finset.add_sum_erase Finset.univ (fun a : Fin (2 * t + 1) =>
            ∑ b : Fin (2 * t + 1), if a.val ≠ 0 ∧ b.val ≠ 0 ∧ (rotTournament t).adj a b = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) (Finset.mem_univ ⟨0, by omega⟩)]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add]
          rw [← Finset.add_sum_erase Finset.univ (fun a : Fin (2 * t + 1) =>
            if (rotTournament t).adj a ⟨0, by omega⟩ = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a ⟨0, by omega⟩ : ℝ)) else 0) (Finset.mem_univ ⟨0, by omega⟩)]
          simp only [(rotTournament t).irrefl, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * t + 1)))]
          rw [← Finset.add_sum_erase Finset.univ (fun b : Fin (2 * t + 1) =>
            if a.val ≠ 0 ∧ b.val ≠ 0 ∧ (rotTournament t).adj a b = true then
              ((k : ℝ) - (tournamentC3Count (rotTournament t) a b : ℝ)) else 0) (Finset.mem_univ ⟨0, by omega⟩)]
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, zero_add]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
          simp [ha0, hb0]
        rw [hsum_er]; ring
      rw [hrow0, hcol0] at hdecomp
      have h2t : ((2 * t + 1 : ℕ) : ℝ) - 2 = (k : ℝ) := by dsimp only [t, k]; push_cast; ring
      have hmul : ((2 * t + 1 : ℕ) : ℝ) * ((t : ℝ) * (k : ℝ) - ((t * (t + 1) : ℕ) : ℝ) / 2) =
          (k : ℝ) * ((t : ℝ) * (k : ℝ) - ((t * (t + 1) : ℕ) : ℝ) / 2) +
          2 * ((t : ℝ) * (k : ℝ) - ((t * (t + 1) : ℕ) : ℝ) / 2) := by
        rw [← h2t]; ring
      linarith
    rw [hS_XX, hS_ZZ, hS_X0, hS_0Z, hS_A0]
    dsimp only [k, t]
    have hkne : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkne]; push_cast; ring
  have hDualEq : cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
      ((n * (n - 1) : ℕ) : ℝ) / 2 - ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
    unfold cyclicCoboundaryDualVal
    rw [hcost, hslack_tot]
    have hnR : ((n * (n - 1) : ℕ) : ℝ) = ((6 * m + 11 : ℕ) : ℝ) * ((6 * m + 10 : ℕ) : ℝ) := by
      dsimp only [n]
      have hnat : (6 * m + 11) * (6 * m + 11 - 1) = (6 * m + 11) * (6 * m + 10) := by
        rw [show 6 * m + 11 - 1 = 6 * m + 10 by omega]
      exact_mod_cast hnat
    rw [hnR]
    dsimp only [k]
    have hkne : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkne]; push_cast; ring
  have hDualLt : cyclicCoboundaryDualVal T wUnif (fun _ => 0) < ((n * (n - 1) : ℕ) : ℝ) / 2 := by
    rw [hDualEq]
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
    linarith
  exact ⟨fun u v => by dsimp only [wUnif]; split_ifs <;> positivity, hDualEq, hDualLt⟩

/-- **Dual Unconditional All-`k` Closed-Form Closure of `T_{3k+2}^{noD}` — Gate 12 AND Gate 13 (`V72` Thm 5.2):**
    For EVERY `m : ℕ` (`k = 2m + 3` odd `≥ 3`, `t = m + 2`, `n = 3k + 2 = 6m + 11`), the
    regular `D_T`-killer `T := t3k2NoD m` unconditionally closes BOTH:
    1. **Gate 12 (Exact Closed-Form `G_T` FPM):** There exists a symmetric nonnegative fractional
       matching `y : ArcPair T → ArcPair T → ℝ` supported strictly on `pairwiseC3Adj T` with
       `∑ f, y e f = 1` identically on EVERY ONE of the `C(3k+2, 2)` arcs `e`!
       Consequently, every non-Eulerian `A` obeying `A u v + A v w ≤ 1` on `C₃` satisfies
       `∑_{u→v} A u v ≤ n (n - 1) / 4`.
    2. **Gate 13 (Exact Closed-Form Uniform Coboundary):** Setting constant
       `w ≡ 2 / (3 k)` (`θ ≡ 0`, a regular Birkhoff cochain!) attains the exact closed form
       `Obj_cob(w, 0) = C(3k + 2, 2) - (k - 1) / (2 k) < C(3k + 2, 2)`! -/
theorem t3k2NoD_dual_closedForm_GT_FPM_and_unifCob (m : ℕ) :
    let T := t3k2NoD m
    let k : ℕ := 2 * m + 3
    let n : ℕ := 6 * m + 11
    -- (1) Gate 12: exact `G_T` FPM (`deg_y(e) = 1` on EVERY arc) + non-Eulerian Gate 12 bound
    ((∃ y : ArcPair T → ArcPair T → ℝ,
      (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
      (∀ e, ∑ f : ArcPair T, y e f = 1)) ∧
     (∀ A : Fin n → Fin n → ℝ,
      (∀ u v w : Fin n, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
      ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤ ((n * (n - 1) : ℕ) : ℝ) / 4)) ∧
    -- (2) Gate 13: exact closed-form uniform coboundary `C(3k+2, 2) - (k - 1) / (2k) < C(3k+2, 2)`
    (let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 2 / (3 * (k : ℝ)) else 0
     (∀ u v, 0 ≤ wUnif u v) ∧
     cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
       ((n * (n - 1) : ℕ) : ℝ) / 2 - ((m + 1 : ℕ) : ℝ) / (k : ℝ) ∧
     cyclicCoboundaryDualVal T wUnif (fun _ => 0) < ((n * (n - 1) : ℕ) : ℝ) / 2) :=
  ⟨t3k2NoD_gate12_fpm m, t3k2NoD_gate13_unifCob m⟩

/-- **Minimal-Violator Unique-Neighbor Deficit, Exact Double-Coverage Core (`N₁(I^*) = ∅`),
    Disjointness `c₃`-Floor, & Strict Reverse Super-Hall (`V72` Thm 6.1):**
    Let `T` be any finite oriented digraph (in particular any tournament):
    1. **Weighted Unique-Neighbor Deficit:** Any inclusion-minimal maximizer `I*` of
       `b(I) - b(N_{G_T}(I))` over `IsIndepPairwiseC3 T I` obeys `b(N_priv(S)) < b(S)`
       for every nonempty `S ⊆ I*`.
    2. **Unweighted Exact Double-Coverage Core (`N₁(I*) = ∅`), Disjointness Cap (`2 ≤ deg_{I*}(f) ≤ c₃(f)`),
       & Strict Reverse Super-Hall:** Any inclusion-minimal maximizer `I*` of `|I| - |N_{G_T}(I)|`
       over `IsIndepPairwiseC3 T I` satisfies:
       - `∀ f ∈ N_{G_T}(I*), 2 ≤ |{e ∈ I* | e ~ f}|` (`N₁(I*) = ∅` identically!);
       - `∀ f ∈ N_{G_T}(I*), |{e ∈ I* | e ~ f}| ≤ c₃(f)` (forbidding every `c₃ = 1` arc from `N_{G_T}(I*)`!);
       - `∀ ∅ ≠ B ⊆ N_{G_T}(I*), |B| + 1 ≤ |{e ∈ I* | ∃ f ∈ B, e ~ f}|` (Strict Reverse Super-Hall!). -/
theorem minimal_violator_doubleCoverage_c3Floor_and_superHall {n : ℕ} (T : OrientedDigraph n) :
    let NG (I : Finset (ArcPair T)) : Finset (ArcPair T) :=
      Finset.univ.filter fun f => ∃ e ∈ I, pairwiseC3Adj T e f
    let Npriv (I S : Finset (ArcPair T)) : Finset (ArcPair T) :=
      (NG I).filter fun f => ∀ e ∈ I, pairwiseC3Adj T e f → e ∈ S
    -- (1) Weighted unique-neighbor deficit
    (∀ (b : ArcPair T → ℝ) (Istar : Finset (ArcPair T)),
      IsIndepPairwiseC3 T Istar →
      (∀ I : Finset (ArcPair T), IsIndepPairwiseC3 T I →
        (∑ e ∈ I, b e) - (∑ f ∈ NG I, b f) ≤ (∑ e ∈ Istar, b e) - (∑ f ∈ NG Istar, b f)) →
      (∀ I : Finset (ArcPair T), I ⊂ Istar →
        (∑ e ∈ I, b e) - (∑ f ∈ NG I, b f) < (∑ e ∈ Istar, b e) - (∑ f ∈ NG Istar, b f)) →
      ∀ S : Finset (ArcPair T), S.Nonempty → S ⊆ Istar →
        ∑ f ∈ Npriv Istar S, b f < ∑ e ∈ S, b e) ∧
    -- (2) Unweighted exact double-coverage core, `c₃`-disjointness cap, & strict reverse Super-Hall
    (∀ (Istar : Finset (ArcPair T)),
      IsIndepPairwiseC3 T Istar →
      (∀ I : Finset (ArcPair T), I ⊂ Istar →
        (I.card : ℤ) - ((NG I).card : ℤ) < (Istar.card : ℤ) - ((NG Istar).card : ℤ)) →
      (∀ f ∈ NG Istar, 2 ≤ (Istar.filter fun e => pairwiseC3Adj T e f).card) ∧
      (∀ f ∈ NG Istar, (Istar.filter fun e => pairwiseC3Adj T e f).card ≤ tournamentC3Count T f.1.1 f.1.2) ∧
      (∀ B : Finset (ArcPair T), B.Nonempty → B ⊆ NG Istar →
        B.card + 1 ≤ (Istar.filter fun e => ∃ f ∈ B, pairwiseC3Adj T e f).card)) := by
  intro NG Npriv
  have hpart_N : ∀ (I S : Finset (ArcPair T)), S ⊆ I →
      NG I = NG (I \ S) ∪ Npriv I S ∧ Disjoint (NG (I \ S)) (Npriv I S) := by
    intro I S hSI
    constructor
    · ext f; simp only [NG, Npriv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨e, heI, hef⟩
        by_cases hpriv : ∀ e' ∈ I, pairwiseC3Adj T e' f → e' ∈ S
        · exact Or.inr ⟨⟨e, heI, hef⟩, hpriv⟩
        · push Not at hpriv; obtain ⟨e', he'I, he'f, he'notS⟩ := hpriv
          exact Or.inl ⟨e', ⟨he'I, he'notS⟩, he'f⟩
      · rintro (⟨e, ⟨heI, _⟩, hef⟩ | ⟨hf, _⟩)
        · exact ⟨e, heI, hef⟩
        · exact hf
    · exact Finset.disjoint_left.mpr fun f h1 h2 => by
        obtain ⟨e, he, hef⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨heI, heNotS⟩ := Finset.mem_sdiff.mp he
        exact heNotS ((Finset.mem_filter.mp h2).2 e heI hef)
  constructor
  · intro b Istar _ _ hMin S hSne hSI
    let I' := Istar \ S
    have hss : I' ⊂ Istar := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
      obtain ⟨e, heS⟩ := hSne
      have heI : e ∈ Istar := hSI heS
      rw [← heq] at heI; exact (Finset.mem_sdiff.mp heI).2 heS
    have hlt := hMin I' hss
    have hsumI : ∑ e ∈ Istar, b e = (∑ e ∈ I', b e) + ∑ e ∈ S, b e := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSI]
    have ⟨hu, hd⟩ := hpart_N Istar S hSI
    have hsumN : ∑ f ∈ NG Istar, b f = (∑ f ∈ NG I', b f) + ∑ f ∈ Npriv Istar S, b f := by
      rw [hu, Finset.sum_union hd]
    linarith
  · intro Istar hIndep hMin
    have hpriv_lt : ∀ S : Finset (ArcPair T), S.Nonempty → S ⊆ Istar → (Npriv Istar S).card < S.card := by
      intro S hSne hSI
      let I' := Istar \ S
      have hss : I' ⊂ Istar := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
        obtain ⟨e, heS⟩ := hSne
        have heI : e ∈ Istar := hSI heS
        rw [← heq] at heI; exact (Finset.mem_sdiff.mp heI).2 heS
      have hlt := hMin I' hss
      have hcardI : Istar.card = I'.card + S.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSI]
      have ⟨hu, hd⟩ := hpart_N Istar S hSI
      have hcardN : (NG Istar).card = (NG I').card + (Npriv Istar S).card := by
        rw [hu, Finset.card_union_of_disjoint hd]
      omega
    -- (a) `N₁(I*) = ∅`: every `f ∈ NG Istar` has `deg_{I*}(f) ≥ 2`!
    have hDC : ∀ f ∈ NG Istar, 2 ≤ (Istar.filter fun e => pairwiseC3Adj T e f).card := by
      intro f hf
      obtain ⟨e0, he0I, he0f⟩ := (Finset.mem_filter.mp hf).2
      by_contra hlt; push Not at hlt
      have hdeg1 : (Istar.filter fun e => pairwiseC3Adj T e f).card = 1 := by
        have hpos : 0 < (Istar.filter fun e => pairwiseC3Adj T e f).card :=
          Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0I, he0f⟩⟩
        omega
      have hf_priv : f ∈ Npriv Istar {e0} := by
        refine Finset.mem_filter.mpr ⟨hf, fun e heI hef => Finset.mem_singleton.mpr ?_⟩
        have hsub : ({e0, e} : Finset (ArcPair T)) ⊆ Istar.filter fun e' => pairwiseC3Adj T e' f := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he0I, he0f⟩
          · exact Finset.mem_filter.mpr ⟨heI, hef⟩
        by_contra hne
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne), hdeg1] at this; omega
      have hlt1 := hpriv_lt {e0} (Finset.singleton_nonempty e0) (Finset.singleton_subset_iff.mpr he0I)
      have hpos : 1 ≤ (Npriv Istar {e0}).card := Finset.card_pos.mpr ⟨f, hf_priv⟩
      rw [Finset.card_singleton] at hlt1; omega
    -- (b) Exact Disjointness Cap: `deg_{I*}(f) = |A_f ⊔ B_f| ≤ c₃(f)`!
    have hCap : ∀ f ∈ NG Istar, (Istar.filter fun e => pairwiseC3Adj T e f).card ≤ tournamentC3Count T f.1.1 f.1.2 := by
      intro f _
      let Af : Finset (Fin n) := Finset.univ.filter fun z =>
        T.adj f.1.2 z = true ∧ T.adj z f.1.1 = true ∧ ∃ e ∈ Istar, e.1 = (z, f.1.1)
      let Bf : Finset (Fin n) := Finset.univ.filter fun z =>
        T.adj f.1.2 z = true ∧ T.adj z f.1.1 = true ∧ ∃ e ∈ Istar, e.1 = (f.1.2, z)
      have hdisj : Disjoint Af Bf := Finset.disjoint_left.mpr fun z hA hB => by
        obtain ⟨e1, he1, h1⟩ := (Finset.mem_filter.mp hA).2.2.2
        obtain ⟨e2, he2, h2⟩ := (Finset.mem_filter.mp hB).2.2.2
        -- `e2 = (f.1.2, z)` and `e1 = (z, f.1.1)` with `f.1.1 → f.1.2` gives `e2 ~ e1`, contradicting `I*` independent!
        exact hIndep e2 he2 e1 he1 (Or.inl ⟨by rw [h2, h1], by rw [h1, h2]; exact f.2⟩)
      have hsub : Af ∪ Bf ⊆ Finset.univ.filter fun z => T.adj f.1.2 z = true ∧ T.adj z f.1.1 = true := by
        intro z hz; rcases Finset.mem_union.mp hz with h | h
        · have hm := (Finset.mem_filter.mp h).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2.1⟩
        · have hm := (Finset.mem_filter.mp h).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2.1⟩
      -- Map `e ∈ Istar.filter (pairwiseC3Adj T · f)` injectively into `Af ∪ Bf`!
      have hcard_le : (Istar.filter fun e => pairwiseC3Adj T e f).card ≤ (Af ∪ Bf).card := by
        let S1 := (Istar.filter fun e => pairwiseC3Adj T e f).filter fun e => e.1.2 = f.1.1
        let S2 := (Istar.filter fun e => pairwiseC3Adj T e f).filter fun e => e.1.1 = f.1.2
        have hSsub : (Istar.filter fun e => pairwiseC3Adj T e f) ⊆ S1 ∪ S2 := fun e he => by
          obtain ⟨heI, hef⟩ := Finset.mem_filter.mp he
          rcases hef with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h1.symm⟩)
        have hS1_le : S1.card ≤ Af.card := by
          refine Finset.card_le_card_of_injOn (fun e => e.1.1) ?_ ?_
          · intro e he
            obtain ⟨heF, he2⟩ := Finset.mem_filter.mp he
            obtain ⟨heI, hef⟩ := Finset.mem_filter.mp heF
            have hfz : T.adj f.1.2 e.1.1 = true := by
              rcases hef with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exfalso; have he_adj := e.2; rw [← h1, he2] at he_adj
                rw [T.antisymm f.1.1 f.1.2 f.2] at he_adj; cases he_adj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz, he2 ▸ e.2, e, heI, Prod.ext rfl he2⟩
          · intro e1 he1 e2 he2 h
            exact Subtype.ext (Prod.ext h ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm))
        have hS2_le : S2.card ≤ Bf.card := by
          refine Finset.card_le_card_of_injOn (fun e => e.1.2) ?_ ?_
          · intro e he
            obtain ⟨heF, he1⟩ := Finset.mem_filter.mp he
            obtain ⟨heI, hef⟩ := Finset.mem_filter.mp heF
            have hzf : T.adj e.1.2 f.1.1 = true := by
              rcases hef with ⟨h2, _⟩ | ⟨_, h2⟩
              · exfalso; have := e.2; rw [he1, h2, T.antisymm f.1.1 f.1.2 f.2] at this; cases this
              · exact h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1 ▸ e.2, hzf, e, heI, Prod.ext he1 rfl⟩
          · intro e1 he1 e2 he2 h
            exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm) h)
        calc (Istar.filter fun e => pairwiseC3Adj T e f).card
            ≤ (S1 ∪ S2).card := Finset.card_le_card hSsub
          _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
          _ ≤ Af.card + Bf.card := Nat.add_le_add hS1_le hS2_le
          _ = (Af ∪ Bf).card := (Finset.card_union_of_disjoint hdisj).symm
      exact hcard_le.trans (Finset.card_le_card hsub)
    -- (c) Strict Reverse Super-Hall: `∀ ∅ ≠ B ⊆ NG Istar, |B| + 1 ≤ |N_{H*}(B)|`!
    have hSH : ∀ B : Finset (ArcPair T), B.Nonempty → B ⊆ NG Istar →
        B.card + 1 ≤ (Istar.filter fun e => ∃ f ∈ B, pairwiseC3Adj T e f).card := by
      intro B hBne hBsub
      let S := Istar.filter fun e => ∃ f ∈ B, pairwiseC3Adj T e f
      have hSne : S.Nonempty := by
        obtain ⟨f0, hf0B⟩ := hBne
        obtain ⟨e0, he0I, he0f0⟩ := (Finset.mem_filter.mp (hBsub hf0B)).2
        exact ⟨e0, Finset.mem_filter.mpr ⟨he0I, f0, hf0B, he0f0⟩⟩
      have hB_priv : B ⊆ Npriv Istar S := fun f hfB =>
        Finset.mem_filter.mpr ⟨hBsub hfB, fun e heI hef => Finset.mem_filter.mpr ⟨heI, f, hfB, hef⟩⟩
      have hlt := hpriv_lt S hSne (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hB_priv
      change B.card + 1 ≤ S.card
      omega
    exact ⟨hDC, hCap, hSH⟩

end DATG.Capstone
