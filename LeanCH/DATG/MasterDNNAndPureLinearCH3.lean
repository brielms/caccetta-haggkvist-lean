/-
  LeanCH/DATG/MasterDNNAndPureLinearCH3.lean
  Stage `§5.31` Modular Leaf Module #4 (Module 55) — All-`q` Blowup-Invariant
  `(MASTER-DNN)` Conic Engine, All-`d` Non-Eulerian `CH(4)` Irregular-Hub &
  Caro–Wei Multi-Hub Theory, AND Pure-Linear Blowup-Invariant `Conj MASTER-Q-4on3`
  & `SYM-QF3-HUB-ID` for Unrestricted `LiteralCH3` (`V80`, W16-S1, W16-S2, W16-S3):

  - **Part 1 — All-`q` Blowup-Invariant `(MASTER-DNN)` Conic Engine (`V80` Thms 2A–2C + W16-S2):**
    `IsPsdQuad`, `HasMasterDNNCert`, `HasMasterDNNCertOfRank`, `MasterDNNHolds`,
    `hasMasterDNNCertOfRank_implies_hasMasterDNNCert`,
    `masterDNN_implies_unifTwinQ_and_literalAllQCH`,
    `masterDNN_weakDuality_zeroMaskLaw_and_closedNbrCliques`,
    `masterDNN_lexicographicSubstitutionInvariance`,
    `fqWitnessDigraph`, `masterDNN_allQ_rank1_Fq_closure`,
    `rkRingDigraph`, `rankin_obtuseCone_and_unboundedRank_bound`,
    `masterQ_allQ_barePeel_and_nnGramBessel`,
    `masterQ_allQ_highGirth_pureLinear`,
    `masterDNN_portBridgeModuleGluing`.
  - **Part 2 — All-`d` Non-Eulerian `CH(4)` Irregular-Hub, `(N2-MAJ)`, & Caro–Wei Multi-Hub
               Theorems (`V80` Thms 3.2A–3.2B + W16-S1):**
    `unifTwin4_inTwinCancel_and_irregHub_arcDensity`,
    `qfree4_n2Maj_and_ttk_gap1_allR`,
    `qfree4_3Ball_2Path_overlapRigidity_and_fracBallExact`,
    `unifTwin4_caroWei_allOverlap_H2Indep`.
  - **Part 3 — Pure-Linear Blowup-Invariant `Conj MASTER-Q-4on3` & `SYM-QF3-HUB-ID` (W16-S3):**
    `HasMasterQ4on3Cert`, `MasterQ4on3Holds`, `masterQ4on3_implies_literalCH3`,
    `masterQ4on3_universal_floors_dropCost_and_four_allN_closures`,
    `symQF3Surplus`, `symQF3HubPhi`,
    `symQF3_irregHub_allTheta_and_fracHub_closures`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.TwinCompletedBHGAndRegularHubs

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — All-`q` Blowup-Invariant `(MASTER-DNN)` Conic Engine
    ========================================================================== -/

/-- Zero-spectral-import positive semidefinite quadratic-form predicate on `m × m` real matrices. -/
def IsPsdQuad {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  P.transpose = P ∧ ∀ w : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * P i j * w j

/-- **Primal `(MASTER-DNN)` Conic Certificate (`V80` Thm 2A, W16-S2):**
    A matrix pair `(Q, P)` with `Q ≥ 0`, row sums `Q 1 = c • 1`, `P ≽ 0` (`IsPsdQuad P`),
    satisfying the entrywise doubled symmetrized bound
    `(Q (I + q A))_{ij} + (Q (I + q A))_{ji} + P_{ij} ≤ Ω_q^{twin}_{ij} + Ω_q^{twin}_{ji}`. -/
def HasMasterDNNCert {m : ℕ} (H : OrientedDigraph m) (q : ℕ) (c : ℝ) : Prop :=
  ∃ Q P : Matrix (Fin m) (Fin m) ℝ,
    (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = c) ∧ IsPsdQuad P ∧
    ∀ i j : Fin m,
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i + P i j ≤
      omegaTwin H q i j + omegaTwin H q j i

/-- **Explicit Rank-`r` `(MASTER-DNN)` Certificate (`P = Zᵀ Z`):**
    Certifies `(MASTER-DNN)` at level `c` with PSD matrix `P_{ij} = ∑_{a : Fin r} Z a i * Z a j`
    of rank at most `r`. Setting `r = 0` recovers pure-linear `(MASTER-Q)`. -/
def HasMasterDNNCertOfRank {m : ℕ} (H : OrientedDigraph m) (q r : ℕ) (c : ℝ) : Prop :=
  ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (Z : Fin r → Fin m → ℝ),
    (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = c) ∧
    ∀ i j : Fin m,
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i +
      (∑ a : Fin r, Z a i * Z a j) ≤
      omegaTwin H q i j + omegaTwin H q j i

/-- **Universal All-`q` Conic `(MASTER-DNN)` Conjecture (`MasterDNNHolds q`):**
    Every finite `QFree(q)` oriented digraph `H` with `δ⁺(H) ≥ 1` admits a `(MASTER-DNN)`
    certificate at level `c = 1`. -/
def MasterDNNHolds (q : ℕ) : Prop :=
  ∀ (m : ℕ) (H : OrientedDigraph m), ¬H.hasDirectedCycleLe q →
    (∀ i : Fin m, (H.outNbrs i).Nonempty) → HasMasterDNNCert H q 1

private lemma gramMat_isPsdQuad {m r : ℕ} (Z : Fin r → Fin m → ℝ) :
    IsPsdQuad (Matrix.of fun i j : Fin m => ∑ a : Fin r, Z a i * Z a j) := by
  constructor
  · ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · intro w
    have hrew : ∑ i : Fin m, ∑ j : Fin m, w i * (∑ a : Fin r, Z a i * Z a j) * w j =
        ∑ a : Fin r, (∑ i : Fin m, w i * Z a i) ^ 2 := by
      have h1 : ∀ i j : Fin m,
          w i * (∑ a : Fin r, Z a i * Z a j) * w j =
          ∑ a : Fin r, (w i * Z a i) * (w j * Z a j) := fun i j => by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp_rw [h1]
      trans ∑ i : Fin m, ∑ a : Fin r, ∑ j : Fin m, (w i * Z a i) * (w j * Z a j)
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq, Finset.sum_mul_sum]
    simp only [Matrix.of_apply]
    rw [hrew]
    exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Any finite-rank `(MASTER-DNN)` certificate lifts immediately to `HasMasterDNNCert`. -/
theorem hasMasterDNNCertOfRank_implies_hasMasterDNNCert {m q r : ℕ} {H : OrientedDigraph m}
    {c : ℝ} (h : HasMasterDNNCertOfRank H q r c) : HasMasterDNNCert H q c := by
  obtain ⟨Q, Z, hQnn, hQrow, hdom⟩ := h
  exact ⟨Q, Matrix.of fun i j => ∑ a : Fin r, Z a i * Z a j, hQnn, hQrow, gramMat_isPsdQuad Z,
    fun i j => hdom i j⟩

private lemma qMul_one_add_qAdj_apply {m : ℕ} (H : OrientedDigraph m) (q : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + q • H.adjMat)) i j =
      Q i j + q * ∑ k : Fin m, Q i k * H.adjMat k j := by
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib]
  congr 1
  · simp [mul_ite]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma qMul_one_add_qAdj_quad {m : ℕ} (H : OrientedDigraph m) (q : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m,
      w i * (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + q • H.adjMat)) i j * w j =
    ∑ i : Fin m, ∑ k : Fin m, w i * Q i k * (w k + q * ∑ j ∈ H.outNbrs k, w j) := by
  have hrow : ∀ i : Fin m,
      ∑ j : Fin m, w i * (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + q • H.adjMat)) i j * w j =
      ∑ k : Fin m, w i * Q i k * (w k + q * ∑ j ∈ H.outNbrs k, w j) := fun i => by
    simp_rw [qMul_one_add_qAdj_apply]
    have hexp : ∀ j : Fin m,
        w i * (Q i j + q * ∑ k : Fin m, Q i k * H.adjMat k j) * w j =
        w i * Q i j * w j + ∑ k : Fin m, w i * Q i k * (q * (H.adjMat k j * w j)) := fun j => by
      rw [mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j k => w i * Q i k * (q * (H.adjMat k j * w j)))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hadj : ∑ j : Fin m, H.adjMat k j * w j = ∑ j ∈ H.outNbrs k, w j := by
      simp only [OrientedDigraph.outNbrs, OrientedDigraph.adjMat, Matrix.of_apply,
        Finset.sum_filter, ite_mul, one_mul, zero_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hadj]; ring
  exact Finset.sum_congr rfl fun i _ => hrow i

/-- **3-Line `(MASTER-DNN)` Pointwise Bridge & All-`q` Gate Bridge (`V80` Thm 2A):**
    1. Any `(MASTER-DNN)` certificate `HasMasterDNNCert H q c` yields the continuous quadratic
       domination `c * (∑ w_i) * c₀ ≤ wᵀ Ω_q^{twin}(H) w` for every `w ≥ 0` with `(I + q A) w ≥ c₀ 1`.
    2. **All-`q` Gate Bridge:** For EVERY `q ≥ 2`, `MasterDNNHolds q → UnifTwinQHolds q ∧ LiteralAllQCH q`! -/
theorem masterDNN_implies_unifTwinQ_and_literalAllQCH :
    (∀ {m q : ℕ} {H : OrientedDigraph m} {c : ℝ}, HasMasterDNNCert H q c →
      ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∀ c₀ : ℝ,
      (∀ i : Fin m, c₀ ≤ w i + (q : ℝ) * ∑ j ∈ H.outNbrs i, w j) →
      c * (∑ i : Fin m, w i) * c₀ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j) ∧
    (∀ q : ℕ, 2 ≤ q → MasterDNNHolds q → UnifTwinQHolds q ∧ LiteralAllQCH q) := by
  have hpt : ∀ {m q : ℕ} {H : OrientedDigraph m} {c : ℝ}, HasMasterDNNCert H q c →
      ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∀ c₀ : ℝ,
      (∀ i : Fin m, c₀ ≤ w i + (q : ℝ) * ∑ j ∈ H.outNbrs i, w j) →
      c * (∑ i : Fin m, w i) * c₀ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
    intro m q H c ⟨Q, P, hQnn, hQrow, hP, hdom⟩ w hw c₀ hc₀
    let M := Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)
    have hswapM : ∑ i : Fin m, ∑ j : Fin m, w i * M j i * w j =
        ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hswapO : ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q j i * w j =
        ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum_le :
        ∑ i : Fin m, ∑ j : Fin m, w i * (M i j + M j i + P i j) * w j ≤
        ∑ i : Fin m, ∑ j : Fin m, w i * (omegaTwin H q i j + omegaTwin H q j i) * w j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have hnn : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
        nlinarith [hdom i j]
    have hL : ∑ i : Fin m, ∑ j : Fin m, w i * (M i j + M j i + P i j) * w j =
        2 * (∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j) +
        (∑ i : Fin m, ∑ j : Fin m, w i * P i j * w j) := by
      have h1 : ∀ i j, w i * (M i j + M j i + P i j) * w j =
          (w i * M i j * w j + w i * M j i * w j) + w i * P i j * w j := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, hswapM]; ring
    have hR : ∑ i : Fin m, ∑ j : Fin m, w i * (omegaTwin H q i j + omegaTwin H q j i) * w j =
        2 * ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by
      have h1 : ∀ i j, w i * (omegaTwin H q i j + omegaTwin H q j i) * w j =
          w i * omegaTwin H q i j * w j + w i * omegaTwin H q j i * w j := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, hswapO]; ring
    have hPnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * P i j * w j := hP.2 w
    have hMleO : ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j ≤
        ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H q i j * w j := by linarith
    have hMlb : c * (∑ i : Fin m, w i) * c₀ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
      rw [show M = Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat) from rfl,
        qMul_one_add_qAdj_quad]
      calc c * (∑ i : Fin m, w i) * c₀
          = ∑ i : Fin m, ∑ k : Fin m, w i * Q i k * c₀ := by
            have h1 : ∀ i : Fin m, ∑ k : Fin m, w i * Q i k * c₀ = w i * c * c₀ := fun i => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hQrow i]
            simp_rw [h1]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ ≤ ∑ i : Fin m, ∑ k : Fin m, w i * Q i k * (w k + (q : ℝ) * ∑ j ∈ H.outNbrs k, w j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hc₀ k) (mul_nonneg (hw i) (hQnn i k))
    exact hMlb.trans hMleO
  refine ⟨hpt, fun q hq hDNN => ?_⟩
  have hunif : UnifTwinQHolds q := (unifTwinQ_iff_circUnifQ hq).mpr fun m H hHfree hHmin w hw_nn hw_sum c hc => by
    have h := hpt (hDNN m H hHfree hHmin) w hw_nn c hc
    rw [hw_sum, one_mul, one_mul] at h; exact h
  exact ⟨hunif, omegaTwin_unif_and_evenQ_cs_bridge.1 q hunif⟩

/-- **Exact `(MASTER-DNN)` Conic Weak Duality, `(ZERO-MASK-LAW)`, & Universal Closed-Neighborhood
    `Ω_q^{twin}`-Clique Law (`V80` Thm 2A + W16-S2 Thm 2.1A):**
    1. **Conic Weak Duality over `S_+^m ∩ ℝ_+^{m×m}`:** For ANY rank-`r` certificate `(Q, Z)` at
       level `c` and ANY doubly-nonnegative Gram matrix `X_{ij} = ∑_t U t i * U t j ≥ 0` with
       `y_i ≤ (X (I + q Aᵀ))_{ij}`, `c * ∑ y_i ≤ ⟨X, Ω_q^{twin}(H)⟩`!
    2. **(`ZERO-MASK-LAW`):** In ANY `(MASTER-DNN)` certificate `(Q, P)`, every missing pair
       `Ω_q^{twin}_{ij} = Ω_q^{twin}_{ji} = 0` obeys `P_{ij} ≤ 0`!
    3. **Universal Closed-Neighborhood `Ω_q^{twin}`-Clique Law:** For EVERY `q ≥ 2` and EVERY
       vertex `w`, BOTH `N^+[w] = {w} ∪ O(w)` and `N^-[w] = {w} ∪ I(w)` are 100% `Ω_q^{twin}`-cliques;
       and for `q ≥ 4`, the ENTIRE closed total neighborhood `N[w] = {w} ∪ O(w) ∪ I(w)` is a 100%
       `Ω_q^{twin}`-clique! -/
theorem masterDNN_weakDuality_zeroMaskLaw_and_closedNbrCliques {m q : ℕ} (H : OrientedDigraph m) :
    -- (1) Exact Conic Weak Duality over `DNN`
    (∀ {r s : ℕ} {c : ℝ}, HasMasterDNNCertOfRank H q r c →
      ∀ (U : Fin s → Fin m → ℝ) (y : Fin m → ℝ),
      let X : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∑ t : Fin s, U t i * U t j
      (∀ i j, 0 ≤ X i j) →
      (∀ i j, y i ≤ X i j + (q : ℝ) * ∑ k ∈ H.outNbrs j, X i k) →
      c * (∑ i : Fin m, y i) ≤ ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H q i j) ∧
    -- (2) `(ZERO-MASK-LAW)`
    (∀ {Q P : Matrix (Fin m) (Fin m) ℝ}, (∀ i j, 0 ≤ Q i j) →
      (∀ i j : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i + P i j ≤
        omegaTwin H q i j + omegaTwin H q j i) →
      ∀ i j : Fin m, omegaTwin H q i j = 0 → omegaTwin H q j i = 0 → P i j ≤ 0) ∧
    -- (3) Universal Closed-Neighborhood `Ω_q^{twin}`-Clique Law
    (2 ≤ q → ∀ w : Fin m,
      (∀ u ∈ insert w (H.outNbrs w), ∀ v ∈ insert w (H.outNbrs w), omegaTwin H q u v = 1) ∧
      (∀ u ∈ insert w (H.inNbrs w), ∀ v ∈ insert w (H.inNbrs w), omegaTwin H q u v = 1) ∧
      (4 ≤ q → ∀ u ∈ insert w (H.outNbrs w ∪ H.inNbrs w),
        ∀ v ∈ insert w (H.outNbrs w ∪ H.inNbrs w), omegaTwin H q u v = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Conic weak duality
    intro r s c ⟨Q, Z, hQnn, hQrow, hdom⟩ U y X hXnn hy
    have hXsym : ∀ i j : Fin m, X j i = X i j := fun i j => by
      dsimp only [X, Matrix.of_apply]; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    let M := Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)
    have hsum_le :
        ∑ i : Fin m, ∑ j : Fin m, X i j * (M i j + M j i + ∑ a : Fin r, Z a i * Z a j) ≤
        ∑ i : Fin m, ∑ j : Fin m, X i j * (omegaTwin H q i j + omegaTwin H q j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hdom i j) (hXnn i j)
    have hswapM : ∑ i : Fin m, ∑ j : Fin m, X i j * M j i =
        ∑ i : Fin m, ∑ j : Fin m, X i j * M i j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hXsym]
    have hswapO : ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H q j i =
        ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H q i j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hXsym]
    have hXP_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, X i j * (∑ a : Fin r, Z a i * Z a j) := by
      have hrew : ∑ i : Fin m, ∑ j : Fin m, X i j * (∑ a : Fin r, Z a i * Z a j) =
          ∑ t : Fin s, ∑ a : Fin r, (∑ i : Fin m, U t i * Z a i) ^ 2 := by
        have h1 : ∀ i j : Fin m, X i j * (∑ a : Fin r, Z a i * Z a j) =
            ∑ t : Fin s, ∑ a : Fin r, (U t i * Z a i) * (U t j * Z a j) := fun i j => by
          dsimp only [X, Matrix.of_apply]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [h1]
        trans ∑ i : Fin m, ∑ t : Fin s, ∑ j : Fin m, ∑ a : Fin r, (U t i * Z a i) * (U t j * Z a j)
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          trans ∑ i : Fin m, ∑ a : Fin r, ∑ j : Fin m, (U t i * Z a i) * (U t j * Z a j)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [sq, Finset.sum_mul_sum]
      rw [hrew]
      exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun a _ => sq_nonneg _
    have hXM_le : ∑ i : Fin m, ∑ j : Fin m, X i j * M i j ≤
        ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H q i j := by
      have hL : ∑ i : Fin m, ∑ j : Fin m, X i j * (M i j + M j i + ∑ a : Fin r, Z a i * Z a j) =
          2 * (∑ i : Fin m, ∑ j : Fin m, X i j * M i j) +
          (∑ i : Fin m, ∑ j : Fin m, X i j * (∑ a : Fin r, Z a i * Z a j)) := by
        have h1 : ∀ i j, X i j * (M i j + M j i + ∑ a : Fin r, Z a i * Z a j) =
            (X i j * M i j + X i j * M j i) + X i j * (∑ a : Fin r, Z a i * Z a j) := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, hswapM]; ring
      have hR : ∑ i : Fin m, ∑ j : Fin m, X i j * (omegaTwin H q i j + omegaTwin H q j i) =
          2 * (∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H q i j) := by
        have h1 : ∀ i j, X i j * (omegaTwin H q i j + omegaTwin H q j i) =
            X i j * omegaTwin H q i j + X i j * omegaTwin H q j i := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, hswapO]; ring
      linarith
    have hXM_lb : c * (∑ i : Fin m, y i) ≤ ∑ i : Fin m, ∑ j : Fin m, X i j * M i j := by
      have hrewM : ∀ i : Fin m, ∑ j : Fin m, X i j * M i j =
          ∑ k : Fin m, Q i k * (X i k + (q : ℝ) * ∑ j ∈ H.outNbrs k, X i j) := fun i => by
        dsimp only [M]
        simp_rw [qMul_one_add_qAdj_apply]
        have hexp : ∀ j : Fin m,
            X i j * (Q i j + (q : ℝ) * ∑ k : Fin m, Q i k * H.adjMat k j) =
            Q i j * X i j + ∑ k : Fin m, Q i k * ((q : ℝ) * (H.adjMat k j * X i j)) := fun j => by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun j k => Q i k * ((q : ℝ) * (H.adjMat k j * X i j)))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hadj : ∑ j : Fin m, H.adjMat k j * X i j = ∑ j ∈ H.outNbrs k, X i j := by
          simp only [OrientedDigraph.outNbrs, OrientedDigraph.adjMat, Matrix.of_apply,
            Finset.sum_filter, ite_mul, one_mul, zero_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hadj]; ring
      simp_rw [hrewM]
      calc c * (∑ i : Fin m, y i)
          = ∑ i : Fin m, ∑ k : Fin m, Q i k * y i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, hQrow i]
        _ ≤ ∑ i : Fin m, ∑ k : Fin m, Q i k * (X i k + (q : ℝ) * ∑ j ∈ H.outNbrs k, X i j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hy i k) (hQnn i k)
    exact hXM_lb.trans hXM_le
  · -- (2) `(ZERO-MASK-LAW)`
    intro Q P hQnn hdom i j h01 h02
    have hMnn : ∀ a b : Fin m, 0 ≤ (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) a b := fun a b => by
      rw [qMul_one_add_qAdj_apply]
      have h1 : 0 ≤ Q a b := hQnn a b
      have h2 : 0 ≤ ∑ k : Fin m, Q a k * H.adjMat k b := Finset.sum_nonneg fun k _ => by
        apply mul_nonneg (hQnn a k)
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> norm_num
      positivity
    linarith [hdom i j, hMnn i j, hMnn j i]
  · -- (3) Universal closed-neighborhood `Ω_q^{twin}`-cliques
    intro hq w
    have hcb1 : ∀ a b : Fin m, H.adj a b = true → H.cumBall ((q + 1) / 2) a b = true ∧ H.cumBall (q / 2) a b = true :=
      fun a b hab => ⟨(H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, b, hab, rfl⟩,
        (H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, b, hab, rfl⟩⟩
    have hcb2 : 4 ≤ q → ∀ a b c : Fin m, H.adj a b = true → H.adj b c = true →
        H.cumBall ((q + 1) / 2) a c = true ∧ H.cumBall (q / 2) a c = true := fun hq4 a b c hab hbc =>
      ⟨(H.cumBall_eq_true_iff _ _ _).mpr ⟨2, by omega, by omega, b, hab, c, hbc, rfl⟩,
       (H.cumBall_eq_true_iff _ _ _).mpr ⟨2, by omega, by omega, b, hab, c, hbc, rfl⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv
      simp only [Finset.mem_insert, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      dsimp only [omegaTwin, Matrix.of_apply]
      rcases hu with rfl | hwu <;> rcases hv with rfl | hwv
      · simp
      · rw [ite_eq_left (Or.inr (Or.inl (hcb1 u v hwv).1))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (hcb1 v u hwu).2)))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hwu, hwv⟩))))]
    · intro u hu v hv
      simp only [Finset.mem_insert, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      dsimp only [omegaTwin, Matrix.of_apply]
      rcases hu with rfl | huw <;> rcases hv with rfl | hvw
      · simp
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (hcb1 v u hvw).2)))]
      · rw [ite_eq_left (Or.inr (Or.inl (hcb1 u v huw).1))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, huw, hvw⟩))))]
    · intro hq4 u hu v hv
      simp only [Finset.mem_insert, Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      dsimp only [omegaTwin, Matrix.of_apply]
      rcases hu with rfl | hwu | huw <;> rcases hv with rfl | hwv | hvw
      · simp
      · rw [ite_eq_left (Or.inr (Or.inl (hcb1 u v hwv).1))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (hcb1 v u hvw).2)))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (hcb1 v u hwu).2)))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hwu, hwv⟩))))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (hcb2 hq4 v w u hvw hwu).2)))]
      · rw [ite_eq_left (Or.inr (Or.inl (hcb1 u v huw).1))]
      · rw [ite_eq_left (Or.inr (Or.inl (hcb2 hq4 u w v huw hwv).1))]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, huw, hvw⟩))))]

private def blockSigmaAdj {m : ℕ} (H : OrientedDigraph m) (s : Fin m → ℕ)
    (F : ∀ i : Fin m, OrientedDigraph (s i)) (u v : Σ i : Fin m, Fin (s i)) : Bool :=
  if h : u.1 = v.1 then (F u.1).adj u.2 (h.symm ▸ v.2) else H.adj u.1 v.1

private lemma blockBlowupDigraph_adj_symm {m : ℕ} (H : OrientedDigraph m) (s : Fin m → ℕ)
    (F : ∀ i : Fin m, OrientedDigraph (s i)) (a : Fin m) (x : Fin (s a))
    (w : Fin (Fintype.card (Σ i : Fin m, Fin (s i)))) :
    let e := (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm
    (blockBlowupDigraph H s F).adj (e.symm ⟨a, x⟩) w =
      if h : a = (e w).1 then (F a).adj x (h.symm ▸ (e w).2) else H.adj a (e w).1 := by
  intro e
  change blockSigmaAdj H s F (e (e.symm ⟨a, x⟩)) (e w) = blockSigmaAdj H s F ⟨a, x⟩ (e w)
  rw [Equiv.apply_symm_apply]

/-- **Universal Recursive Lexicographic Substitution Invariance (`V80` Thm 2C + W16-S2 Thm 2.2C):**
    For ANY `q ≥ 2`, base digraph `H` (`δ⁺(H) ≥ 1`), block sizes `s a ≥ 1`, arbitrary fiber
    digraphs `F a`, and ANY fiber probability vectors `p a ∈ Δ_{s a}` satisfying weighted `CH(q)`
    (`(I + q A(F a))ᵀ p a ≤ 1`):
    1. `HasMasterDNNCert H q c → HasMasterDNNCert (blockBlowupDigraph H s F) q c`;
    2. **Exact PSD-Rank Preservation:**
       `HasMasterDNNCertOfRank H q r c → HasMasterDNNCertOfRank (blockBlowupDigraph H s F) q r c`!
    3. **Automatic Corollaries:** Independent-set blowups (`F a` empty), acyclic/`TT` fibers (any
       sink vertex `y_0` of `F a`), and `C_{s a}^{1..k a}` circulant fibers (`q * k a + 1 ≤ s a`)! -/
theorem masterDNN_lexicographicSubstitutionInvariance {m q : ℕ} (hq : 2 ≤ q)
    (H : OrientedDigraph m) (hHmin : ∀ i : Fin m, (H.outNbrs i).Nonempty)
    (s : Fin m → ℕ) (hs : ∀ i : Fin m, 1 ≤ s i)
    (F : ∀ i : Fin m, OrientedDigraph (s i))
    (p : ∀ i : Fin m, Fin (s i) → ℝ)
    (hp_nn : ∀ i y, 0 ≤ p i y) (hp_sum : ∀ i, ∑ y : Fin (s i), p i y = 1)
    (hp_ch : ∀ i (y : Fin (s i)),
      p i y + (q : ℝ) * ∑ x : Fin (s i), p i x * (F i).adjMat x y ≤ 1) :
    let G := blockBlowupDigraph H s F
    (∀ {c : ℝ}, HasMasterDNNCert H q c → HasMasterDNNCert G q c) ∧
    (∀ {r : ℕ} {c : ℝ}, HasMasterDNNCertOfRank H q r c → HasMasterDNNCertOfRank G q r c) := by
  intro G
  let e := (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm
  let N := Fintype.card (Σ i : Fin m, Fin (s i))
  have hOm := (omegaTwin_blockBlowup_exact hq H hHmin s hs F).1
  have hQ_lift : ∀ (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      (∀ i j, 0 ≤ Q i j) → (∀ i, ∑ j : Fin m, Q i j = c) →
      let QG : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => Q (e u).1 (e v).1 * p (e v).1 (e v).2
      (∀ u v, 0 ≤ QG u v) ∧ (∀ u, ∑ v : Fin N, QG u v = c) ∧
      (∀ u w : Fin N,
        (QG * ((1 : Matrix (Fin N) (Fin N) ℝ) + (q : ℝ) • G.adjMat)) u w ≤
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) (e u).1 (e w).1) := by
    intro Q c hQnn hQrow QG
    refine ⟨fun u v => mul_nonneg (hQnn _ _) (hp_nn _ _), ?_, ?_⟩
    · intro u
      have hbij : ∑ v : Fin N, QG u v = ∑ x : Σ i : Fin m, Fin (s i), Q (e u).1 x.1 * p x.1 x.2 :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hbij, Fintype.sum_sigma]
      simp_rw [← Finset.mul_sum, hp_sum, mul_one, hQrow]
    · intro u w
      rw [qMul_one_add_qAdj_apply, qMul_one_add_qAdj_apply]
      have hbij : ∑ v : Fin N, QG u v * G.adjMat v w =
          ∑ x : Σ i : Fin m, Fin (s i),
            Q (e u).1 x.1 * p x.1 x.2 * G.adjMat (e.symm x) w :=
        Fintype.sum_equiv e _ _ fun v => by simp [QG]
      rw [hbij, Fintype.sum_sigma]
      have hterm : ∀ j : Fin m,
          ∑ y : Fin (s j), Q (e u).1 j * p j y * G.adjMat (e.symm ⟨j, y⟩) w =
          if j = (e w).1 then
            Q (e u).1 (e w).1 * ∑ y : Fin (s (e w).1), p (e w).1 y * (F (e w).1).adjMat y (e w).2
          else Q (e u).1 j * H.adjMat j (e w).1 := fun j => by
        by_cases hj : j = (e w).1
        · subst hj; rw [ite_eq_left rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hadj : G.adjMat (e.symm ⟨(e w).1, y⟩) w = (F (e w).1).adjMat y (e w).2 := by
            dsimp only [OrientedDigraph.adjMat, Matrix.of_apply, G]
            rw [blockBlowupDigraph_adj_symm H s F (e w).1 y w, dite_eq_left rfl]
          rw [hadj]; ring
        · rw [ite_eq_right hj]
          have hadj : ∀ y : Fin (s j), G.adjMat (e.symm ⟨j, y⟩) w = H.adjMat j (e w).1 := fun y => by
            dsimp only [OrientedDigraph.adjMat, Matrix.of_apply, G]
            rw [blockBlowupDigraph_adj_symm H s F j y w, dite_eq_right hj]
          simp_rw [hadj]
          have h1 : ∀ y : Fin (s j), Q (e u).1 j * p j y * H.adjMat j (e w).1 =
              p j y * (Q (e u).1 j * H.adjMat j (e w).1) := fun y => by ring
          simp_rw [h1, ← Finset.sum_mul, hp_sum, one_mul]
      simp_rw [hterm]
      have hsplit : ∑ j : Fin m, (if j = (e w).1 then
            Q (e u).1 (e w).1 * ∑ y : Fin (s (e w).1), p (e w).1 y * (F (e w).1).adjMat y (e w).2
          else Q (e u).1 j * H.adjMat j (e w).1) =
          Q (e u).1 (e w).1 * (∑ y : Fin (s (e w).1), p (e w).1 y * (F (e w).1).adjMat y (e w).2) +
          ∑ j : Fin m, Q (e u).1 j * H.adjMat j (e w).1 := by
        have hdiag0 : Q (e u).1 (e w).1 * H.adjMat (e w).1 (e w).1 = 0 := by
          simp [OrientedDigraph.adjMat, Matrix.of_apply, H.irrefl]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e w).1)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e w).1)]
        rw [ite_eq_left rfl, hdiag0, zero_add]
        congr 1
        exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
      rw [hsplit]
      have hch := hp_ch (e w).1 (e w).2
      have hQ0 : 0 ≤ Q (e u).1 (e w).1 := hQnn _ _
      dsimp only [QG, Matrix.of_apply]
      nlinarith
  constructor
  · intro c ⟨Q, P, hQnn, hQrow, hP, hdom⟩
    obtain ⟨hQGnn, hQGrow, hQGle⟩ := hQ_lift Q c hQnn hQrow
    refine ⟨Matrix.of fun u v => Q (e u).1 (e v).1 * p (e v).1 (e v).2,
      Matrix.of fun u v => P (e u).1 (e v).1, hQGnn, hQGrow, ?_, ?_⟩
    · constructor
      · ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]
        have := congr_fun (congr_fun hP.1 (e u).1) (e v).1
        simpa [Matrix.transpose_apply] using this
      · intro w
        let W : Fin m → ℝ := fun i => ∑ y : Fin (s i), w (e.symm ⟨i, y⟩)
        have hrew : ∑ u : Fin N, ∑ v : Fin N, w u * P (e u).1 (e v).1 * w v =
            ∑ i : Fin m, ∑ j : Fin m, W i * P i j * W j := by
          have h1 : ∀ u : Fin N, ∑ v : Fin N, w u * P (e u).1 (e v).1 * w v =
              ∑ j : Fin m, w u * P (e u).1 j * W j := fun u => by
            have hbij := Fintype.sum_equiv e (fun v => w u * P (e u).1 (e v).1 * w v)
              (fun x => w u * P (e u).1 x.1 * w (e.symm x)) (fun v => by simp)
            rw [hbij, Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [W]; rw [Finset.mul_sum]
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∀ j : Fin m, ∑ u : Fin N, w u * P (e u).1 j * W j =
              ∑ i : Fin m, W i * P i j * W j := fun j => by
            have hbij := Fintype.sum_equiv e (fun u => w u * P (e u).1 j * W j)
              (fun x => w (e.symm x) * P x.1 j * W j) (fun u => by simp)
            rw [hbij, Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [W]; rw [Finset.sum_mul, Finset.sum_mul]
          simp_rw [h2]; exact Finset.sum_comm
        simp only [Matrix.of_apply]
        rw [hrew]; exact hP.2 W
    · intro u w
      have h1 := hQGle u w
      have h2 := hQGle w u
      have h3 := hdom (e u).1 (e w).1
      rw [hOm u w, hOm w u]
      dsimp only [Matrix.of_apply]
      linarith
  · intro r c ⟨Q, Z, hQnn, hQrow, hdom⟩
    obtain ⟨hQGnn, hQGrow, hQGle⟩ := hQ_lift Q c hQnn hQrow
    refine ⟨Matrix.of fun u v => Q (e u).1 (e v).1 * p (e v).1 (e v).2,
      fun a u => Z a (e u).1, hQGnn, hQGrow, ?_⟩
    intro u w
    have h1 := hQGle u w
    have h2 := hQGle w u
    have h3 := hdom (e u).1 (e w).1
    rw [hOm u w, hOm w u]
    linarith

/-! ### Exact Symbolic All-`q` (`∀ q ≥ 3`) Rank-1 Closure of `F_q` (`W16-S2` Thm 2.1B) -/

/-- Minimal `(q + 1 + ⌈q/2⌉)`-vertex strongly connected `QFree(q)` `(MASTER-Q)`-floor witness `F_q`
    (`V80` Thm 1, `W16-S2` Thm 2.1B): directed cycle `0 → 1 → ... → m - 1 → 0` plus chords
    `(q + 1 + s) → 1` for `0 ≤ s < ⌈q/2⌉`. -/
def fqWitnessDigraph (q : ℕ) (hq : 3 ≤ q) : OrientedDigraph (q + 1 + (q + 1) / 2) where
  adj := fun i j =>
    decide ((i.val + 1) % (q + 1 + (q + 1) / 2) = j.val ∨ (q + 1 ≤ i.val ∧ j.val = 1))
  irrefl := fun i => by
    simp only [decide_eq_false_iff_not]; rintro (h1 | ⟨h2, h3⟩)
    · have hi := i.isLt
      by_cases h : i.val + 1 < q + 1 + (q + 1) / 2
      · rw [Nat.mod_eq_of_lt h] at h1; omega
      · have : i.val + 1 = q + 1 + (q + 1) / 2 := by omega
        rw [this, Nat.mod_self] at h1; omega
    · omega
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]
    have hi := i.isLt; have hj := j.isLt
    have hm : 6 ≤ q + 1 + (q + 1) / 2 := by omega
    have hmod : ∀ a : ℕ, a < q + 1 + (q + 1) / 2 →
        (a + 1) % (q + 1 + (q + 1) / 2) = if a + 1 = q + 1 + (q + 1) / 2 then 0 else a + 1 := fun a ha => by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod i.val hi] at hij; rw [hmod j.val hj]
    rcases hij with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩)
    · split_ifs at h1 h3 <;> omega
    · split_ifs at h1 <;> omega
    · split_ifs at h3 <;> omega
    · omega

/-- Unnormalized prefix-path vector `π^{(L)}_j` on `F_q` supported on `{0, ..., L - 1}`:
    `π^{(L)}_j = (1 - (-1/q)^(L - j)) / (q + 1)` for `j < L`, `0` otherwise. -/
private noncomputable def fqPiRaw (q L j : ℕ) : ℝ :=
  if j < L then (1 - (-(1 / (q : ℝ))) ^ (L - j)) / ((q : ℝ) + 1) else 0

private lemma fqPiRaw_nonneg {q : ℕ} (hq : 2 ≤ q) (L j : ℕ) : 0 ≤ fqPiRaw q L j := by
  dsimp only [fqPiRaw]; split_ifs with hj
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hpow : (-(1 / (q : ℝ))) ^ (L - j) ≤ 1 := by
      calc (-(1 / (q : ℝ))) ^ (L - j)
          ≤ |(-(1 / (q : ℝ))) ^ (L - j)| := le_abs_self _
        _ = (1 / (q : ℝ)) ^ (L - j) := by rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
        _ ≤ 1 ^ (L - j) := pow_le_pow_left₀ (by positivity) (div_le_one_of_le₀ hq1 (by positivity)) _
        _ = 1 := one_pow _
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

private lemma fqPiRaw_rec {q L j : ℕ} (hq : 2 ≤ q) (hj : j + 1 < L) :
    fqPiRaw q L (j + 1) + (q : ℝ) * fqPiRaw q L j = 1 := by
  have hj' : j < L := by omega
  simp only [fqPiRaw, hj, hj', ↓reduceIte]
  have hsub : L - j = (L - (j + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq0, hq1]; ring

private lemma fqPiRaw_last {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    (q : ℝ) * fqPiRaw q L (L - 1) = 1 := by
  have hlt : L - 1 < L := by omega
  simp only [fqPiRaw, hlt, ↓reduceIte]
  have hsub : L - (L - 1) = 1 := by omega
  rw [hsub, pow_one]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq0, hq1]; ring

private lemma fqPiRaw_sum {q L m : ℕ} (hq : 2 ≤ q) (hLm : L ≤ m) :
    ∑ j : Fin m, fqPiRaw q L j.val = ((L : ℝ) + fqPiRaw q L 0) / ((q : ℝ) + 1) := by
  have hsum_range : ∀ k : ℕ, ∑ j ∈ Finset.range k, fqPiRaw q k j =
      ((k : ℝ) + fqPiRaw q k 0) / ((q : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp [fqPiRaw]
    | succ k ih =>
        have hstep : ∀ j ∈ Finset.range (k + 1),
            fqPiRaw q (k + 1) j = if j = 0 then fqPiRaw q (k + 1) 0 else fqPiRaw q k (j - 1) := fun j hj => by
          by_cases h0 : j = 0
          · rw [ite_eq_left h0, h0]
          · rw [ite_eq_right h0]
            have hjlt := Finset.mem_range.mp hj
            have h1 : j < k + 1 := hjlt
            have h2 : j - 1 < k := by omega
            have h3 : k + 1 - j = k - (j - 1) := by omega
            simp only [fqPiRaw, h1, h2, h3, ↓reduceIte]
        rw [Finset.sum_range_succ']
        have htail : ∑ j ∈ Finset.range k, fqPiRaw q (k + 1) (j + 1) =
            ∑ j ∈ Finset.range k, fqPiRaw q k j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          simp only [fqPiRaw, show j + 1 < k + 1 by omega, hjlt, show k + 1 - (j + 1) = k - j by omega, ↓reduceIte]
        rw [htail, ih]
        have hrel : fqPiRaw q k 0 + (q : ℝ) * fqPiRaw q (k + 1) 0 = 1 := by
          have hk0 : fqPiRaw q k 0 = fqPiRaw q (k + 1) 1 := by
            by_cases hk : k = 0
            · subst hk; simp [fqPiRaw]
            · simp only [fqPiRaw, show 0 < k by omega, show 1 < k + 1 by omega,
                show k + 1 - 1 = k by omega, Nat.sub_zero, ↓reduceIte]
          rw [hk0]
          by_cases hk : k = 0
          · subst hk; simpa [fqPiRaw] using fqPiRaw_last hq (le_refl 1)
          · exact fqPiRaw_rec hq (by omega)
        have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hq1]; push_cast; linarith
  have hfin : ∑ j : Fin m, fqPiRaw q L j.val = ∑ j ∈ Finset.range L, fqPiRaw q L j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => fqPiRaw q L j) m]
    symm
    refine Finset.sum_subset (Finset.range_mono hLm) fun j _ hnot => ?_
    simp only [Finset.mem_range, not_lt] at hnot
    simp [fqPiRaw, not_lt.mpr hnot]
  rw [hfin, hsum_range L]

private lemma fqWitnessDigraph_qfree_and_props {q : ℕ} (hq : 3 ≤ q) :
    let m := q + 1 + (q + 1) / 2
    let H := fqWitnessDigraph q hq
    ¬H.hasDirectedCycleLe q ∧
    (∀ i : Fin m, (H.outNbrs i).Nonempty) ∧
    (∀ i j : Fin m, i.val = 0 ∨ q + 2 ≤ i.val → j.val = 0 ∨ q + 2 ≤ j.val → omegaTwin H q i j = 1) ∧
    (∀ i j : Fin m, 1 ≤ i.val → i.val ≤ q + 1 → 1 ≤ j.val → j.val ≤ q + 1 → omegaTwin H q i j = 1) ∧
    (∀ i j : Fin m, (i.val = 0 ∨ q + 2 ≤ i.val) → (1 ≤ j.val ∧ j.val ≤ q / 2 ∨ j.val = q + 1) →
      omegaTwin H q i j = 1 ∧ omegaTwin H q j i = 1) ∧
    (q % 2 = 1 → ∀ i j : Fin m, (i.val = 0 ∨ q + 2 ≤ i.val) → j.val = (q + 1) / 2 →
      omegaTwin H q i j = 1) := by
  intro m H
  have hm_ge : 6 ≤ m := by dsimp [m]; omega
  have hstep : ∀ a : ℕ, (ha : a < m) → H.adj ⟨a, ha⟩ ⟨(a + 1) % m, Nat.mod_lt _ (by omega)⟩ = true := fun a ha =>
    decide_eq_true (Or.inl rfl)
  have hchord : ∀ a : ℕ, (ha : a < m) → q + 1 ≤ a → H.adj ⟨a, ha⟩ ⟨1, by omega⟩ = true := fun a ha hqa =>
    decide_eq_true (Or.inr ⟨hqa, rfl⟩)
  -- Helper: cycle walk of length `t` along `a → a+1 → ... → a+t mod m`
  have hcycWalk : ∀ (t a : ℕ) (ha : a < m),
      H.hasWalk t ⟨a, ha⟩ ⟨(a + t) % m, Nat.mod_lt _ (by omega)⟩ := fun t => by
    induction t with
    | zero => intro a ha; simp [OrientedDigraph.hasWalk, Nat.mod_eq_of_lt ha]
    | succ t ih =>
        intro a ha
        have h1 := hstep a ha
        have h2 := ih ((a + 1) % m) (Nat.mod_lt _ (by omega))
        refine ⟨⟨(a + 1) % m, Nat.mod_lt _ (by omega)⟩, h1, ?_⟩
        convert h2 using 1
        exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show a + 1 + t = a + (t + 1) by omega])
  have hdist_le : ∀ (a b t : ℕ) (ha : a < m) (hb : b < m), 1 ≤ t → t ≤ m → (a + t) % m = b →
      H.hasWalk t ⟨a, ha⟩ ⟨b, hb⟩ := fun a b t ha hb _ _ hmod => by
    have h := hcycWalk t a ha
    have heq : (⟨(a + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨b, hb⟩ := Fin.ext hmod
    rw [heq] at h; exact h
  -- Helper: walk along `j → ... → q+1 → 1 → ... → i`
  have hshortWalk : ∀ (j i : Fin m), 1 ≤ i.val → i.val < j.val → j.val ≤ q + 1 →
      H.hasWalk (q + 1 + i.val - j.val) j i := fun j i hi1 hij hjq => by
    have hw1 : H.hasWalk (q + 1 - j.val) j ⟨q + 1, by omega⟩ := by
      have h := hcycWalk (q + 1 - j.val) j.val j.isLt
      have heq : (⟨(j.val + (q + 1 - j.val)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨q + 1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [show j.val + (q + 1 - j.val) = q + 1 by omega, Nat.mod_eq_of_lt (by omega)])
      rw [heq] at h; exact h
    have hw2 : H.hasWalk 1 ⟨q + 1, by omega⟩ ⟨1, by omega⟩ := ⟨⟨1, by omega⟩, hchord (q + 1) (by omega) le_rfl, rfl⟩
    have hw3 : H.hasWalk (i.val - 1) ⟨1, by omega⟩ i := by
      have h := hcycWalk (i.val - 1) 1 (by omega)
      have heq : (⟨(1 + (i.val - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
        Fin.ext (by dsimp only; rw [show 1 + (i.val - 1) = i.val by omega, Nat.mod_eq_of_lt i.isLt])
      rw [heq] at h; exact h
    have htot := H.hasWalk_trans (H.hasWalk_trans hw1 hw2) hw3
    have hlen : q + 1 - j.val + 1 + (i.val - 1) = q + 1 + i.val - j.val := by omega
    rw [hlen] at htot; exact htot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `¬H.hasDirectedCycleLe q`: every arc increases `val` by 1 mod m, EXCEPT chords `(≥ q+1) → 1`
    -- which reset `val` to `1`! Track walk: in `t ≤ q` steps, either never drops below `v.val` or drops once and can't return!
    rintro ⟨t, ht1, ht2, v, hw⟩
    -- Prove by induction on `k`: if `H.hasWalk k u w` with `1 ≤ k`, then either
    -- `(u.val + k) % m = w.val` (pure cycle walk, so `k ≥ m > q` if `u = w`), OR
    -- there is a chord step so `∃ r ≤ k, 1 ≤ r ∧ w.val = 1 + (k - r)` AND if `u = w` then `k ≥ q + 1`!
    -- Even simpler: lift `H.adj u w` to `ℤ`? No, just track `walkDist`:
    -- For ANY walk `u ⇝ w` of length `k`:
    -- Claim: `(w.val ≥ u.val + k) ∨ (w.val + (q + 1) ≤ u.val + k)`!
    -- CHECK THAT!!
    -- For cycle step `a → a + 1` (`a + 1 < m`): `w.val = u.val + 1` → preserves!
    -- For wrap step `m - 1 → 0`: `w.val = 0`, `u.val = m - 1`, `w.val + m = u.val + 1` and `m ≥ q + 1` → `w.val + (q + 1) ≤ u.val + 1`!!
    -- For chord step `a → 1` (`a ≥ q + 1`): `w.val = 1`, `u.val ≥ q + 1`, so `w.val + (q + 1) ≤ u.val + 1`!!
    -- WAIT A SECOND!! THAT INVARIANT IS A 5-LINE INDUCTION!!
    -- Check inductively: `H.hasWalk k u w → u.val + k ≤ w.val ∨ w.val + (q + 1) ≤ u.val + k`?
    -- Wait: if step 1 satisfies `z.val + (q + 1) ≤ u.val + 1` and step 2 has `z.val + k' ≤ w.val`,
    -- then `w.val` could be LARGER than `u.val + k`? Wait: `z.val ≤ u.val + 1 - (q + 1)` and `w.val ≤ z.val + k'` (every step increases val by AT MOST 1!!).
    -- YES!! EVERY ARC `a → b` HAS `b.val ≤ a.val + 1` AND `(b.val = a.val + 1 ∨ b.val + (q + 1) ≤ a.val + 1)`!!
    -- So by induction on `k`: `H.hasWalk k u w → w.val = u.val + k ∨ w.val + (q + 1) ≤ u.val + k`!!
    -- WAIT: CHECK THAT!!
    -- Base `k = 0`: `w = u`, so `w.val = u.val + 0`!
    -- Step `u → z ⇝ w` (length `1 + k`):
    --   Arc `u → z`: either `z.val = u.val + 1` OR `z.val + (q + 1) ≤ u.val + 1`!
    --   Walk `z ⇝ w`: either `w.val = z.val + k` OR `w.val + (q + 1) ≤ z.val + k`!
    --   In ALL 4 cases:
    --     (1) `z.val = u.val + 1` and `w.val = z.val + k` → `w.val = u.val + (k + 1)`!
    --     (2) `z.val = u.val + 1` and `w.val + (q + 1) ≤ z.val + k` → `w.val + (q + 1) ≤ u.val + (k + 1)`!
    --     (3) `z.val + (q + 1) ≤ u.val + 1` and `w.val = z.val + k` → `w.val + (q + 1) ≤ u.val + (k + 1)`!
    --     (4) `z.val + (q + 1) ≤ u.val + 1` and `w.val + (q + 1) ≤ z.val + k` → `w.val + (q + 1) ≤ u.val + (k + 1)`!
    -- THEN for `u = w = v` and `1 ≤ t ≤ q`:
    --   `v.val = v.val + t` (impossible since `t ≥ 1`!) OR `v.val + (q + 1) ≤ v.val + t` (impossible since `t ≤ q`!)!!
    -- OH MY GOD THAT PROOF IS LITERALLY 10 LINES LONG!!
    have harc : ∀ a b : Fin m, H.adj a b = true → b.val = a.val + 1 ∨ b.val + (q + 1) ≤ a.val + 1 := by
      intro a b hab
      rcases decide_eq_true_eq.mp hab with h1 | ⟨h1, h2⟩
      · by_cases hlt : a.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h1; exact Or.inl h1.symm
        · have heq : a.val + 1 = m := by have := a.isLt; omega
          rw [heq, Nat.mod_self] at h1; right; omega
      · right; omega
    have hwalk : ∀ (k : ℕ) (a b : Fin m), H.hasWalk k a b →
        b.val = a.val + k ∨ b.val + (q + 1) ≤ a.val + k := fun k => by
      induction k with
      | zero => intro a b h; change a = b at h; subst h; exact Or.inl rfl
      | succ k ih =>
          intro a b ⟨z, haz, hzb⟩
          rcases harc a z haz with h1 | h1 <;> rcases ih z b hzb with h2 | h2
          · left; omega
          · right; omega
          · right; omega
          · right; omega
    rcases hwalk t v v hw with h | h <;> omega
  · -- (2) `δ⁺(H) ≥ 1`
    intro i
    exact ⟨⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep i.val i.isLt⟩⟩
  · -- (3) `A = {0} ∪ [q+2..m-1]` is an out-twin clique (all point to `1`!)
    intro i j hi hj
    have hi1 : H.adj i ⟨1, by omega⟩ = true := by
      rcases hi with hi0 | hiq
      · exact decide_eq_true (Or.inl (by rw [hi0, Nat.mod_eq_of_lt (by omega)]))
      · exact hchord i.val i.isLt (by omega)
    have hj1 : H.adj j ⟨1, by omega⟩ = true := by
      rcases hj with hj0 | hjq
      · exact decide_eq_true (Or.inl (by rw [hj0, Nat.mod_eq_of_lt (by omega)]))
      · exact hchord j.val j.isLt (by omega)
    dsimp only [omegaTwin, Matrix.of_apply]
    exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by omega⟩, hi1, hj1⟩))))
  · -- (4) `K = [1..q+1]` is an `Ω_q^{twin}`-clique!
    intro i j hi1 hiq hj1 hjq
    dsimp only [omegaTwin, Matrix.of_apply]
    by_cases heq : i = j
    · exact ite_eq_left (Or.inl heq)
    · have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      by_cases hlt : i.val < j.val
      · by_cases hdist : j.val - i.val ≤ (q + 1) / 2
        · apply ite_eq_left; right; left
          refine (H.cumBall_eq_true_iff _ _ _).mpr ⟨j.val - i.val, by omega, hdist,
            hdist_le i.val j.val (j.val - i.val) i.isLt j.isLt (by omega) (by omega)
              (by rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt])⟩
        · apply ite_eq_left; right; right; left
          refine (H.cumBall_eq_true_iff _ _ _).mpr ⟨q + 1 + i.val - j.val, by omega, by omega,
            hshortWalk j i hi1 hlt hjq⟩
      · have hgt : j.val < i.val := by omega
        by_cases hdist : i.val - j.val ≤ q / 2
        · apply ite_eq_left; right; right; left
          refine (H.cumBall_eq_true_iff _ _ _).mpr ⟨i.val - j.val, by omega, hdist,
            hdist_le j.val i.val (i.val - j.val) j.isLt i.isLt (by omega) (by omega)
              (by rw [show j.val + (i.val - j.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt])⟩
        · apply ite_eq_left; right; left
          refine (H.cumBall_eq_true_iff _ _ _).mpr ⟨q + 1 + j.val - i.val, by omega, by omega,
            hshortWalk i j hj1 hgt hiq⟩
  · -- (5) `A × ([1..q/2] ∪ {q+1})` has `Ω = 1` in both directions!
    intro i j hi hj
    have hi1 : H.adj i ⟨1, by omega⟩ = true := by
      rcases hi with hi0 | hiq
      · exact decide_eq_true (Or.inl (by rw [hi0, Nat.mod_eq_of_lt (by omega)]))
      · exact hchord i.val i.isLt (by omega)
    rcases hj with ⟨hj1, hjl⟩ | hjq
    · -- `1 ≤ j ≤ q/2`: `i → 1 → ... → j` has length `j ≤ q/2`!
      have hw : H.hasWalk j.val i j := by
        have h2 := hcycWalk (j.val - 1) 1 (by omega)
        have heq : (⟨(1 + (j.val - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j :=
          Fin.ext (by dsimp only; rw [show 1 + (j.val - 1) = j.val by omega, Nat.mod_eq_of_lt j.isLt])
        rw [heq] at h2
        have htot : H.hasWalk (1 + (j.val - 1)) i j :=
          H.hasWalk_trans (⟨⟨1, by omega⟩, hi1, rfl⟩ : H.hasWalk 1 i ⟨1, by omega⟩) h2
        rw [show 1 + (j.val - 1) = j.val by omega] at htot; exact htot
      constructor <;> dsimp only [omegaTwin, Matrix.of_apply]
      · exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨j.val, hj1, by omega, hw⟩)))
      · exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨j.val, hj1, hjl, hw⟩))))
    · -- `j = q + 1`: BOTH `i` and `j` point to `1` (out-twin!)
      have hj1 : H.adj j ⟨1, by omega⟩ = true := hchord j.val j.isLt (by omega)
      constructor <;> dsimp only [omegaTwin, Matrix.of_apply]
      · exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by omega⟩, hi1, hj1⟩))))
      · exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by omega⟩, hj1, hi1⟩))))
  · -- (6) Odd `q`: `A × {r_hi}` has `omegaTwin i j = 1` (`dist(i, r_hi) = r_hi = (q+1)/2`)!
    intro _ i j hi hj
    have hi1 : H.adj i ⟨1, by omega⟩ = true := by
      rcases hi with hi0 | hiq
      · exact decide_eq_true (Or.inl (by rw [hi0, Nat.mod_eq_of_lt (by omega)]))
      · exact hchord i.val i.isLt (by omega)
    have hw : H.hasWalk j.val i j := by
      have h2 := hcycWalk (j.val - 1) 1 (by omega)
      have heq : (⟨(1 + (j.val - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j :=
        Fin.ext (by dsimp only; rw [show 1 + (j.val - 1) = j.val by omega, Nat.mod_eq_of_lt j.isLt])
      rw [heq] at h2
      have htot : H.hasWalk (1 + (j.val - 1)) i j :=
        H.hasWalk_trans (⟨⟨1, by omega⟩, hi1, rfl⟩ : H.hasWalk 1 i ⟨1, by omega⟩) h2
      rw [show 1 + (j.val - 1) = j.val by omega] at htot; exact htot
    dsimp only [omegaTwin, Matrix.of_apply]
    exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨j.val, by omega, by omega, hw⟩)))

private lemma fqPiRaw_mul_M {q L : ℕ} (hq : 3 ≤ q) (hL1 : 1 ≤ L) (hLq : L ≤ q + 1) :
    let m := q + 1 + (q + 1) / 2
    let H := fqWitnessDigraph q hq
    ∀ k : Fin m,
      fqPiRaw q L k.val + (q : ℝ) * ∑ j : Fin m, fqPiRaw q L j.val * H.adjMat j k =
      if k.val = 0 then fqPiRaw q L 0 else if k.val ≤ L then 1 else 0 := by
  intro m H k
  have hm : m = q + 1 + (q + 1) / 2 := rfl
  -- Note `fqPiRaw q L j = 0` for `j ≥ L` (so in particular for `j ≥ q + 1`, hence NO chord `j ≥ q+1 → 1` contributes,
  -- and NO wrap `m - 1 → 0` contributes!). The ONLY `j < L` with `H.adj j k = true` is `j + 1 = k`!
  have hsum : ∑ j : Fin m, fqPiRaw q L j.val * H.adjMat j k =
      if 1 ≤ k.val ∧ k.val ≤ L then fqPiRaw q L (k.val - 1) else 0 := by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ L
    · rw [ite_eq_left hk]
      let j0 : Fin m := ⟨k.val - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have hadj : H.adj j0 k = true :=
          decide_eq_true (Or.inl (by dsimp [j0]; rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]))
        simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj, j0]
      · intro j _ hne
        by_cases hjL : j.val < L
        · have hadj : H.adj j k = false := by
            simp only [H, fqWitnessDigraph, decide_eq_false_iff_not]; rintro (h1 | ⟨h1, _⟩)
            · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)] at h1
              exact hne (Fin.ext (by dsimp [j0]; omega))
            · omega
          simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj]
        · simp [fqPiRaw, hjL]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjL : j.val < L
      · have hadj : H.adj j k = false := by
          simp only [H, fqWitnessDigraph, decide_eq_false_iff_not]; rintro (h1 | ⟨h1, _⟩)
          · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)] at h1; omega
          · omega
        simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj]
      · simp [fqPiRaw, hjL]
  rw [hsum]
  by_cases hk0 : k.val = 0
  · simp [hk0]
  · rw [ite_eq_right hk0]
    by_cases hkL : k.val ≤ L
    · rw [ite_eq_left hkL, ite_eq_left ⟨by omega, hkL⟩]
      by_cases hkeq : k.val = L
      · rw [hkeq]; simp only [fqPiRaw, lt_irrefl, ↓reduceIte, zero_add]
        exact fqPiRaw_last (by omega) hL1
      · have hlt : (k.val - 1) + 1 < L := by omega
        have h := fqPiRaw_rec (by omega : 2 ≤ q) hlt
        rwa [show k.val - 1 + 1 = k.val by omega] at h
    · rw [ite_eq_right hkL, ite_eq_right (by omega : ¬(1 ≤ k.val ∧ k.val ≤ L))]
      simp [fqPiRaw, show ¬(k.val < L) by omega]

private lemma fq_even_h02_h22_ge10 (qr cf cl p0 pl t d x0 z0 z1 z2 eps : ℝ)
    (hqr10 : 10 ≤ qr) (hcf_pos : 0 < cf) (hcl_pos : 0 < cl)
    (hp0_lo : 1 / (qr + 1) ≤ p0) (hpl_pos : 0 < pl) (hp0cf_hi : p0 / cf ≤ 1 / (qr + 1))
    (hinv_cl_hi : 1 / cl ≤ 2 * (qr + 1) / qr)
    (heps_lo : 1 / ((qr + 1) * (qr + 2)) ≤ eps) (heps_hi : eps ≤ 1 / (qr + 1) ^ 2)
    (ht_hi : t ≤ (2 - 1 / (qr + 2) - 1 / (qr + 1)) / qr) (hplcl_hi : pl / cl ≤ 2 / qr)
    (hx0_nn : 0 ≤ x0) (hx0_hi : x0 ≤ 2 / qr) (hd_nn : 0 ≤ d)
    (hd_hi : d ≤ 39 / (10 * (qr + 1) ^ 2)) (hden_pos : 0 < 1 / cl - 1 / cf)
    (heps_eq : eps = 1 - 1 / cf) (hz1_eq : z1 = 1 / (2 * (qr + 1)))
    (hz2_eq : z2 = 19 / (10 * (qr + 1))) (hz0_eq : z0 = 1 - x0 / 2 - x0 ^ 2 / 4)
    (hd_eq : d = (2 * eps + 2 * z1 * z2) / (1 / cl - 1 / cf)) :
    (t + (1 - d) * (p0 / cf) + d * (pl / cl) - 2 * z0 * z2 ≤ 0) ∧
    (2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2) := by
  have hqr_pos : (0 : ℝ) < qr := by linarith only [hqr10]
  have hqr1_pos : (0 : ℝ) < qr + 1 := by linarith only [hqr10]
  have ht_hi' : t ≤ 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) := by
    refine ht_hi.trans ?_
    rw [show (2 - 1 / (qr + 2) - 1 / (qr + 1)) / qr = 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) by
      field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr10]).ne']; ring]
  have hz0_lo : 1 - 1 / qr - 1 / qr ^ 2 ≤ z0 := by
    rw [hz0_eq]
    have hsq : x0 ^ 2 ≤ (2 / qr) ^ 2 := by nlinarith only [hx0_nn, hx0_hi]
    have hid : (2 / qr) ^ 2 / 4 = 1 / qr ^ 2 := by ring
    have hdiv2 : (2 / qr) / 2 = 1 / qr := by ring
    linarith only [hx0_hi, hsq, hid, hdiv2]
  have hd_hi' : d ≤ 4 / (qr + 1) ^ 2 := by
    refine hd_hi.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqr10]
  have h02 : t + (1 - d) * (p0 / cf) + d * (pl / cl) - 2 * z0 * z2 ≤ 0 := by
    have h1 : (1 - d) * (p0 / cf) ≤ 1 / (qr + 1) := by
      calc (1 - d) * (p0 / cf) ≤ 1 * (1 / (qr + 1)) :=
            mul_le_mul (by linarith only [hd_nn]) hp0cf_hi (div_nonneg (by linarith only [hp0_lo, div_pos zero_lt_one hqr1_pos]) hcf_pos.le) zero_le_one
        _ = 1 / (qr + 1) := one_mul _
    have h2 : d * (pl / cl) ≤ (4 / (qr + 1) ^ 2) * (2 / qr) :=
      mul_le_mul hd_hi' hplcl_hi (div_nonneg hpl_pos.le hcl_pos.le) (by positivity)
    have h3 : 2 * (1 - 1 / qr - 1 / qr ^ 2) * z2 ≤ 2 * z0 * z2 := by
      have hz2_nn : 0 ≤ z2 := by rw [hz2_eq]; positivity
      nlinarith only [hz0_lo, hz2_nn]
    have hpoly : 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) + 1 / (qr + 1) +
        4 / (qr + 1) ^ 2 * (2 / qr) ≤ 2 * (1 - 1 / qr - 1 / qr ^ 2) * (19 / (10 * (qr + 1))) := by
      have hpos_m : 0 < 10 * qr ^ 2 * (qr + 1) ^ 2 * (qr + 2) := by positivity
      rw [← sub_nonneg]
      have hid : 2 * (1 - 1 / qr - 1 / qr ^ 2) * (19 / (10 * (qr + 1))) -
          (2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) + 1 / (qr + 1) + 4 / (qr + 1) ^ 2 * (2 / qr)) =
          (8 * qr ^ 4 - 14 * qr ^ 3 - 226 * qr ^ 2 - 360 * qr - 76) /
          (10 * qr ^ 2 * (qr + 1) ^ 2 * (qr + 2)) := by
        field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr10]).ne']; ring
      rw [hid]
      apply div_nonneg _ hpos_m.le
      set u := qr - 10
      have hu : 0 ≤ u := by linarith only [hqr10]
      have hqeq : qr = u + 10 := by dsimp [u]; ring
      rw [hqeq]
      have hexp : 8 * (u + 10) ^ 4 - 14 * (u + 10) ^ 3 - 226 * (u + 10) ^ 2 - 360 * (u + 10) - 76 =
          8 * u ^ 4 + 306 * u ^ 3 + 4154 * u ^ 2 + 22920 * u + 39724 := by ring
      rw [hexp]; positivity
    rw [hz2_eq] at h3 ⊢
    linarith only [ht_hi', h1, h2, h3, hpoly]
  have h22 : 2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2 := by
    have hden_hi : 1 / cl - 1 / cf ≤ (qr + 3) / qr := by
      have h1 : 1 / cf ≥ 1 - 1 / (qr + 1) ^ 2 := by linarith only [heps_hi, heps_eq]
      have h2 : 2 * (qr + 1) / qr - (1 - 1 / (qr + 1) ^ 2) ≤ (qr + 3) / qr := by
        rw [← sub_nonneg]
        have hid : (qr + 3) / qr - (2 * (qr + 1) / qr - (1 - 1 / (qr + 1) ^ 2)) =
            (qr ^ 2 + qr + 1) / (qr * (qr + 1) ^ 2) := by
          field_simp [hqr_pos.ne', hqr1_pos.ne']; ring
        rw [hid]; positivity
      linarith only [hinv_cl_hi, h1, h2]
    have hnum_d_lo : 39 / (10 * (qr + 1) * (qr + 2)) ≤ 2 * eps + 2 * z1 * z2 := by
      rw [hz1_eq, hz2_eq]
      have hzz : 2 * (1 / (2 * (qr + 1))) * (19 / (10 * (qr + 1))) = 19 / (10 * (qr + 1) ^ 2) := by
        field_simp [hqr1_pos.ne']
      rw [hzz]
      have h1 : 19 / (10 * (qr + 1) * (qr + 2)) ≤ 19 / (10 * (qr + 1) ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith only [hqr10]
      have h2 : 20 / (10 * (qr + 1) * (qr + 2)) ≤ 2 * eps := by
        have hid : 20 / (10 * (qr + 1) * (qr + 2)) = 2 * (1 / ((qr + 1) * (qr + 2))) := by
          field_simp [hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr10]).ne']; ring
        rw [hid]; linarith only [heps_lo]
      have hsum : 20 / (10 * (qr + 1) * (qr + 2)) + 19 / (10 * (qr + 1) * (qr + 2)) =
          39 / (10 * (qr + 1) * (qr + 2)) := by ring
      linarith only [h1, h2, hsum]
    have hd_lo : (39 * qr) / (10 * (qr + 1) * (qr + 2) * (qr + 3)) ≤ d := by
      rw [hd_eq]
      calc (39 * qr) / (10 * (qr + 1) * (qr + 2) * (qr + 3))
          = (39 / (10 * (qr + 1) * (qr + 2))) / ((qr + 3) / qr) := by
            field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr10]).ne',
              (show (0 : ℝ) < qr + 3 by linarith only [hqr10]).ne']
        _ ≤ (2 * eps + 2 * z1 * z2) / (1 / cl - 1 / cf) :=
            div_le_div₀ (le_trans (by positivity) hnum_d_lo) hnum_d_lo hden_pos hden_hi
    have hcf_inv_lo : 1 - 1 / (qr + 1) ^ 2 ≤ 1 / cf := by linarith only [heps_hi, heps_eq]
    have hdcf_lo : (39 * qr) / (10 * (qr + 1) * (qr + 2) * (qr + 3)) * (1 - 1 / (qr + 1) ^ 2) ≤ d / cf := by
      rw [show d / cf = d * (1 / cf) by ring]
      exact mul_le_mul hd_lo hcf_inv_lo (by
        have : 1 / (qr + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hqr10]
        linarith only [this]) hd_nn
    have hrew : 2 - 2 * (1 - d) / cf = 2 * eps + 2 * (d / cf) := by rw [heps_eq]; ring
    have hpoly : 2 * z2 ^ 2 ≤ 2 / ((qr + 1) * (qr + 2)) +
        2 * ((39 * qr) / (10 * (qr + 1) * (qr + 2) * (qr + 3)) * (1 - 1 / (qr + 1) ^ 2)) := by
      rw [hz2_eq, ← sub_nonneg]
      have hid : 2 / ((qr + 1) * (qr + 2)) +
          2 * ((39 * qr) / (10 * (qr + 1) * (qr + 2) * (qr + 3)) * (1 - 1 / (qr + 1) ^ 2)) -
          2 * (19 / (10 * (qr + 1))) ^ 2 =
          (258 * qr ^ 3 - 1772 * qr ^ 2 - 6542 * qr - 3732) /
          (100 * (qr + 1) ^ 3 * (qr + 2) * (qr + 3)) := by
        field_simp [hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr10]).ne',
          (show (0 : ℝ) < qr + 3 by linarith only [hqr10]).ne']; ring
      rw [hid]
      apply div_nonneg _ (by positivity)
      set u := qr - 10
      have hu : 0 ≤ u := by linarith only [hqr10]
      have hqeq : qr = u + 10 := by dsimp [u]; ring
      rw [hqeq]
      have hexp : 258 * (u + 10) ^ 3 - 1772 * (u + 10) ^ 2 - 6542 * (u + 10) - 3732 =
          258 * u ^ 3 + 5968 * u ^ 2 + 35418 * u + 11648 := by ring
      rw [hexp]; positivity
    have h2e : 2 / ((qr + 1) * (qr + 2)) = 2 * (1 / ((qr + 1) * (qr + 2))) := by ring
    linarith only [hrew, hpoly, hdcf_lo, heps_lo, h2e]
  exact ⟨h02, h22⟩

private lemma fq_even_block_ineqs (q : ℕ) (hq4 : 4 ≤ q) (heven : q % 2 = 0) :
    let qr : ℝ := (q : ℝ)
    let r : ℕ := q / 2
    let p0 : ℝ := fqPiRaw q (q + 1) 0
    let cf : ℝ := (qr + 1 + p0) / (qr + 1)
    let pl : ℝ := fqPiRaw q r 0
    let cl : ℝ := ((r : ℝ) + pl) / (qr + 1)
    let eps : ℝ := 1 - 1 / cf
    let z1 : ℝ := 1 / (2 * (qr + 1))
    let z2 : ℝ := 19 / (10 * (qr + 1))
    let t : ℝ := (2 - p0 / cf - 2 * z1) / qr
    let x0 : ℝ := (1 - t) * (pl / cl)
    let z0 : ℝ := 1 - x0 / 2 - x0 ^ 2 / 4
    let d : ℝ := (2 * eps + 2 * z1 * z2) / (1 / cl - 1 / cf)
    0 < cf ∧ 0 < cl ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
    -- Diagonal `(0,0)` & `(K,K)` & `(B,B)` & off-diagonals `(0,1)`, `(0,2)`, `(0,3)`, `(1,2)`
    2 * x0 + 2 * z0 ^ 2 ≤ 2 ∧
    (1 - t) / cl + p0 / cf + 2 * z0 * z1 ≤ 2 ∧
    t + (1 - d) * (p0 / cf) + d * (pl / cl) - 2 * z0 * z2 ≤ 0 ∧
    qr * t + p0 / cf + 2 * z0 * z1 ≤ 2 ∧
    2 / cf + 2 * z1 ^ 2 ≤ 2 ∧
    (1 - d) / cf + d / cl + 1 / cf - 2 * z1 * z2 ≤ 2 ∧
    2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2 := by
  intro qr r p0 cf pl cl eps z1 z2 t x0 z0 d
  have hqr_ge4 : (4 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq4
  have hqr_pos : (0 : ℝ) < qr := by linarith only [hqr_ge4]
  have hqr1_pos : (0 : ℝ) < qr + 1 := by linarith only [hqr_ge4]
  have hr_eq : (r : ℝ) = qr / 2 := by
    have : 2 * r = q := by dsimp [r]; omega
    have h2 : (2 : ℝ) * (r : ℝ) = qr := by dsimp only [qr]; exact_mod_cast this
    linarith only [h2]
  -- Elementary bounds on `p0`, `pl`, `cf`, `cl`
  have hp0_eq : p0 = (1 + (1 / qr) ^ (q + 1)) / (qr + 1) := by
    dsimp only [p0, fqPiRaw]; rw [ite_eq_left (by omega), Nat.sub_zero]
    have hodd : Odd (q + 1) := ⟨r, by omega⟩
    rw [Odd.neg_pow hodd]; ring
  have hp0_lo : 1 / (qr + 1) ≤ p0 := by
    rw [hp0_eq]
    have hnn : (0 : ℝ) ≤ (1 / qr) ^ (q + 1) := by positivity
    exact div_le_div_of_nonneg_right (by linarith only [hnn]) hqr1_pos.le
  have hp0_hi3 : p0 ≤ (1 + 1 / qr ^ 3) / (qr + 1) := by
    rw [hp0_eq]
    apply div_le_div_of_nonneg_right _ hqr1_pos.le
    have h1 : (1 / qr) ^ (q + 1) ≤ (1 / qr) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith only [hqr_ge4]) hqr_pos.le) (by omega)
    rw [div_pow, one_pow, div_pow, one_pow] at h1
    rw [div_pow, one_pow]; linarith only [h1]
  have hp0_hi : p0 ≤ (1 + 1 / qr ^ 2) / (qr + 1) := by
    refine hp0_hi3.trans (div_le_div_of_nonneg_right ?_ hqr1_pos.le)
    have h1 : 1 / qr ^ 3 ≤ 1 / qr ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqr_ge4]
    linarith only [h1]
  have hpl_abs : |(-(1 / qr)) ^ r| ≤ 1 / qr ^ 2 := by
    rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : (1 / qr) ^ r ≤ (1 / qr) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith only [hqr_ge4]) hqr_pos.le) (by omega)
    simpa [div_pow, one_pow] using h1
  have hpl_eq : pl = (1 - (-(1 / qr)) ^ r) / (qr + 1) := by
    dsimp only [pl, fqPiRaw]; rw [ite_eq_left (by omega), Nat.sub_zero]
  have hpl_lo : (1 - 1 / qr ^ 2) / (qr + 1) ≤ pl := by
    rw [hpl_eq]; exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hpl_abs).2]) hqr1_pos.le
  have hpl_hi : pl ≤ (1 + 1 / qr ^ 2) / (qr + 1) := by
    rw [hpl_eq]; exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hpl_abs).1]) hqr1_pos.le
  have hpl_pos : 0 < pl := lt_of_lt_of_le (div_pos (by
    have : 1 / qr ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith only [hqr_ge4]
    linarith only [this]) hqr1_pos) hpl_lo
  have hcf_pos : 0 < cf := by dsimp only [cf]; exact div_pos (by linarith only [hp0_lo, div_pos zero_lt_one hqr1_pos, hqr_ge4]) hqr1_pos
  have hcl_pos : 0 < cl := by dsimp only [cl]; exact div_pos (by linarith only [hr_eq, hpl_pos, hqr_ge4]) hqr1_pos
  -- Exact identities: `eps = (p0 / cf) / (qr + 1)` and `p0 / cf < 1 / (qr + 1)` and `1 / (qr + 2) ≤ p0 / cf`
  have heps_id : eps = (p0 / cf) / (qr + 1) := by
    have hnum_ne : qr + 1 + p0 ≠ 0 := by linarith only [hp0_lo, div_pos zero_lt_one hqr1_pos, hqr_ge4]
    dsimp only [eps, cf]; field_simp [hqr1_pos.ne', hnum_ne]; ring
  have hp0cf_hi : p0 / cf ≤ 1 / (qr + 1) := by
    rw [div_le_div_iff₀ hcf_pos hqr1_pos]; dsimp only [cf]
    rw [one_mul, le_div_iff₀ hqr1_pos]
    -- Directly: `p0 * (qr + 1)^2 ≤ qr + 1 + p0 ⇔ p0 * (qr^2 + 2*qr) ≤ qr + 1`
    have h2 : p0 * (qr ^ 2 + 2 * qr) ≤ qr + 1 := by
      have h3 : p0 * (qr ^ 2 + 2 * qr) ≤ (1 + 1 / qr ^ 3) / (qr + 1) * (qr ^ 2 + 2 * qr) :=
        mul_le_mul_of_nonneg_right hp0_hi3 (by positivity)
      have h4 : (1 + 1 / qr ^ 3) / (qr + 1) * (qr ^ 2 + 2 * qr) ≤ qr + 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hqr1_pos]
        have hq3_ne : qr ^ 3 ≠ 0 := by positivity
        have hid : (1 + 1 / qr ^ 3) * (qr ^ 2 + 2 * qr) = qr ^ 2 + 2 * qr + 1 / qr + 2 / qr ^ 2 := by
          field_simp [hqr_pos.ne']; ring
        have h1q : 1 / qr ≤ 1 / 4 := by rw [div_le_div_iff₀ hqr_pos (by norm_num)]; linarith only [hqr_ge4]
        have h2q2 : 2 / qr ^ 2 ≤ 2 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hqr_ge4]
        nlinarith only [hid, h1q, h2q2]
      linarith only [h3, h4]
    nlinarith only [h2]
  have hp0cf_lo : 1 / (qr + 2) ≤ p0 / cf := by
    rw [div_le_div_iff₀ (by linarith only [hqr_ge4] : (0 : ℝ) < qr + 2) hcf_pos]
    dsimp only [cf]; rw [one_mul, div_le_iff₀ hqr1_pos]
    have hmul : 1 ≤ p0 * (qr + 1) := by
      have := mul_le_mul_of_nonneg_right hp0_lo hqr1_pos.le
      rwa [div_mul_cancel₀ _ hqr1_pos.ne'] at this
    have hp0_le1 : p0 ≤ 1 := by
      have : (1 + 1 / qr ^ 2) / (qr + 1) ≤ 1 := by
        rw [div_le_one hqr1_pos]
        have : 1 / qr ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hqr_ge4]
        linarith only [this, hqr_ge4]
      linarith only [hp0_hi, this]
    nlinarith only [hmul, hp0_le1, hqr_ge4]
  have heps_lo : 1 / ((qr + 1) * (qr + 2)) ≤ eps := by
    rw [heps_id, mul_comm (qr + 1), ← div_div]
    exact div_le_div_of_nonneg_right hp0cf_lo hqr1_pos.le
  have heps_hi : eps ≤ 1 / (qr + 1) ^ 2 := by
    rw [heps_id, sq, ← div_div]; exact div_le_div_of_nonneg_right hp0cf_hi hqr1_pos.le
  have heps_pos : 0 < eps := lt_of_lt_of_le (by positivity) heps_lo
  -- Bounds on `t`
  have ht_lo : 2 / (qr + 1) ≤ t := by
    dsimp only [t, z1]
    rw [div_le_div_iff₀ hqr1_pos hqr_pos]
    have h2 : 2 * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
    rw [h2]
    have h3 : (2 - p0 / cf - 1 / (qr + 1)) * (qr + 1) ≥ 2 * qr := by
      have hid : (2 - 1 / (qr + 1) - 1 / (qr + 1)) * (qr + 1) = 2 * qr := by field_simp [hqr1_pos.ne']; ring
      nlinarith only [hid, hp0cf_hi, hqr1_pos]
    linarith only [h3]
  have ht_hi : t ≤ (2 - 1 / (qr + 2) - 1 / (qr + 1)) / qr := by
    dsimp only [t, z1]
    have h2 : 2 * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith only [hp0cf_lo]) hqr_pos.le
  have ht_le1 : t ≤ 1 := by
    refine ht_hi.trans ?_
    rw [div_le_one hqr_pos]
    have h1 : (0 : ℝ) ≤ 1 / (qr + 2) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (qr + 1) := by positivity
    linarith only [h1, h2, hqr_ge4]
  have ht_nn : 0 ≤ t := le_trans (by positivity) ht_lo
  -- Bounds on `cl`, `1/cl`, `pl/cl`
  have hcl_lo : (qr / 2) / (qr + 1) < cl := by
    dsimp only [cl]; rw [hr_eq]; exact div_lt_div_of_pos_right (by linarith only [hpl_pos]) hqr1_pos
  have hinv_cl_hi : 1 / cl ≤ 2 * (qr + 1) / qr := by
    rw [div_le_div_iff₀ hcl_pos hqr_pos, one_mul]
    have h1 : qr / (2 * (qr + 1)) ≤ cl := by
      have : qr / (2 * (qr + 1)) = (qr / 2) / (qr + 1) := (div_div qr 2 (qr + 1)).symm
      rw [this]; exact hcl_lo.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (qr + 1) by positivity)
    rw [mul_div_cancel₀ _ (show (2 : ℝ) * (qr + 1) ≠ 0 by positivity)] at h2
    linarith only [h2]
  have hpl_le_invq : pl ≤ 1 / qr := by
    refine hpl_hi.trans ?_
    rw [div_le_div_iff₀ hqr1_pos hqr_pos]
    have hid : (1 + 1 / qr ^ 2) * qr = qr + 1 / qr := by field_simp [hqr_pos.ne']
    rw [hid]; have h1q : 1 / qr ≤ 1 := by rw [div_le_one hqr_pos]; linarith only [hqr_ge4]
    linarith only [h1q]
  have hcl_hi : cl ≤ (qr / 2 + 1 / qr) / (qr + 1) := by
    dsimp only [cl]; rw [hr_eq]; exact div_le_div_of_nonneg_right (by linarith only [hpl_le_invq]) hqr1_pos.le
  have hinv_cl_lo : 2 ≤ 1 / cl := by
    rw [le_div_iff₀ hcl_pos]
    have h1 : 2 * ((qr / 2 + 1 / qr) / (qr + 1)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hqr1_pos]
      have hid : 2 * (qr / 2 + 1 / qr) = qr + 2 / qr := by ring
      rw [hid]; have h2q : 2 / qr ≤ 1 := by rw [div_le_one hqr_pos]; linarith only [hqr_ge4]
      linarith only [h2q]
    linarith only [h1, mul_le_mul_of_nonneg_left hcl_hi (show (0 : ℝ) ≤ 2 by norm_num)]
  have hinv_cf_le1 : 1 / cf ≤ 1 := by
    have : eps = 1 - 1 / cf := rfl
    linarith only [this, heps_pos]
  have hden_ge1 : 1 ≤ 1 / cl - 1 / cf := by linarith only [hinv_cl_lo, hinv_cf_le1]
  have hden_pos : 0 < 1 / cl - 1 / cf := by linarith only [hden_ge1]
  have hd_nn : 0 ≤ d := div_nonneg (by dsimp only [z1, z2]; positivity) hden_pos.le
  have hnum_d_hi : 2 * eps + 2 * z1 * z2 ≤ 39 / (10 * (qr + 1) ^ 2) := by
    dsimp only [z1, z2]
    have hzz : 2 * (1 / (2 * (qr + 1))) * (19 / (10 * (qr + 1))) = 19 / (10 * (qr + 1) ^ 2) := by
      field_simp [hqr1_pos.ne']
    rw [hzz]
    have h2e : 2 * eps ≤ 20 / (10 * (qr + 1) ^ 2) := by
      have hid : 20 / (10 * (qr + 1) ^ 2) = 2 * (1 / (qr + 1) ^ 2) := by field_simp [hqr1_pos.ne']; ring
      rw [hid]; linarith only [heps_hi]
    have hsum : 20 / (10 * (qr + 1) ^ 2) + 19 / (10 * (qr + 1) ^ 2) = 39 / (10 * (qr + 1) ^ 2) := by ring
    linarith only [h2e, hsum]
  have hd_hi : d ≤ 39 / (10 * (qr + 1) ^ 2) := by
    dsimp only [d]
    calc (2 * eps + 2 * z1 * z2) / (1 / cl - 1 / cf)
        ≤ (2 * eps + 2 * z1 * z2) / 1 := div_le_div_of_nonneg_left (by dsimp only [z1, z2]; positivity) zero_lt_one hden_ge1
      _ = 2 * eps + 2 * z1 * z2 := div_one _
      _ ≤ 39 / (10 * (qr + 1) ^ 2) := hnum_d_hi
  have hd_le1 : d ≤ 1 := by
    refine hd_hi.trans ?_
    rw [div_le_one (by positivity)]; nlinarith only [hqr_ge4]
  -- Bound `pl / cl ≤ 2 / qr`
  have hplcl_hi : pl / cl ≤ 2 / qr := by
    rw [div_le_div_iff₀ hcl_pos hqr_pos]
    dsimp only [cl]; rw [hr_eq, mul_div_assoc', le_div_iff₀ hqr1_pos]
    have h1 : pl * qr * (qr + 1) = (1 - (-(1 / qr)) ^ r) * qr := by
      rw [hpl_eq]; field_simp [hqr1_pos.ne']
    rw [h1]
    have h2 : (-(1 / qr)) ^ r ≥ -(1 / qr ^ 2) := (abs_le.mp hpl_abs).1
    have h3 : (1 - (-(1 / qr)) ^ r) * qr ≤ qr + 1 / qr := by
      have h3a : (1 - (-(1 / qr)) ^ r) * qr ≤ (1 + 1 / qr ^ 2) * qr :=
        mul_le_mul_of_nonneg_right (by linarith only [h2]) hqr_pos.le
      have h4 : (1 + 1 / qr ^ 2) * qr = qr + 1 / qr := by field_simp [hqr_pos.ne']
      linarith only [h3a, h4]
    have h4 : 1 / qr ≤ 2 * pl := by
      have hpl_ge : (1 - 1 / qr ^ 2) / (qr + 1) ≥ 1 / (2 * qr) := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) hqr1_pos]
        have hid : (1 - 1 / qr ^ 2) * (2 * qr) = 2 * qr - 2 / qr := by field_simp [hqr_pos.ne']
        rw [hid]; have h2q : 2 / qr ≤ 1 := by rw [div_le_one hqr_pos]; linarith only [hqr_ge4]
        linarith only [h2q, hqr_ge4]
      have hhalf : 2 * (1 / (2 * qr)) = 1 / qr := by field_simp [hqr_pos.ne']
      linarith only [hpl_ge, hpl_lo, hhalf]
    linarith only [h3, h4]
  have hx0_nn : 0 ≤ x0 := mul_nonneg (by linarith only [ht_le1]) (div_nonneg hpl_pos.le hcl_pos.le)
  have hx0_hi : x0 ≤ 2 / qr := by
    dsimp only [x0]
    calc (1 - t) * (pl / cl) ≤ 1 * (2 / qr) :=
          mul_le_mul (by linarith only [ht_nn]) hplcl_hi (div_nonneg hpl_pos.le hcl_pos.le) zero_le_one
      _ = 2 / qr := one_mul _
  have hx0_le45 : x0 ≤ 4 / 5 := by
    have : 2 / qr ≤ 4 / 5 := by rw [div_le_div_iff₀ hqr_pos (by norm_num)]; linarith only [hqr_ge4]
    linarith only [hx0_hi, this]
  have hz0_le1 : z0 ≤ 1 := by dsimp only [z0]; nlinarith only [hx0_nn]
  -- (A) Exact algebraic diagonal `(0, 0)`
  have hdiag00 : 2 * x0 + 2 * z0 ^ 2 ≤ 2 := by
    have hid : 2 - (2 * x0 + 2 * z0 ^ 2) = x0 ^ 2 / 2 * (1 - x0 - x0 ^ 2 / 4) := by dsimp only [z0]; ring
    have hfac : 0 ≤ 1 - x0 - x0 ^ 2 / 4 := by nlinarith only [hx0_nn, hx0_le45]
    have hprod : 0 ≤ x0 ^ 2 / 2 * (1 - x0 - x0 ^ 2 / 4) := mul_nonneg (by positivity) hfac
    linarith only [hid, hprod]
  -- (B) Exact algebraic `(0, 1)`
  have h01 : (1 - t) / cl + p0 / cf + 2 * z0 * z1 ≤ 2 := by
    have h1 : (1 - t) / cl ≤ (1 - 2 / (qr + 1)) * (2 * (qr + 1) / qr) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith only [ht_lo]) (by simpa [one_div] using hinv_cl_hi) (inv_nonneg.mpr hcl_pos.le) (by
        have : 2 / (qr + 1) ≤ 1 := by rw [div_le_one hqr1_pos]; linarith only [hqr_ge4]
        linarith only [this])
    have h2 : (1 - 2 / (qr + 1)) * (2 * (qr + 1) / qr) + 1 / (qr + 1) + 1 / (qr + 1) =
        2 - 2 / (qr * (qr + 1)) := by field_simp [hqr_pos.ne', hqr1_pos.ne']; ring
    have h3 : 2 * z0 * z1 ≤ 1 / (qr + 1) := by
      dsimp only [z1]
      have hid : 2 * (1 : ℝ) * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
      nlinarith only [hid, hz0_le1, show (0 : ℝ) ≤ 1 / (2 * (qr + 1)) by positivity]
    have h4 : (0 : ℝ) ≤ 2 / (qr * (qr + 1)) := by positivity
    linarith only [h1, h2, h3, h4, hp0cf_hi]
  -- (C) Exact algebraic `(0, 3)`
  have h03 : qr * t + p0 / cf + 2 * z0 * z1 ≤ 2 := by
    have hqt : qr * t = 2 - p0 / cf - 2 * z1 := by dsimp only [t]; field_simp [hqr_pos.ne']
    have h1 : 0 ≤ (1 - z0) * z1 := mul_nonneg (by linarith only [hz0_le1]) (by dsimp only [z1]; positivity)
    linarith only [hqt, h1]
  -- (D) Exact algebraic `(K, K)`
  have hKK : 2 / cf + 2 * z1 ^ 2 ≤ 2 := by
    have h1 : 2 - 2 / cf = 2 * eps := by dsimp only [eps]; ring
    have h2 : 2 * z1 ^ 2 = 1 / (2 * (qr + 1) ^ 2) := by dsimp only [z1]; field_simp [hqr1_pos.ne']
    have h3 : 1 / (2 * (qr + 1) ^ 2) ≤ 2 / ((qr + 1) * (qr + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqr_ge4]
    have h4 : 2 / ((qr + 1) * (qr + 2)) = 2 * (1 / ((qr + 1) * (qr + 2))) := by ring
    linarith only [h1, h2, h3, h4, heps_lo]
  -- (E) Exact equality `(1, 2)`
  have h12 : (1 - d) / cf + d / cl + 1 / cf - 2 * z1 * z2 ≤ 2 := by
    have heq : (1 - d) / cf + d / cl + 1 / cf - 2 * z1 * z2 = 2 := by
      have hd_eq : d * (1 / cl - 1 / cf) = 2 * eps + 2 * z1 * z2 := by
        dsimp only [d]; exact div_mul_cancel₀ _ hden_pos.ne'
      have hrew : (1 - d) / cf + d / cl + 1 / cf = 2 / cf + d * (1 / cl - 1 / cf) := by ring
      rw [hrew, hd_eq]; dsimp only [eps]; ring
    linarith only [heq]
  -- (F) Remaining two slacks `(0, 2)` and `(2, 2)`: split `q ≥ 10` (helper!) vs `q ∈ {4, 6, 8}` (`norm_num`!)
  have h02_22 :
      (t + (1 - d) * (p0 / cf) + d * (pl / cl) - 2 * z0 * z2 ≤ 0) ∧
      (2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2) := by
    by_cases hq10 : 10 ≤ q
    · have hqr10 : (10 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq10
      exact fq_even_h02_h22_ge10 qr cf cl p0 pl t d x0 z0 z1 z2 eps hqr10 hcf_pos hcl_pos
        hp0_lo hpl_pos hp0cf_hi hinv_cl_hi heps_lo heps_hi ht_hi hplcl_hi hx0_nn hx0_hi
        hd_nn hd_hi hden_pos rfl rfl rfl rfl rfl
    · -- Small even cases `q ∈ {4, 6, 8}`: exact `norm_num`!
      have hqcases : q = 4 ∨ q = 6 ∨ q = 8 := by omega
      rcases hqcases with rfl | rfl | rfl
      · dsimp only [t, d, x0, z0, z1, z2, eps, cf, cl, p0, pl, r, qr, fqPiRaw]; norm_num
      · dsimp only [t, d, x0, z0, z1, z2, eps, cf, cl, p0, pl, r, qr, fqPiRaw]; norm_num
      · dsimp only [t, d, x0, z0, z1, z2, eps, cf, cl, p0, pl, r, qr, fqPiRaw]; norm_num
  exact ⟨hcf_pos, hcl_pos, ht_nn, ht_le1, hd_nn, hd_le1, hdiag00, h01, h02_22.1, h03, hKK, h12, h02_22.2⟩

private lemma fq_odd_ge9_blocks_aux (qr cf cl ch p0 ph t sh sl d x0 z0 z1 z2 eps : ℝ)
    (hqr9 : 9 ≤ qr) (hcf_pos : 0 < cf) (hcl_pos : 0 < cl) (hch_pos : 0 < ch)
    (hp0_pos : 0 < p0) (hph_pos : 0 < ph)
    (hp0cf_hi : p0 / cf ≤ 1 / (qr + 1)) (hphch_hi : ph / ch ≤ 2 / qr)
    (heps_lo : 1 / ((qr + 1) * (qr + 2)) ≤ eps) (hinv_cf_lo : 1 - 1 / (qr + 1) ^ 2 ≤ 1 / cf)
    (ht_hi : t ≤ 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)))
    (hsl_le_cl : sl ≤ cl) (hx0_nn : 0 ≤ x0) (hx0_le45 : x0 ≤ 4 / 5)
    (hz0_le1 : z0 ≤ 1) (hz0_lo : 1 - 1 / (qr - 1) - 1 / (qr - 1) ^ 2 ≤ z0)
    (hden_pos : 0 < 1 / ch - 1 / cf) (hd_nn : 0 ≤ d)
    (hd_hi : d ≤ 32 / (7 * (qr + 1) ^ 2)) (hd_lo : (4 * qr) / ((qr + 1) ^ 2 * (qr + 2)) ≤ d)
    (heps_eq : eps = 1 - 1 / cf) (hz1_eq : z1 = 1 / (2 * (qr + 1))) (hz2_eq : z2 = 2 / (qr + 1))
    (ht_eq : t = (2 - p0 / cf - 2 * z1) / qr) (hsh_eq : sh = ch * (1 - p0 / cf - 2 * z1))
    (hz0_eq : z0 = 1 - x0 / 2 - x0 ^ 2 / 4) (hd_eq : d = (2 * eps + 2 * z1 * z2) / (1 / ch - 1 / cf)) :
    2 * x0 + 2 * z0 ^ 2 ≤ 2 ∧
    sl / cl + sh / ch + p0 / cf + 2 * z0 * z1 ≤ 2 ∧
    sh / ch + p0 / cf + 2 * z0 * z1 ≤ 1 ∧
    t + (1 - d) * (p0 / cf) + d * (ph / ch) - 2 * z0 * z2 ≤ 0 ∧
    qr * t + p0 / cf + 2 * z0 * z1 ≤ 2 ∧
    2 / cf + 2 * z1 ^ 2 ≤ 2 ∧
    (1 - d) / cf + d / ch + 1 / cf - 2 * z1 * z2 ≤ 2 ∧
    2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2 := by
  have hqr_pos : (0 : ℝ) < qr := by linarith only [hqr9]
  have hqr1_pos : (0 : ℝ) < qr + 1 := by linarith only [hqr9]
  have hdiag00 : 2 * x0 + 2 * z0 ^ 2 ≤ 2 := by
    have hid : 2 - (2 * x0 + 2 * z0 ^ 2) = x0 ^ 2 / 2 * (1 - x0 - x0 ^ 2 / 4) := by rw [hz0_eq]; ring
    have hfac : 0 ≤ 1 - x0 - x0 ^ 2 / 4 := by nlinarith only [hx0_nn, hx0_le45]
    have hprod : 0 ≤ x0 ^ 2 / 2 * (1 - x0 - x0 ^ 2 / 4) := mul_nonneg (by positivity) hfac
    linarith only [hid, hprod]
  have h02 : sh / ch + p0 / cf + 2 * z0 * z1 ≤ 1 := by
    have hsh_div : sh / ch = 1 - p0 / cf - 2 * z1 := by rw [hsh_eq]; exact mul_div_cancel_left₀ _ hch_pos.ne'
    rw [hsh_div]
    have h1 : 0 ≤ (1 - z0) * z1 := mul_nonneg (by linarith only [hz0_le1]) (by rw [hz1_eq]; positivity)
    linarith only [h1]
  have h01 : sl / cl + sh / ch + p0 / cf + 2 * z0 * z1 ≤ 2 := by
    have h1 : sl / cl ≤ 1 := (div_le_one hcl_pos).mpr hsl_le_cl
    linarith only [h1, h02]
  have h04 : qr * t + p0 / cf + 2 * z0 * z1 ≤ 2 := by
    have hqt : qr * t = 2 - p0 / cf - 2 * z1 := by rw [ht_eq]; field_simp [hqr_pos.ne']
    have h1 : 0 ≤ (1 - z0) * z1 := mul_nonneg (by linarith only [hz0_le1]) (by rw [hz1_eq]; positivity)
    linarith only [hqt, h1]
  have hKK : 2 / cf + 2 * z1 ^ 2 ≤ 2 := by
    have h1 : 2 - 2 / cf = 2 * eps := by rw [heps_eq]; ring
    have h2 : 2 * z1 ^ 2 = 1 / (2 * (qr + 1) ^ 2) := by rw [hz1_eq]; field_simp [hqr1_pos.ne']
    have h3 : 1 / (2 * (qr + 1) ^ 2) ≤ 2 / ((qr + 1) * (qr + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqr9]
    have h4 : 2 / ((qr + 1) * (qr + 2)) = 2 * (1 / ((qr + 1) * (qr + 2))) := by ring
    linarith only [h1, h2, h3, h4, heps_lo]
  have h13 : (1 - d) / cf + d / ch + 1 / cf - 2 * z1 * z2 ≤ 2 := by
    have heq : (1 - d) / cf + d / ch + 1 / cf - 2 * z1 * z2 = 2 := by
      have hd_m : d * (1 / ch - 1 / cf) = 2 * eps + 2 * z1 * z2 := by
        rw [hd_eq]; exact div_mul_cancel₀ _ hden_pos.ne'
      have hrew : (1 - d) / cf + d / ch + 1 / cf = 2 / cf + d * (1 / ch - 1 / cf) := by ring
      rw [hrew, hd_m, heps_eq]; ring
    linarith only [heq]
  have h03 : t + (1 - d) * (p0 / cf) + d * (ph / ch) - 2 * z0 * z2 ≤ 0 := by
    have h1 : (1 - d) * (p0 / cf) ≤ 1 / (qr + 1) := by
      calc (1 - d) * (p0 / cf) ≤ 1 * (1 / (qr + 1)) :=
            mul_le_mul (by linarith only [hd_nn]) hp0cf_hi (div_nonneg hp0_pos.le hcf_pos.le) zero_le_one
        _ = 1 / (qr + 1) := one_mul _
    have h2 : d * (ph / ch) ≤ (32 / (7 * (qr + 1) ^ 2)) * (2 / qr) :=
      mul_le_mul hd_hi hphch_hi (div_nonneg hph_pos.le hch_pos.le) (by positivity)
    have h3 : 2 * (1 - 1 / (qr - 1) - 1 / (qr - 1) ^ 2) * z2 ≤ 2 * z0 * z2 := by
      have hz2_nn : 0 ≤ z2 := by rw [hz2_eq]; positivity
      nlinarith only [hz0_lo, hz2_nn]
    have hpoly : 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) + 1 / (qr + 1) +
        32 / (7 * (qr + 1) ^ 2) * (2 / qr) ≤ 2 * (1 - 1 / (qr - 1) - 1 / (qr - 1) ^ 2) * (2 / (qr + 1)) := by
      rw [← sub_nonneg]
      have hqm1_pos : (0 : ℝ) < qr - 1 := by linarith only [hqr9]
      have hid : 2 * (1 - 1 / (qr - 1) - 1 / (qr - 1) ^ 2) * (2 / (qr + 1)) -
          (2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) + 1 / (qr + 1) + 32 / (7 * (qr + 1) ^ 2) * (2 / qr)) =
          (7 * qr ^ 5 - 21 * qr ^ 4 - 176 * qr ^ 3 - 56 * qr ^ 2 + 213 * qr - 135) /
          (7 * qr * (qr - 1) ^ 2 * (qr + 1) ^ 2 * (qr + 2)) := by
        field_simp [hqr_pos.ne', hqm1_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr9]).ne']; ring
      rw [hid]
      apply div_nonneg _ (by positivity)
      set u := qr - 9
      have hu : 0 ≤ u := by linarith only [hqr9]
      have hqeq : qr = u + 9 := by dsimp [u]; ring
      rw [hqeq]
      have hexp : 7 * (u + 9) ^ 5 - 21 * (u + 9) ^ 4 - 176 * (u + 9) ^ 3 - 56 * (u + 9) ^ 2 + 213 * (u + 9) - 135 =
          7 * u ^ 5 + 294 * u ^ 4 + 4738 * u ^ 3 + 36016 * u ^ 2 + 124836 * u + 144504 := by ring
      rw [hexp]; positivity
    rw [hz2_eq] at h3 ⊢; linarith only [ht_hi, h1, h2, h3, hpoly]
  have h33 : 2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2 := by
    have hdcf_lo : (4 * qr) / ((qr + 1) ^ 2 * (qr + 2)) * (1 - 1 / (qr + 1) ^ 2) ≤ d / cf := by
      rw [show d / cf = d * (1 / cf) by ring]
      exact mul_le_mul hd_lo hinv_cf_lo (by
        have : 1 / (qr + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hqr9]
        linarith only [this]) hd_nn
    have hrew : 2 - 2 * (1 - d) / cf = 2 * eps + 2 * (d / cf) := by rw [heps_eq]; ring
    have hpoly : 2 * z2 ^ 2 ≤ 2 / ((qr + 1) * (qr + 2)) +
        2 * ((4 * qr) / ((qr + 1) ^ 2 * (qr + 2)) * (1 - 1 / (qr + 1) ^ 2)) := by
      rw [hz2_eq, ← sub_nonneg]
      have hid : 2 / ((qr + 1) * (qr + 2)) +
          2 * ((4 * qr) / ((qr + 1) ^ 2 * (qr + 2)) * (1 - 1 / (qr + 1) ^ 2)) -
          2 * (2 / (qr + 1)) ^ 2 =
          (2 * qr ^ 3 - 10 * qr ^ 2 - 34 * qr - 14) /
          ((qr + 1) ^ 4 * (qr + 2)) := by
        field_simp [hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr9]).ne']; ring
      rw [hid]
      apply div_nonneg _ (by positivity)
      set u := qr - 9
      have hu : 0 ≤ u := by linarith only [hqr9]
      have hqeq : qr = u + 9 := by dsimp [u]; ring
      rw [hqeq]
      have hexp : 2 * (u + 9) ^ 3 - 10 * (u + 9) ^ 2 - 34 * (u + 9) - 14 =
          2 * u ^ 3 + 44 * u ^ 2 + 272 * u + 328 := by ring
      rw [hexp]; positivity
    have h2e : 2 / ((qr + 1) * (qr + 2)) = 2 * (1 / ((qr + 1) * (qr + 2))) := by ring
    linarith only [hrew, hpoly, hdcf_lo, heps_lo, h2e]
  exact ⟨hdiag00, h01, h02, h03, h04, hKK, h13, h33⟩

private lemma fq_odd_block_ineqs (q : ℕ) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    let qr : ℝ := (q : ℝ)
    let rl : ℕ := q / 2
    let rh : ℕ := (q + 1) / 2
    let p0 : ℝ := fqPiRaw q (q + 1) 0
    let cf : ℝ := (qr + 1 + p0) / (qr + 1)
    let pl : ℝ := fqPiRaw q rl 0
    let cl : ℝ := ((rl : ℝ) + pl) / (qr + 1)
    let ph : ℝ := fqPiRaw q rh 0
    let ch : ℝ := ((rh : ℝ) + ph) / (qr + 1)
    let eps : ℝ := 1 - 1 / cf
    let z1 : ℝ := 1 / (2 * (qr + 1))
    let z2 : ℝ := 2 / (qr + 1)
    let t : ℝ := (2 - p0 / cf - 2 * z1) / qr
    let sh : ℝ := ch * (1 - p0 / cf - 2 * z1)
    let sl : ℝ := 1 - sh - t
    let x0 : ℝ := sl * (pl / cl) + sh * (ph / ch)
    let z0 : ℝ := 1 - x0 / 2 - x0 ^ 2 / 4
    let d : ℝ := (2 * eps + 2 * z1 * z2) / (1 / ch - 1 / cf)
    0 < cf ∧ 0 < cl ∧ 0 < ch ∧ 0 ≤ t ∧ 0 ≤ sh ∧ 0 ≤ sl ∧ 0 ≤ d ∧ d ≤ 1 ∧
    2 * x0 + 2 * z0 ^ 2 ≤ 2 ∧
    sl / cl + sh / ch + p0 / cf + 2 * z0 * z1 ≤ 2 ∧
    sh / ch + p0 / cf + 2 * z0 * z1 ≤ 1 ∧
    t + (1 - d) * (p0 / cf) + d * (ph / ch) - 2 * z0 * z2 ≤ 0 ∧
    qr * t + p0 / cf + 2 * z0 * z1 ≤ 2 ∧
    2 / cf + 2 * z1 ^ 2 ≤ 2 ∧
    (1 - d) / cf + d / ch + 1 / cf - 2 * z1 * z2 ≤ 2 ∧
    2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2 := by
  intro qr rl rh p0 cf pl cl ph ch eps z1 z2 t sh sl x0 z0 d
  -- Handle `q ∈ {3, 5, 7}` directly via `norm_num`, and all odd `q ≥ 9` symbolically!
  by_cases hq9 : 9 ≤ q
  · have hqr9 : (9 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq9
    have hqr_pos : (0 : ℝ) < qr := by linarith only [hqr9]
    have hqr1_pos : (0 : ℝ) < qr + 1 := by linarith only [hqr9]
    have hrl_eq : (rl : ℝ) = (qr - 1) / 2 := by
      have : 2 * rl + 1 = q := by dsimp [rl]; omega
      have h2 : (2 : ℝ) * (rl : ℝ) + 1 = qr := by dsimp only [qr]; exact_mod_cast this
      linarith only [h2]
    have hrh_eq : (rh : ℝ) = (qr + 1) / 2 := by
      have : 2 * rh = q + 1 := by dsimp [rh]; omega
      have h2 : (2 : ℝ) * (rh : ℝ) = qr + 1 := by dsimp only [qr]; exact_mod_cast this
      linarith only [h2]
    -- Bounds on `p0`, `pl`, `ph`
    have hp0_eq : p0 = (1 - (1 / qr) ^ (q + 1)) / (qr + 1) := by
      dsimp only [p0, fqPiRaw]; rw [ite_eq_left (by omega), Nat.sub_zero]
      have hev : Even (q + 1) := ⟨rh, by omega⟩
      rw [Even.neg_pow hev]
    have hp0_hi : p0 ≤ 1 / (qr + 1) := by
      rw [hp0_eq]
      have hnn : (0 : ℝ) ≤ (1 / qr) ^ (q + 1) := by positivity
      exact div_le_div_of_nonneg_right (by linarith only [hnn]) hqr1_pos.le
    have hp0_lo : (1 - 1 / qr ^ 2) / (qr + 1) ≤ p0 := by
      rw [hp0_eq]; apply div_le_div_of_nonneg_right _ hqr1_pos.le
      have h1 : (1 / qr) ^ (q + 1) ≤ (1 / qr) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith only [hqr9]) hqr_pos.le) (by omega)
      rw [div_pow, one_pow, div_pow, one_pow] at h1
      rw [div_pow, one_pow]; linarith only [h1]
    have hpl_abs : |(-(1 / qr)) ^ rl| ≤ 1 / qr ^ 2 := by
      rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : (1 / qr) ^ rl ≤ (1 / qr) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith only [hqr9]) hqr_pos.le) (by omega)
      simpa [div_pow, one_pow] using h1
    have hph_abs : |(-(1 / qr)) ^ rh| ≤ 1 / qr ^ 2 := by
      rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : (1 / qr) ^ rh ≤ (1 / qr) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith only [hqr9]) hqr_pos.le) (by omega)
      simpa [div_pow, one_pow] using h1
    have hpl_eq : pl = (1 - (-(1 / qr)) ^ rl) / (qr + 1) := by
      dsimp only [pl, fqPiRaw]; rw [ite_eq_left (by omega), Nat.sub_zero]
    have hph_eq : ph = (1 - (-(1 / qr)) ^ rh) / (qr + 1) := by
      dsimp only [ph, fqPiRaw]; rw [ite_eq_left (by omega), Nat.sub_zero]
    have hpl_pos : 0 < pl := by
      rw [hpl_eq]; apply div_pos _ hqr1_pos
      have : 1 / qr ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith only [hqr9]
      linarith only [this, (abs_le.mp hpl_abs).2]
    have hph_pos : 0 < ph := by
      rw [hph_eq]; apply div_pos _ hqr1_pos
      have : 1 / qr ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith only [hqr9]
      linarith only [this, (abs_le.mp hph_abs).2]
    have hpl_hi : pl ≤ 1 / qr := by
      rw [hpl_eq]
      have h1 : 1 - (-(1 / qr)) ^ rl ≤ 1 + 1 / qr ^ 2 := by linarith only [(abs_le.mp hpl_abs).1]
      refine (div_le_div_of_nonneg_right h1 hqr1_pos.le).trans ?_
      rw [div_le_div_iff₀ hqr1_pos hqr_pos]
      have hid : (1 + 1 / qr ^ 2) * qr = qr + 1 / qr := by field_simp [hqr_pos.ne']
      rw [hid]; have h1q : 1 / qr ≤ 1 := by rw [div_le_one hqr_pos]; linarith only [hqr9]
      linarith only [h1q]
    have hph_hi : ph ≤ 1 / qr := by
      rw [hph_eq]
      have h1 : 1 - (-(1 / qr)) ^ rh ≤ 1 + 1 / qr ^ 2 := by linarith only [(abs_le.mp hph_abs).1]
      refine (div_le_div_of_nonneg_right h1 hqr1_pos.le).trans ?_
      rw [div_le_div_iff₀ hqr1_pos hqr_pos]
      have hid : (1 + 1 / qr ^ 2) * qr = qr + 1 / qr := by field_simp [hqr_pos.ne']
      rw [hid]; have h1q : 1 / qr ≤ 1 := by rw [div_le_one hqr_pos]; linarith only [hqr9]
      linarith only [h1q]
    have hp0_pos : 0 < p0 := lt_of_lt_of_le (div_pos (by
      have : 1 / qr ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith only [hqr9]
      linarith only [this]) hqr1_pos) hp0_lo
    have hcf_pos : 0 < cf := by dsimp only [cf]; exact div_pos (by linarith only [hp0_pos, hqr9]) hqr1_pos
    have hcl_pos : 0 < cl := by dsimp only [cl]; rw [hrl_eq]; exact div_pos (by linarith only [hpl_pos, hqr9]) hqr1_pos
    have hch_pos : 0 < ch := by dsimp only [ch]; rw [hrh_eq]; exact div_pos (by linarith only [hph_pos, hqr9]) hqr1_pos
    have heps_id : eps = (p0 / cf) / (qr + 1) := by
      have hnum_ne : qr + 1 + p0 ≠ 0 := by linarith only [hp0_pos, hqr9]
      dsimp only [eps, cf]; field_simp [hqr1_pos.ne', hnum_ne]; ring
    have hcf_ge1 : 1 ≤ cf := by dsimp only [cf]; rw [le_div_iff₀ hqr1_pos]; linarith only [hp0_pos]
    have hp0cf_hi : p0 / cf ≤ 1 / (qr + 1) := by
      calc p0 / cf ≤ p0 / 1 := div_le_div_of_nonneg_left hp0_pos.le zero_lt_one hcf_ge1
        _ = p0 := div_one _
        _ ≤ 1 / (qr + 1) := hp0_hi
    have hp0cf_lo : 1 / (qr + 2) ≤ p0 / cf := by
      rw [div_le_div_iff₀ (by linarith only [hqr9] : (0 : ℝ) < qr + 2) hcf_pos]
      dsimp only [cf]; rw [one_mul, div_le_iff₀ hqr1_pos]
      have hmul : 1 - 1 / qr ^ 2 ≤ p0 * (qr + 1) := by
        have := mul_le_mul_of_nonneg_right hp0_lo hqr1_pos.le
        rwa [div_mul_cancel₀ _ hqr1_pos.ne'] at this
      have hp0_le : p0 ≤ 1 / (qr + 1) := hp0_hi
      have h1 : 1 / (qr + 1) + 1 / qr + 2 / qr ^ 2 ≤ 1 := by
        have a : 1 / (qr + 1) ≤ 1 / 10 := by rw [div_le_div_iff₀ hqr1_pos (by norm_num)]; linarith only [hqr9]
        have b : 1 / qr ≤ 1 / 9 := by rw [div_le_div_iff₀ hqr_pos (by norm_num)]; linarith only [hqr9]
        have c : 2 / qr ^ 2 ≤ 2 / 81 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hqr9]
        linarith only [a, b, c]
      have h2 : (1 - 1 / qr ^ 2) * (qr + 2) = qr + 2 - 1 / qr - 2 / qr ^ 2 := by field_simp [hqr_pos.ne']; ring
      nlinarith only [hmul, hp0_le, h1, h2, hqr9]
    have heps_lo : 1 / ((qr + 1) * (qr + 2)) ≤ eps := by
      rw [heps_id, mul_comm (qr + 1), ← div_div]; exact div_le_div_of_nonneg_right hp0cf_lo hqr1_pos.le
    have heps_hi : eps ≤ 1 / (qr + 1) ^ 2 := by
      rw [heps_id, sq, ← div_div]; exact div_le_div_of_nonneg_right hp0cf_hi hqr1_pos.le
    have heps_pos : 0 < eps := lt_of_lt_of_le (by positivity) heps_lo
    -- `t` bounds
    have ht_lo : 2 / (qr + 1) ≤ t := by
      dsimp only [t, z1]
      have h2 : 2 * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
      rw [h2, div_le_div_iff₀ hqr1_pos hqr_pos]
      have hid : (2 - 1 / (qr + 1) - 1 / (qr + 1)) * (qr + 1) = 2 * qr := by field_simp [hqr1_pos.ne']; ring
      nlinarith only [hid, hp0cf_hi, hqr1_pos]
    have ht_hi : t ≤ 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) := by
      dsimp only [t, z1]
      have h2 : 2 * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
      rw [h2]
      have h3 : (2 - p0 / cf - 1 / (qr + 1)) / qr ≤ (2 - 1 / (qr + 2) - 1 / (qr + 1)) / qr :=
        div_le_div_of_nonneg_right (by linarith only [hp0cf_lo]) hqr_pos.le
      rw [show (2 - 1 / (qr + 2) - 1 / (qr + 1)) / qr = 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) by
        field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr9]).ne']; ring] at h3
      exact h3
    have ht_nn : 0 ≤ t := le_trans (by positivity) ht_lo
    -- `cl`, `ch` bounds
    have hcl_lo : (qr - 1) / (2 * (qr + 1)) ≤ cl := by
      dsimp only [cl]; rw [hrl_eq]
      have hid : (qr - 1) / (2 * (qr + 1)) = ((qr - 1) / 2) / (qr + 1) := (div_div (qr - 1) 2 (qr + 1)).symm
      rw [hid]; exact div_le_div_of_nonneg_right (by linarith only [hpl_pos]) hqr1_pos.le
    have hch_lo : 1 / 2 ≤ ch := by
      dsimp only [ch]; rw [hrh_eq, le_div_iff₀ hqr1_pos]; linarith only [hph_pos]
    have hch_hi : ch ≤ 1 / 2 + 1 / (qr * (qr + 1)) := by
      dsimp only [ch]; rw [hrh_eq]
      have hid : ((qr + 1) / 2 + 1 / qr) / (qr + 1) = 1 / 2 + 1 / (qr * (qr + 1)) := by
        field_simp [hqr_pos.ne', hqr1_pos.ne']
      rw [← hid]; exact div_le_div_of_nonneg_right (by linarith only [hph_hi]) hqr1_pos.le
    -- `sh`, `sl` bounds
    have hsh_lo : (qr - 1) / (2 * (qr + 1)) ≤ sh := by
      dsimp only [sh, z1]
      have h2 : 2 * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
      rw [h2]
      have hfac : 1 - 2 / (qr + 1) ≤ 1 - p0 / cf - 1 / (qr + 1) := by
        have h2q : 2 / (qr + 1) = 1 / (qr + 1) + 1 / (qr + 1) := by ring
        linarith only [hp0cf_hi, h2q]
      have h1 : (1 / 2) * (1 - 2 / (qr + 1)) = (qr - 1) / (2 * (qr + 1)) := by field_simp [hqr1_pos.ne']; ring
      rw [← h1]
      exact mul_le_mul hch_lo hfac (by
        have : 2 / (qr + 1) ≤ 1 := by rw [div_le_one hqr1_pos]; linarith only [hqr9]
        linarith only [this]) hch_pos.le
    have hsh_nn : 0 ≤ sh := le_trans (div_nonneg (by linarith only [hqr9]) (by positivity)) hsh_lo
    have hsh_hi : sh ≤ (1 / 2 + 1 / (qr * (qr + 1))) * (1 - 1 / (qr + 2) - 1 / (qr + 1)) := by
      dsimp only [sh, z1]
      have h2 : 2 * (1 / (2 * (qr + 1))) = 1 / (qr + 1) := by field_simp [hqr1_pos.ne']
      rw [h2]
      have hnn : 0 ≤ 1 - p0 / cf - 1 / (qr + 1) := by
        have h2q : 2 / (qr + 1) = 1 / (qr + 1) + 1 / (qr + 1) := by ring
        have hle1 : 2 / (qr + 1) ≤ 1 := by rw [div_le_one hqr1_pos]; linarith only [hqr9]
        linarith only [hp0cf_hi, h2q, hle1]
      exact mul_le_mul hch_hi (by linarith only [hp0cf_lo]) hnn (by positivity)
    have hsh_le_half : sh ≤ 1 / 2 := by
      refine hsh_hi.trans ?_
      rw [← sub_nonneg]
      have hid : 1 / 2 - (1 / 2 + 1 / (qr * (qr + 1))) * (1 - 1 / (qr + 2) - 1 / (qr + 1)) =
          (2 * qr ^ 3 + 3 * qr ^ 2 + qr + 2) / (2 * qr * (qr + 1) ^ 2 * (qr + 2)) := by
        field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr9]).ne']; ring
      rw [hid]; apply div_nonneg _ (by positivity); nlinarith only [hqr9]
    have hsl_hi : sl ≤ (qr - 1) / (2 * (qr + 1)) := by
      dsimp only [sl]
      have hid : 1 - (qr - 1) / (2 * (qr + 1)) - 2 / (qr + 1) = (qr - 1) / (2 * (qr + 1)) := by
        field_simp [hqr1_pos.ne']; ring
      linarith only [hid, hsh_lo, ht_lo]
    have hsl_le_cl : sl ≤ cl := hsl_hi.trans hcl_lo
    have hsl_le_half : sl ≤ 1 / 2 := by
      refine hsl_hi.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hqr9]
    have hsl_nn : 0 ≤ sl := by
      dsimp only [sl]
      have h1 : 2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2)) ≤ 1 / 2 := by
        rw [← sub_nonneg]
        have hid : 1 / 2 - (2 / (qr + 1) + 1 / (qr * (qr + 1) * (qr + 2))) =
            (qr ^ 3 - qr ^ 2 - 6 * qr - 2) / (2 * qr * (qr + 1) * (qr + 2)) := by
          field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr9]).ne']; ring
        rw [hid]; apply div_nonneg _ (by positivity); nlinarith only [hqr9]
      linarith only [hsh_le_half, ht_hi, h1]
    -- `x0`, `z0` bounds
    have hplcl_hi : pl / cl ≤ 2 * (qr + 1) / (qr * (qr - 1)) := by
      calc pl / cl ≤ (1 / qr) / ((qr - 1) / (2 * (qr + 1))) :=
            div_le_div₀ (by positivity) hpl_hi (div_pos (by linarith only [hqr9]) (by positivity)) hcl_lo
        _ = 2 * (qr + 1) / (qr * (qr - 1)) := by field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr - 1 by linarith only [hqr9]).ne']
    have hphch_hi : ph / ch ≤ 2 / qr := by
      calc ph / ch ≤ (1 / qr) / (1 / 2) := div_le_div₀ (by positivity) hph_hi (by norm_num) hch_lo
        _ = 2 / qr := by ring
    have hx0_nn : 0 ≤ x0 := add_nonneg (mul_nonneg hsl_nn (div_nonneg hpl_pos.le hcl_pos.le))
      (mul_nonneg hsh_nn (div_nonneg hph_pos.le hch_pos.le))
    have hx0_hi : x0 ≤ 2 / (qr - 1) := by
      dsimp only [x0]
      have h1 : sl * (pl / cl) ≤ (1 / 2) * (2 * (qr + 1) / (qr * (qr - 1))) :=
        mul_le_mul hsl_le_half hplcl_hi (div_nonneg hpl_pos.le hcl_pos.le) (by norm_num)
      have h2 : sh * (ph / ch) ≤ (1 / 2) * (2 / qr) :=
        mul_le_mul hsh_le_half hphch_hi (div_nonneg hph_pos.le hch_pos.le) (by norm_num)
      have h3 : (1 / 2) * (2 * (qr + 1) / (qr * (qr - 1))) + (1 / 2) * (2 / qr) = 2 / (qr - 1) := by
        field_simp [hqr_pos.ne', (show (0 : ℝ) < qr - 1 by linarith only [hqr9]).ne']; ring
      linarith only [h1, h2, h3]
    have hx0_le45 : x0 ≤ 4 / 5 := by
      have : 2 / (qr - 1) ≤ 4 / 5 := by rw [div_le_div_iff₀ (by linarith only [hqr9]) (by norm_num)]; linarith only [hqr9]
      linarith only [hx0_hi, this]
    have hz0_le1 : z0 ≤ 1 := by dsimp only [z0]; nlinarith only [hx0_nn]
    have hz0_lo : 1 - 1 / (qr - 1) - 1 / (qr - 1) ^ 2 ≤ z0 := by
      dsimp only [z0]
      have hsq : x0 ^ 2 ≤ (2 / (qr - 1)) ^ 2 := by nlinarith only [hx0_nn, hx0_hi]
      have hid : (2 / (qr - 1)) ^ 2 / 4 = 1 / (qr - 1) ^ 2 := by
        rw [div_pow, div_div, mul_comm, ← div_div]; norm_num
      have hdiv2 : (2 / (qr - 1)) / 2 = 1 / (qr - 1) := by ring
      linarith only [hx0_hi, hsq, hid, hdiv2]
    -- `d` bounds
    have hinv_ch_hi : 1 / ch ≤ 2 := by
      rw [div_le_iff₀ hch_pos]; linarith only [hch_lo]
    have hinv_ch_lo : 15 / 8 ≤ 1 / ch := by
      rw [le_div_iff₀ hch_pos]
      have hbd : (15 / 8 : ℝ) * (1 / 2 + 1 / (qr * (qr + 1))) ≤ 1 := by
        have h1 : 1 / (qr * (qr + 1)) ≤ 1 / 90 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hqr9]
        linarith only [h1]
      linarith only [hbd, mul_le_mul_of_nonneg_left hch_hi (show (0 : ℝ) ≤ 15 / 8 by norm_num)]
    have hinv_cf_le1 : 1 / cf ≤ 1 := by dsimp only [eps] at heps_pos; linarith only [heps_pos]
    have hinv_cf_lo : 1 - 1 / (qr + 1) ^ 2 ≤ 1 / cf := by dsimp only [eps] at heps_hi; linarith only [heps_hi]
    have hden_lo : 7 / 8 ≤ 1 / ch - 1 / cf := by linarith only [hinv_ch_lo, hinv_cf_le1]
    have hden_pos : 0 < 1 / ch - 1 / cf := by linarith only [hden_lo]
    have hden_hi : 1 / ch - 1 / cf ≤ 1 + 1 / qr := by
      have : 1 / (qr + 1) ^ 2 ≤ 1 / qr := by rw [div_le_div_iff₀ (by positivity) hqr_pos]; nlinarith only [hqr9]
      linarith only [hinv_ch_hi, hinv_cf_lo, this]
    have hd_nn : 0 ≤ d := div_nonneg (by dsimp only [z1, z2]; positivity) hden_pos.le
    have hnum_d_hi : 2 * eps + 2 * z1 * z2 ≤ 4 / (qr + 1) ^ 2 := by
      dsimp only [z1, z2]
      have hzz : 2 * (1 / (2 * (qr + 1))) * (2 / (qr + 1)) = 2 / (qr + 1) ^ 2 := by field_simp [hqr1_pos.ne']
      rw [hzz]
      have hsum : 2 * (1 / (qr + 1) ^ 2) + 2 / (qr + 1) ^ 2 = 4 / (qr + 1) ^ 2 := by ring
      linarith only [heps_hi, hsum]
    have hnum_d_lo : 4 / ((qr + 1) * (qr + 2)) ≤ 2 * eps + 2 * z1 * z2 := by
      dsimp only [z1, z2]
      have hzz : 2 * (1 / (2 * (qr + 1))) * (2 / (qr + 1)) = 2 / (qr + 1) ^ 2 := by field_simp [hqr1_pos.ne']
      rw [hzz]
      have h1 : 2 / ((qr + 1) * (qr + 2)) ≤ 2 / (qr + 1) ^ 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith only [hqr9]
      have hsum : 2 * (1 / ((qr + 1) * (qr + 2))) + 2 / ((qr + 1) * (qr + 2)) = 4 / ((qr + 1) * (qr + 2)) := by ring
      linarith only [heps_lo, h1, hsum]
    have hd_hi : d ≤ 32 / (7 * (qr + 1) ^ 2) := by
      dsimp only [d]
      calc (2 * eps + 2 * z1 * z2) / (1 / ch - 1 / cf)
          ≤ (4 / (qr + 1) ^ 2) / (7 / 8) := div_le_div₀ (by positivity) hnum_d_hi (by norm_num) hden_lo
        _ = 32 / (7 * (qr + 1) ^ 2) := by field_simp [hqr1_pos.ne']; ring
    have hd_le1 : d ≤ 1 := by
      refine hd_hi.trans ?_; rw [div_le_one (by positivity)]; nlinarith only [hqr9]
    have hd_lo : (4 * qr) / ((qr + 1) ^ 2 * (qr + 2)) ≤ d := by
      dsimp only [d]
      calc (4 * qr) / ((qr + 1) ^ 2 * (qr + 2))
          = (4 / ((qr + 1) * (qr + 2))) / (1 + 1 / qr) := by
            field_simp [hqr_pos.ne', hqr1_pos.ne', (show (0 : ℝ) < qr + 2 by linarith only [hqr9]).ne']
        _ ≤ (2 * eps + 2 * z1 * z2) / (1 / ch - 1 / cf) :=
            div_le_div₀ (by positivity) hnum_d_lo hden_pos hden_hi
    -- Now check all 8 block inequalities via helper!
    obtain ⟨hdiag00, h01, h02, h03, h04, hKK, h13, h33⟩ :=
      fq_odd_ge9_blocks_aux qr cf cl ch p0 ph t sh sl d x0 z0 z1 z2 eps hqr9 hcf_pos hcl_pos hch_pos
        hp0_pos hph_pos hp0cf_hi hphch_hi heps_lo hinv_cf_lo ht_hi hsl_le_cl hx0_nn hx0_le45
        hz0_le1 hz0_lo hden_pos hd_nn hd_hi hd_lo rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hcf_pos, hcl_pos, hch_pos, ht_nn, hsh_nn, hsl_nn, hd_nn, hd_le1,
      hdiag00, h01, h02, h03, h04, hKK, h13, h33⟩
  · -- Small odd cases `q ∈ {3, 5, 7}`: exact `norm_num`!
    have hqcases : q = 3 ∨ q = 5 ∨ q = 7 := by omega
    rcases hqcases with rfl | rfl | rfl
    · dsimp only [t, d, sh, sl, x0, z0, z1, z2, eps, cf, cl, ch, p0, pl, ph, rl, rh, qr, fqPiRaw]; norm_num
    · dsimp only [t, d, sh, sl, x0, z0, z1, z2, eps, cf, cl, ch, p0, pl, ph, rl, rh, qr, fqPiRaw]; norm_num
    · dsimp only [t, d, sh, sl, x0, z0, z1, z2, eps, cf, cl, ch, p0, pl, ph, rl, rh, qr, fqPiRaw]; norm_num

private lemma fq_even_block_dispatch {qr p0 cf pl cl z0 z1 z2 t x0 d : ℝ}
    (hdcl_nn : 0 ≤ d / cl)
    (hdiag00 : 2 * x0 + 2 * z0 ^ 2 ≤ 2)
    (h01 : (1 - t) / cl + p0 / cf + 2 * z0 * z1 ≤ 2)
    (h02 : t + (1 - d) * (p0 / cf) + d * (pl / cl) - 2 * z0 * z2 ≤ 0)
    (h03 : qr * t + p0 / cf + 2 * z0 * z1 ≤ 2)
    (hKK : 2 / cf + 2 * z1 ^ 2 ≤ 2)
    (h12 : (1 - d) / cf + d / cl + 1 / cf - 2 * z1 * z2 ≤ 2)
    (h22 : 2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2)
    (a b : ℕ) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) :
    let bm (u v : ℕ) : ℝ :=
      if u = 0 then (if v = 0 then x0 else if v = 1 then (1 - t) / cl else if v = 2 then t else qr * t)
      else if u = 2 then (if v = 0 then (1 - d) * (p0 / cf) + d * (pl / cl) else if v = 1 then (1 - d) / cf + d / cl else (1 - d) / cf)
      else if v = 0 then p0 / cf else 1 / cf
    let zval (u : ℕ) : ℝ := if u = 0 then z0 else if u = 2 then -z2 else z1
    let omLb (u v : ℕ) : ℝ := if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 0 else 2
    bm a b + bm b a + 2 * (zval a * zval b) ≤ omLb a b := by
  have h2cf : 1 / cf + 1 / cf = 2 / cf := by ring
  have h2d : (1 - d) / cf + (1 - d) / cf = 2 * (1 - d) / cf := by ring
  have h2mul : (2 * (z0 * z0) = 2 * z0 ^ 2) ∧ (2 * (z1 * z1) = 2 * z1 ^ 2) ∧
      (2 * (-z2 * -z2) = 2 * z2 ^ 2) ∧ (2 * (z0 * z1) = 2 * z0 * z1) ∧
      (2 * (z1 * z0) = 2 * z0 * z1) ∧ (2 * (z0 * -z2) = -(2 * z0 * z2)) ∧
      (2 * (-z2 * z0) = -(2 * z0 * z2)) ∧ (2 * (z1 * -z2) = -(2 * z1 * z2)) ∧
      (2 * (-z2 * z1) = -(2 * z1 * z2)) :=
    ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · change x0 + x0 + 2 * (z0 * z0) ≤ 2; linarith only [hdiag00, h2mul.1]
  · change (1 - t) / cl + p0 / cf + 2 * (z0 * z1) ≤ 2; linarith only [h01, h2mul.2.2.2.1]
  · change t + ((1 - d) * (p0 / cf) + d * (pl / cl)) + 2 * (z0 * -z2) ≤ 0; linarith only [h02, h2mul.2.2.2.2.2.1]
  · change qr * t + p0 / cf + 2 * (z0 * z1) ≤ 2; linarith only [h03, h2mul.2.2.2.1]
  · change p0 / cf + (1 - t) / cl + 2 * (z1 * z0) ≤ 2; linarith only [h01, h2mul.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + ((1 - d) / cf + d / cl) + 2 * (z1 * -z2) ≤ 2; linarith only [h12, h2mul.2.2.2.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change ((1 - d) * (p0 / cf) + d * (pl / cl)) + t + 2 * (-z2 * z0) ≤ 0; linarith only [h02, h2mul.2.2.2.2.2.2.1]
  · change ((1 - d) / cf + d / cl) + 1 / cf + 2 * (-z2 * z1) ≤ 2; linarith only [h12, h2mul.2.2.2.2.2.2.2.2]
  · change (1 - d) / cf + (1 - d) / cf + 2 * (-z2 * -z2) ≤ 2; linarith only [h22, h2d, h2mul.2.2.1]
  · change (1 - d) / cf + 1 / cf + 2 * (-z2 * z1) ≤ 2; linarith only [h12, hdcl_nn, h2mul.2.2.2.2.2.2.2.2]
  · change p0 / cf + qr * t + 2 * (z1 * z0) ≤ 2; linarith only [h03, h2mul.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + (1 - d) / cf + 2 * (z1 * -z2) ≤ 2; linarith only [h12, hdcl_nn, h2mul.2.2.2.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]

private lemma fq_odd_block_dispatch {qr p0 cf cl ph ch z0 z1 z2 t sh sl x0 d : ℝ}
    (hdch_nn : 0 ≤ d / ch)
    (hdiag00 : 2 * x0 + 2 * z0 ^ 2 ≤ 2)
    (h01 : sl / cl + sh / ch + p0 / cf + 2 * z0 * z1 ≤ 2)
    (h02 : sh / ch + p0 / cf + 2 * z0 * z1 ≤ 1)
    (h03 : t + (1 - d) * (p0 / cf) + d * (ph / ch) - 2 * z0 * z2 ≤ 0)
    (h04 : qr * t + p0 / cf + 2 * z0 * z1 ≤ 2)
    (hKK : 2 / cf + 2 * z1 ^ 2 ≤ 2)
    (h13 : (1 - d) / cf + d / ch + 1 / cf - 2 * z1 * z2 ≤ 2)
    (h33 : 2 * (1 - d) / cf + 2 * z2 ^ 2 ≤ 2)
    (a b : ℕ) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) :
    let bm (u v : ℕ) : ℝ :=
      if u = 0 then (if v = 0 then x0 else if v = 1 then sl / cl + sh / ch else if v = 2 then sh / ch else if v = 3 then t else qr * t)
      else if u = 3 then (if v = 0 then (1 - d) * (p0 / cf) + d * (ph / ch) else if v = 1 ∨ v = 2 then (1 - d) / cf + d / ch else (1 - d) / cf)
      else if v = 0 then p0 / cf else 1 / cf
    let zval (u : ℕ) : ℝ := if u = 0 then z0 else if u = 3 then -z2 else z1
    let omLb (u v : ℕ) : ℝ :=
      if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 0
      else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1
      else 2
    bm a b + bm b a + 2 * (zval a * zval b) ≤ omLb a b := by
  have h2cf : 1 / cf + 1 / cf = 2 / cf := by ring
  have h2d : (1 - d) / cf + (1 - d) / cf = 2 * (1 - d) / cf := by ring
  have h2mul : (2 * (z0 * z0) = 2 * z0 ^ 2) ∧ (2 * (z1 * z1) = 2 * z1 ^ 2) ∧
      (2 * (-z2 * -z2) = 2 * z2 ^ 2) ∧ (2 * (z0 * z1) = 2 * z0 * z1) ∧
      (2 * (z1 * z0) = 2 * z0 * z1) ∧ (2 * (z0 * -z2) = -(2 * z0 * z2)) ∧
      (2 * (-z2 * z0) = -(2 * z0 * z2)) ∧ (2 * (z1 * -z2) = -(2 * z1 * z2)) ∧
      (2 * (-z2 * z1) = -(2 * z1 * z2)) :=
    ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
  · change x0 + x0 + 2 * (z0 * z0) ≤ 2; linarith only [hdiag00, h2mul.1]
  · change (sl / cl + sh / ch) + p0 / cf + 2 * (z0 * z1) ≤ 2; linarith only [h01, h2mul.2.2.2.1]
  · change sh / ch + p0 / cf + 2 * (z0 * z1) ≤ 1; linarith only [h02, h2mul.2.2.2.1]
  · change t + ((1 - d) * (p0 / cf) + d * (ph / ch)) + 2 * (z0 * -z2) ≤ 0; linarith only [h03, h2mul.2.2.2.2.2.1]
  · change qr * t + p0 / cf + 2 * (z0 * z1) ≤ 2; linarith only [h04, h2mul.2.2.2.1]
  · change p0 / cf + (sl / cl + sh / ch) + 2 * (z1 * z0) ≤ 2; linarith only [h01, h2mul.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + ((1 - d) / cf + d / ch) + 2 * (z1 * -z2) ≤ 2; linarith only [h13, h2mul.2.2.2.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change p0 / cf + sh / ch + 2 * (z1 * z0) ≤ 1; linarith only [h02, h2mul.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + ((1 - d) / cf + d / ch) + 2 * (z1 * -z2) ≤ 2; linarith only [h13, h2mul.2.2.2.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change ((1 - d) * (p0 / cf) + d * (ph / ch)) + t + 2 * (-z2 * z0) ≤ 0; linarith only [h03, h2mul.2.2.2.2.2.2.1]
  · change ((1 - d) / cf + d / ch) + 1 / cf + 2 * (-z2 * z1) ≤ 2; linarith only [h13, h2mul.2.2.2.2.2.2.2.2]
  · change ((1 - d) / cf + d / ch) + 1 / cf + 2 * (-z2 * z1) ≤ 2; linarith only [h13, h2mul.2.2.2.2.2.2.2.2]
  · change (1 - d) / cf + (1 - d) / cf + 2 * (-z2 * -z2) ≤ 2; linarith only [h33, h2d, h2mul.2.2.1]
  · change (1 - d) / cf + 1 / cf + 2 * (-z2 * z1) ≤ 2; linarith only [h13, hdch_nn, h2mul.2.2.2.2.2.2.2.2]
  · change p0 / cf + qr * t + 2 * (z1 * z0) ≤ 2; linarith only [h04, h2mul.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]
  · change 1 / cf + (1 - d) / cf + 2 * (z1 * -z2) ≤ 2; linarith only [h13, hdch_nn, h2mul.2.2.2.2.2.2.2.1]
  · change 1 / cf + 1 / cf + 2 * (z1 * z1) ≤ 2; linarith only [hKK, h2cf, h2mul.2.1]

private lemma fq_rank1_cert_even {q : ℕ} (hq : 3 ≤ q) (heven : q % 2 = 0)
    (heqM : let m := q + 1 + (q + 1) / 2; let H := fqWitnessDigraph q hq; let eqIdx : Fin m := ⟨q, by omega⟩
      ∀ k : Fin m, (if eqIdx = k then (1 : ℝ) else 0) + (q : ℝ) * ∑ j : Fin m, (if j = eqIdx then (1 : ℝ) else 0) * H.adjMat j k =
        if k.val = q then 1 else if k.val = q + 1 then (q : ℝ) else 0) :
    let m := q + 1 + (q + 1) / 2
    let H := fqWitnessDigraph q hq
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (Z : Fin 1 → Fin m → ℝ),
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = 1) ∧
      (∀ i j : Fin m, q + 1 ≤ j.val → Q i j = 0) ∧
      (∀ i j : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i +
        (∑ a : Fin 1, Z a i * Z a j) ≤
        omegaTwin H q i j + omegaTwin H q j i) := by
  intro m H
  have hFp := fqWitnessDigraph_qfree_and_props hq
  have hq4 : 4 ≤ q := by omega
  let eqIdx : Fin m := ⟨q, by omega⟩
  let qr : ℝ := (q : ℝ)
  let r : ℕ := q / 2
  let p0 : ℝ := fqPiRaw q (q + 1) 0
  let cf : ℝ := (qr + 1 + p0) / (qr + 1)
  let pl : ℝ := fqPiRaw q r 0
  let cl : ℝ := ((r : ℝ) + pl) / (qr + 1)
  let eps : ℝ := 1 - 1 / cf
  let z1 : ℝ := 1 / (2 * (qr + 1))
  let z2 : ℝ := 19 / (10 * (qr + 1))
  let t : ℝ := (2 - p0 / cf - 2 * z1) / qr
  let x0 : ℝ := (1 - t) * (pl / cl)
  let z0 : ℝ := 1 - x0 / 2 - x0 ^ 2 / 4
  let d : ℝ := (2 * eps + 2 * z1 * z2) / (1 / cl - 1 / cf)
  obtain ⟨hcf_pos, hcl_pos, ht_nn, ht_le1, hd_nn, hd_le1,
    hdiag00, h01, h02, h03, hKK, h12, h22⟩ := fq_even_block_ineqs q hq4 heven
  let pFull : Fin m → ℝ := fun j => fqPiRaw q (q + 1) j.val / cf
  let pLo : Fin m → ℝ := fun j => fqPiRaw q r j.val / cl
  let eQ : Fin m → ℝ := fun j => if j = eqIdx then 1 else 0
  let rowA : Fin m → ℝ := fun j => (1 - t) * pLo j + t * eQ j
  let rowB : Fin m → ℝ := fun j => (1 - d) * pFull j + d * pLo j
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    if i.val = 0 ∨ q + 2 ≤ i.val then rowA j
    else if (1 ≤ i.val ∧ i.val ≤ r) ∨ i.val = q + 1 then pFull j
    else rowB j
  let z : Fin m → ℝ := fun i =>
    if i.val = 0 ∨ q + 2 ≤ i.val then z0
    else if (1 ≤ i.val ∧ i.val ≤ r) ∨ i.val = q + 1 then z1
    else -z2
  let Z : Fin 1 → Fin m → ℝ := fun _ i => Real.sqrt 2 * z i
  have hZsq : ∀ i j : Fin m, ∑ a : Fin 1, Z a i * Z a j = 2 * (z i * z j) := fun i j => by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Z]
    calc Real.sqrt 2 * z i * (Real.sqrt 2 * z j)
        = (Real.sqrt 2 * Real.sqrt 2) * (z i * z j) := by ring
      _ = 2 * (z i * z j) := by rw [Real.mul_self_sqrt (by norm_num)]
  have hpFull_nn : ∀ j, 0 ≤ pFull j := fun j => div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcf_pos.le
  have hpLo_nn : ∀ j, 0 ≤ pLo j := fun j => div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcl_pos.le
  have heQ_nn : ∀ j, 0 ≤ eQ j := fun j => by dsimp [eQ]; split_ifs <;> norm_num
  have hpFull_sum : ∑ j : Fin m, pFull j = 1 := by
    dsimp only [pFull]; rw [← Finset.sum_div, fqPiRaw_sum (by omega) (by omega)]
    have hcast : ((q + 1 : ℕ) : ℝ) = qr + 1 := by dsimp [qr]; push_cast; ring
    rw [hcast]; exact div_self hcf_pos.ne'
  have hpLo_sum : ∑ j : Fin m, pLo j = 1 := by
    dsimp only [pLo]; rw [← Finset.sum_div, fqPiRaw_sum (by omega) (by omega)]
    exact div_self hcl_pos.ne'
  have heQ_sum : ∑ j : Fin m, eQ j = 1 := by simp [eQ]
  have hpFull_M : ∀ k : Fin m, pFull k + qr * ∑ j : Fin m, pFull j * H.adjMat j k =
      if k.val = 0 then p0 / cf else if k.val ≤ q + 1 then 1 / cf else 0 := fun k => by
    dsimp only [pFull, qr]
    have h1 : fqPiRaw q (q + 1) k.val / cf + (q : ℝ) * ∑ j : Fin m, fqPiRaw q (q + 1) j.val / cf * H.adjMat j k =
        (fqPiRaw q (q + 1) k.val + (q : ℝ) * ∑ j : Fin m, fqPiRaw q (q + 1) j.val * H.adjMat j k) / cf := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc', ← add_div]
    rw [h1, fqPiRaw_mul_M hq (by omega) le_rfl]
    split_ifs <;> simp [p0]
  have hpLo_M : ∀ k : Fin m, pLo k + qr * ∑ j : Fin m, pLo j * H.adjMat j k =
      if k.val = 0 then pl / cl else if k.val ≤ r then 1 / cl else 0 := fun k => by
    dsimp only [pLo, qr]
    have h1 : fqPiRaw q r k.val / cl + (q : ℝ) * ∑ j : Fin m, fqPiRaw q r j.val / cl * H.adjMat j k =
        (fqPiRaw q r k.val + (q : ℝ) * ∑ j : Fin m, fqPiRaw q r j.val * H.adjMat j k) / cl := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc', ← add_div]
    rw [h1, fqPiRaw_mul_M hq (by omega) (by omega)]
    split_ifs <;> simp [pl]
  have heQ_M : ∀ k : Fin m, eQ k + qr * ∑ j : Fin m, eQ j * H.adjMat j k =
      if k.val = q then 1 else if k.val = q + 1 then qr else 0 := fun k => by
    have h := heqM k
    have heq_comm : (if k = eqIdx then (1 : ℝ) else 0) = if eqIdx = k then (1 : ℝ) else 0 := by
      by_cases h1 : k = eqIdx <;> simp [h1, eq_comm]
    dsimp only [eQ, qr]; rw [heq_comm]; exact h
  have hrow_M : ∀ (f g : Fin m → ℝ) (a b : ℝ) (k : Fin m),
      (a * f k + b * g k) + qr * ∑ j : Fin m, (a * f j + b * g j) * H.adjMat j k =
      a * (f k + qr * ∑ j : Fin m, f j * H.adjMat j k) +
      b * (g k + qr * ∑ j : Fin m, g j * H.adjMat j k) := fun f g a b k => by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  let blk (i : Fin m) : ℕ :=
    if i.val = 0 ∨ q + 2 ≤ i.val then 0
    else if 1 ≤ i.val ∧ i.val ≤ r then 1
    else if i.val = q + 1 then 3
    else 2
  have hblk0 : ∀ u : Fin m, (u.val = 0 ∨ q + 2 ≤ u.val) → blk u = 0 := fun u h => by
    dsimp only [blk]; exact ite_eq_left h
  have hblk1 : ∀ u : Fin m, (1 ≤ u.val ∧ u.val ≤ r) → blk u = 1 := fun u h => by
    dsimp only [blk]; rw [ite_eq_right (by dsimp only [r] at h; omega), ite_eq_left h]
  have hblk3 : ∀ u : Fin m, u.val = q + 1 → blk u = 3 := fun u h => by
    dsimp only [blk]; rw [ite_eq_right (by omega), ite_eq_right (by dsimp only [r]; omega), ite_eq_left h]
  have hblk2 : ∀ u : Fin m, ¬(u.val = 0 ∨ q + 2 ≤ u.val) → ¬(1 ≤ u.val ∧ u.val ≤ r) → u.val ≠ q + 1 → blk u = 2 :=
    fun u hA h1 h3 => by dsimp only [blk]; rw [ite_eq_right hA, ite_eq_right h1, ite_eq_right h3]
  have hblk_cases : ∀ u : Fin m, blk u = 0 ∨ blk u = 1 ∨ blk u = 2 ∨ blk u = 3 := fun u => by
    by_cases hA : u.val = 0 ∨ q + 2 ≤ u.val
    · exact Or.inl (hblk0 u hA)
    · by_cases h1 : 1 ≤ u.val ∧ u.val ≤ r
      · exact Or.inr (Or.inl (hblk1 u h1))
      · by_cases h3 : u.val = q + 1
        · exact Or.inr (Or.inr (Or.inr (hblk3 u h3)))
        · exact Or.inr (Or.inr (Or.inl (hblk2 u hA h1 h3)))
  let bm (a b : ℕ) : ℝ :=
    if a = 0 then (if b = 0 then x0 else if b = 1 then (1 - t) / cl else if b = 2 then t else qr * t)
    else if a = 2 then (if b = 0 then (1 - d) * (p0 / cf) + d * (pl / cl) else if b = 1 then (1 - d) / cf + d / cl else (1 - d) / cf)
    else if b = 0 then p0 / cf else 1 / cf
  have hQM_le : ∀ i j : Fin m,
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j ≤ bm (blk i) (blk j) := fun i j => by
    rw [qMul_one_add_qAdj_apply]
    have hQrow_eq : ∀ u : Fin m, Q i u =
        if i.val = 0 ∨ q + 2 ≤ i.val then rowA u
        else if (1 ≤ i.val ∧ i.val ≤ r) ∨ i.val = q + 1 then pFull u
        else rowB u := fun _ => rfl
    simp_rw [hQrow_eq]
    have hp0_nn' : 0 ≤ p0 / cf := div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcf_pos.le
    have hpl_nn' : 0 ≤ pl / cl := div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcl_pos.le
    by_cases hiA : i.val = 0 ∨ q + 2 ≤ i.val
    · rw [hblk0 i hiA]; simp only [hiA, ↓reduceIte]
      change (rowA j + qr * ∑ u : Fin m, rowA u * H.adjMat u j) ≤ _
      rw [show rowA j + qr * ∑ u : Fin m, rowA u * H.adjMat u j =
          (1 - t) * (pLo j + qr * ∑ u : Fin m, pLo u * H.adjMat u j) +
          t * (eQ j + qr * ∑ u : Fin m, eQ u * H.adjMat u j) from hrow_M pLo eQ (1 - t) t j]
      rw [hpLo_M j, heQ_M j]
      by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
      · rw [hblk0 j hjA]; change _ ≤ (1 - t) * (pl / cl)
        rcases hjA with hj0 | hjq2
        · rw [ite_eq_left hj0, ite_eq_right (by omega : j.val ≠ q), ite_eq_right (by omega : j.val ≠ q + 1), mul_zero, add_zero]
        · rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right (by dsimp only [r]; omega : ¬j.val ≤ r),
            ite_eq_right (by omega : j.val ≠ q), ite_eq_right (by omega : j.val ≠ q + 1), mul_zero, mul_zero, add_zero]
          exact mul_nonneg (sub_nonneg.mpr ht_le1) hpl_nn'
      · by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ r
        · rw [hblk1 j hj1]; change _ ≤ (1 - t) / cl
          rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left hj1.2,
            ite_eq_right (by dsimp only [r] at hj1; omega : j.val ≠ q),
            ite_eq_right (by dsimp only [r] at hj1; omega : j.val ≠ q + 1), mul_zero, add_zero]
          exact le_of_eq (mul_one_div _ _)
        · by_cases hj3 : j.val = q + 1
          · rw [hblk3 j hj3]; change _ ≤ qr * t
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right (by dsimp only [r]; omega : ¬j.val ≤ r),
              ite_eq_right (by omega : j.val ≠ q), ite_eq_left hj3, mul_zero, zero_add]
            exact le_of_eq (mul_comm _ _)
          · rw [hblk2 j hjA hj1 hj3]; change _ ≤ t
            rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right (by dsimp only [r] at hj1 ⊢; omega : ¬j.val ≤ r),
              mul_zero, zero_add]
            by_cases hjq : j.val = q
            · rw [ite_eq_left hjq, mul_one]
            · rw [ite_eq_right hjq, ite_eq_right hj3, mul_zero]; exact ht_nn
    · by_cases hiK : (1 ≤ i.val ∧ i.val ≤ r) ∨ i.val = q + 1
      · have hblk_i : blk i = 1 ∨ blk i = 3 := by
          rcases hiK with h1 | h3
          · exact Or.inl (hblk1 i h1)
          · exact Or.inr (hblk3 i h3)
        have hval : pFull j + qr * ∑ u : Fin m, pFull u * H.adjMat u j ≤
            if blk j = 0 then p0 / cf else 1 / cf := by
          rw [hpFull_M j]
          by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
          · rw [hblk0 j hjA]; change _ ≤ p0 / cf
            rcases hjA with hj0 | hjq2
            · rw [ite_eq_left hj0]
            · rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right (by omega : ¬j.val ≤ q + 1)]; exact hp0_nn'
          · rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left (by omega : j.val ≤ q + 1)]
            by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ r
            · rw [hblk1 j hj1]; exact le_rfl
            · by_cases hj3 : j.val = q + 1
              · rw [hblk3 j hj3]; exact le_rfl
              · rw [hblk2 j hjA hj1 hj3]; exact le_rfl
        simp only [hiA, hiK, ↓reduceIte]
        rcases hblk_i with hbi | hbi <;> rw [hbi] <;> exact hval
      · have hbi2 : blk i = 2 := hblk2 i hiA (fun h => hiK (Or.inl h)) (fun h => hiK (Or.inr h))
        rw [hbi2]; simp only [hiA, hiK, ↓reduceIte]
        change (rowB j + qr * ∑ u : Fin m, rowB u * H.adjMat u j) ≤ _
        rw [show rowB j + qr * ∑ u : Fin m, rowB u * H.adjMat u j =
            (1 - d) * (pFull j + qr * ∑ u : Fin m, pFull u * H.adjMat u j) +
            d * (pLo j + qr * ∑ u : Fin m, pLo u * H.adjMat u j) from hrow_M pFull pLo (1 - d) d j]
        rw [hpFull_M j, hpLo_M j]
        by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
        · rw [hblk0 j hjA]; change _ ≤ (1 - d) * (p0 / cf) + d * (pl / cl)
          rcases hjA with hj0 | hjq2
          · simp_rw [ite_eq_left hj0]; exact le_rfl
          · have hne0 : j.val ≠ 0 := by omega
            simp_rw [ite_eq_right hne0]
            rw [ite_eq_right (by omega : ¬j.val ≤ q + 1), ite_eq_right (by dsimp only [r]; omega : ¬j.val ≤ r),
              mul_zero, mul_zero, add_zero]
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd_le1) hp0_nn') (mul_nonneg hd_nn hpl_nn')
        · have hne0 : j.val ≠ 0 := by omega
          simp_rw [ite_eq_right hne0]
          by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ r
          · rw [hblk1 j hj1]; change _ ≤ (1 - d) / cf + d / cl
            rw [ite_eq_left (by dsimp only [r] at hj1; omega : j.val ≤ q + 1), ite_eq_left hj1.2]
            exact le_of_eq (by rw [mul_one_div, mul_one_div])
          · by_cases hj3 : j.val = q + 1
            · rw [hblk3 j hj3]; change _ ≤ (1 - d) / cf
              rw [ite_eq_left (by omega : j.val ≤ q + 1),
                ite_eq_right (by dsimp only [r]; omega : ¬j.val ≤ r), mul_zero, add_zero]
              exact le_of_eq (mul_one_div _ _)
            · rw [hblk2 j hjA hj1 hj3]; change _ ≤ (1 - d) / cf
              rw [ite_eq_left (by omega : j.val ≤ q + 1),
                ite_eq_right (by dsimp only [r] at hj1 ⊢; omega : ¬j.val ≤ r), mul_zero, add_zero]
              exact le_of_eq (mul_one_div _ _)
  refine ⟨Q, Z, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only [Q, Matrix.of_apply, rowA, rowB]
    split_ifs
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le1) (hpLo_nn j)) (mul_nonneg ht_nn (heQ_nn j))
    · exact hpFull_nn j
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd_le1) (hpFull_nn j)) (mul_nonneg hd_nn (hpLo_nn j))
  · intro i; dsimp only [Q, Matrix.of_apply, rowA, rowB]
    split_ifs
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpLo_sum, heQ_sum]; ring
    · exact hpFull_sum
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpFull_sum, hpLo_sum]; ring
  · intro i j hjq1
    have h1 : pFull j = 0 := by dsimp [pFull, fqPiRaw]; rw [ite_eq_right (by omega), zero_div]
    have h2 : pLo j = 0 := by dsimp [pLo, fqPiRaw]; rw [ite_eq_right (by omega), zero_div]
    have h3 : eQ j = 0 := by dsimp [eQ]; rw [ite_eq_right (fun h => by have : j.val = q := congrArg Fin.val h; omega)]
    dsimp only [Q, Matrix.of_apply, rowA, rowB]
    split_ifs <;> simp [h1, h2, h3]
  · intro i j
    change (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) j i +
      (∑ a : Fin 1, Z a i * Z a j) ≤ omegaTwin H q i j + omegaTwin H q j i
    rw [hZsq i j]
    let zval (a : ℕ) : ℝ := if a = 0 then z0 else if a = 2 then -z2 else z1
    let omLb (a b : ℕ) : ℝ := if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 0 else 2
    have hzb : ∀ u : Fin m, z u = zval (blk u) := fun u => by
      by_cases hA : u.val = 0 ∨ q + 2 ≤ u.val
      · rw [hblk0 u hA]; dsimp only [z]; exact ite_eq_left hA
      · by_cases h1 : 1 ≤ u.val ∧ u.val ≤ r
        · rw [hblk1 u h1]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_left (Or.inl h1)]; rfl
        · by_cases h3 : u.val = q + 1
          · rw [hblk3 u h3]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_left (Or.inr h3)]; rfl
          · rw [hblk2 u hA h1 h3]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_right (by tauto)]; rfl
    have hOm_lb : omLb (blk i) (blk j) ≤ omegaTwin H q i j + omegaTwin H q j i := by
      have hnn1 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 i j).2.1
      have hnn2 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 j i).2.1
      by_cases hiA : i.val = 0 ∨ q + 2 ≤ i.val <;> by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
      · rw [hblk0 i hiA, hblk0 j hjA, hFp.2.2.1 i j hiA hjA, hFp.2.2.1 j i hjA hiA]; change (2 : ℝ) ≤ 1 + 1; norm_num
      · rw [hblk0 i hiA]
        by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ r
        · rw [hblk1 j hj1]; have h := hFp.2.2.2.2.1 i j hiA (Or.inl hj1); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
        · by_cases hj3 : j.val = q + 1
          · rw [hblk3 j hj3]; have h := hFp.2.2.2.2.1 i j hiA (Or.inr hj3); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
          · rw [hblk2 j hjA hj1 hj3]; change (0 : ℝ) ≤ _; linarith
      · rw [hblk0 j hjA]
        by_cases hi1 : 1 ≤ i.val ∧ i.val ≤ r
        · rw [hblk1 i hi1]; have h := hFp.2.2.2.2.1 j i hjA (Or.inl hi1); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
        · by_cases hi3 : i.val = q + 1
          · rw [hblk3 i hi3]; have h := hFp.2.2.2.2.1 j i hjA (Or.inr hi3); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
          · rw [hblk2 i hiA hi1 hi3]; change (0 : ℝ) ≤ _; linarith
      · have hiK : 1 ≤ i.val ∧ i.val ≤ q + 1 := by omega
        have hjK : 1 ≤ j.val ∧ j.val ≤ q + 1 := by omega
        rw [hFp.2.2.2.1 i j hiK.1 hiK.2 hjK.1 hjK.2, hFp.2.2.2.1 j i hjK.1 hjK.2 hiK.1 hiK.2]
        have hbi : blk i ≠ 0 := by dsimp only [blk]; rw [ite_eq_right hiA]; split_ifs <;> omega
        have hbj : blk j ≠ 0 := by dsimp only [blk]; rw [ite_eq_right hjA]; split_ifs <;> omega
        have hom2 : omLb (blk i) (blk j) = 2 := by dsimp only [omLb]; rw [ite_eq_right (by tauto)]
        rw [hom2]; norm_num
    have hblock := fq_even_block_dispatch (qr := qr) (p0 := p0) (cf := cf) (pl := pl) (cl := cl)
      (z0 := z0) (z1 := z1) (z2 := z2) (t := t) (x0 := x0) (d := d)
      (div_nonneg hd_nn hcl_pos.le) hdiag00 h01 h02 h03 hKK h12 h22
      (blk i) (blk j) (hblk_cases i) (hblk_cases j)
    rw [hzb i, hzb j]
    linarith only [hQM_le i j, hQM_le j i, hOm_lb, hblock]

private lemma fq_rank1_cert_odd {q : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1)
    (heqM : let m := q + 1 + (q + 1) / 2; let H := fqWitnessDigraph q hq; let eqIdx : Fin m := ⟨q, by omega⟩
      ∀ k : Fin m, (if eqIdx = k then (1 : ℝ) else 0) + (q : ℝ) * ∑ j : Fin m, (if j = eqIdx then (1 : ℝ) else 0) * H.adjMat j k =
        if k.val = q then 1 else if k.val = q + 1 then (q : ℝ) else 0) :
    let m := q + 1 + (q + 1) / 2
    let H := fqWitnessDigraph q hq
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (Z : Fin 1 → Fin m → ℝ),
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = 1) ∧
      (∀ i j : Fin m, q + 1 ≤ j.val → Q i j = 0) ∧
      (∀ i j : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i +
        (∑ a : Fin 1, Z a i * Z a j) ≤
        omegaTwin H q i j + omegaTwin H q j i) := by
  intro m H
  have hFp := fqWitnessDigraph_qfree_and_props hq
  let eqIdx : Fin m := ⟨q, by omega⟩
  let qr : ℝ := (q : ℝ)
  let rl : ℕ := q / 2
  let rh : ℕ := (q + 1) / 2
  let p0 : ℝ := fqPiRaw q (q + 1) 0
  let cf : ℝ := (qr + 1 + p0) / (qr + 1)
  let pl : ℝ := fqPiRaw q rl 0
  let cl : ℝ := ((rl : ℝ) + pl) / (qr + 1)
  let ph : ℝ := fqPiRaw q rh 0
  let ch : ℝ := ((rh : ℝ) + ph) / (qr + 1)
  let eps : ℝ := 1 - 1 / cf
  let z1 : ℝ := 1 / (2 * (qr + 1))
  let z2 : ℝ := 2 / (qr + 1)
  let t : ℝ := (2 - p0 / cf - 2 * z1) / qr
  let sh : ℝ := ch * (1 - p0 / cf - 2 * z1)
  let sl : ℝ := 1 - sh - t
  let x0 : ℝ := sl * (pl / cl) + sh * (ph / ch)
  let z0 : ℝ := 1 - x0 / 2 - x0 ^ 2 / 4
  let d : ℝ := (2 * eps + 2 * z1 * z2) / (1 / ch - 1 / cf)
  obtain ⟨hcf_pos, hcl_pos, hch_pos, ht_nn, hsh_nn, hsl_nn, hd_nn, hd_le1,
    hdiag00, h01, h02, h03, h04, hKK, h13, h33⟩ := fq_odd_block_ineqs q hq hodd
  let pFull : Fin m → ℝ := fun j => fqPiRaw q (q + 1) j.val / cf
  let pLo : Fin m → ℝ := fun j => fqPiRaw q rl j.val / cl
  let pHi : Fin m → ℝ := fun j => fqPiRaw q rh j.val / ch
  let eQ : Fin m → ℝ := fun j => if j = eqIdx then 1 else 0
  let rowA : Fin m → ℝ := fun j => sl * pLo j + sh * pHi j + t * eQ j
  let rowB : Fin m → ℝ := fun j => (1 - d) * pFull j + d * pHi j
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    if i.val = 0 ∨ q + 2 ≤ i.val then rowA j
    else if (1 ≤ i.val ∧ i.val ≤ rh) ∨ i.val = q + 1 then pFull j
    else rowB j
  let z : Fin m → ℝ := fun i =>
    if i.val = 0 ∨ q + 2 ≤ i.val then z0
    else if (1 ≤ i.val ∧ i.val ≤ rh) ∨ i.val = q + 1 then z1
    else -z2
  let Z : Fin 1 → Fin m → ℝ := fun _ i => Real.sqrt 2 * z i
  have hZsq : ∀ i j : Fin m, ∑ a : Fin 1, Z a i * Z a j = 2 * (z i * z j) := fun i j => by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Z]
    calc Real.sqrt 2 * z i * (Real.sqrt 2 * z j)
        = (Real.sqrt 2 * Real.sqrt 2) * (z i * z j) := by ring
      _ = 2 * (z i * z j) := by rw [Real.mul_self_sqrt (by norm_num)]
  have hpFull_nn : ∀ j, 0 ≤ pFull j := fun j => div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcf_pos.le
  have hpLo_nn : ∀ j, 0 ≤ pLo j := fun j => div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcl_pos.le
  have hpHi_nn : ∀ j, 0 ≤ pHi j := fun j => div_nonneg (fqPiRaw_nonneg (by omega) _ _) hch_pos.le
  have heQ_nn : ∀ j, 0 ≤ eQ j := fun j => by dsimp [eQ]; split_ifs <;> norm_num
  have hpFull_sum : ∑ j : Fin m, pFull j = 1 := by
    dsimp only [pFull]; rw [← Finset.sum_div, fqPiRaw_sum (by omega) (by omega)]
    have hcast : ((q + 1 : ℕ) : ℝ) = qr + 1 := by dsimp [qr]; push_cast; ring
    rw [hcast]; exact div_self hcf_pos.ne'
  have hpLo_sum : ∑ j : Fin m, pLo j = 1 := by
    dsimp only [pLo]; rw [← Finset.sum_div, fqPiRaw_sum (by omega) (by omega)]
    exact div_self hcl_pos.ne'
  have hpHi_sum : ∑ j : Fin m, pHi j = 1 := by
    dsimp only [pHi]; rw [← Finset.sum_div, fqPiRaw_sum (by omega) (by omega)]
    exact div_self hch_pos.ne'
  have heQ_sum : ∑ j : Fin m, eQ j = 1 := by simp [eQ]
  have hpFull_M : ∀ k : Fin m, pFull k + qr * ∑ j : Fin m, pFull j * H.adjMat j k =
      if k.val = 0 then p0 / cf else if k.val ≤ q + 1 then 1 / cf else 0 := fun k => by
    dsimp only [pFull, qr]
    have h1 : fqPiRaw q (q + 1) k.val / cf + (q : ℝ) * ∑ j : Fin m, fqPiRaw q (q + 1) j.val / cf * H.adjMat j k =
        (fqPiRaw q (q + 1) k.val + (q : ℝ) * ∑ j : Fin m, fqPiRaw q (q + 1) j.val * H.adjMat j k) / cf := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc', ← add_div]
    rw [h1, fqPiRaw_mul_M hq (by omega) le_rfl]; split_ifs <;> simp [p0]
  have hpLo_M : ∀ k : Fin m, pLo k + qr * ∑ j : Fin m, pLo j * H.adjMat j k =
      if k.val = 0 then pl / cl else if k.val ≤ rl then 1 / cl else 0 := fun k => by
    dsimp only [pLo, qr]
    have h1 : fqPiRaw q rl k.val / cl + (q : ℝ) * ∑ j : Fin m, fqPiRaw q rl j.val / cl * H.adjMat j k =
        (fqPiRaw q rl k.val + (q : ℝ) * ∑ j : Fin m, fqPiRaw q rl j.val * H.adjMat j k) / cl := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc', ← add_div]
    rw [h1, fqPiRaw_mul_M hq (by omega) (by omega)]; split_ifs <;> simp [pl]
  have hpHi_M : ∀ k : Fin m, pHi k + qr * ∑ j : Fin m, pHi j * H.adjMat j k =
      if k.val = 0 then ph / ch else if k.val ≤ rh then 1 / ch else 0 := fun k => by
    dsimp only [pHi, qr]
    have h1 : fqPiRaw q rh k.val / ch + (q : ℝ) * ∑ j : Fin m, fqPiRaw q rh j.val / ch * H.adjMat j k =
        (fqPiRaw q rh k.val + (q : ℝ) * ∑ j : Fin m, fqPiRaw q rh j.val * H.adjMat j k) / ch := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc', ← add_div]
    rw [h1, fqPiRaw_mul_M hq (by omega) (by omega)]; split_ifs <;> simp [ph]
  have heQ_M : ∀ k : Fin m, eQ k + qr * ∑ j : Fin m, eQ j * H.adjMat j k =
      if k.val = q then 1 else if k.val = q + 1 then qr else 0 := fun k => by
    have h := heqM k
    have heq_comm : (if k = eqIdx then (1 : ℝ) else 0) = if eqIdx = k then (1 : ℝ) else 0 := by
      by_cases h1 : k = eqIdx <;> simp [h1, eq_comm]
    dsimp only [eQ, qr]; rw [heq_comm]; exact h
  have hrow3_M : ∀ (f1 f2 f3 : Fin m → ℝ) (a1 a2 a3 : ℝ) (k : Fin m),
      (a1 * f1 k + a2 * f2 k + a3 * f3 k) + qr * ∑ j : Fin m, (a1 * f1 j + a2 * f2 j + a3 * f3 j) * H.adjMat j k =
      a1 * (f1 k + qr * ∑ j : Fin m, f1 j * H.adjMat j k) +
      a2 * (f2 k + qr * ∑ j : Fin m, f2 j * H.adjMat j k) +
      a3 * (f3 k + qr * ∑ j : Fin m, f3 j * H.adjMat j k) := fun f1 f2 f3 a1 a2 a3 k => by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hrow2_M : ∀ (f g : Fin m → ℝ) (a b : ℝ) (k : Fin m),
      (a * f k + b * g k) + qr * ∑ j : Fin m, (a * f j + b * g j) * H.adjMat j k =
      a * (f k + qr * ∑ j : Fin m, f j * H.adjMat j k) +
      b * (g k + qr * ∑ j : Fin m, g j * H.adjMat j k) := fun f g a b k => by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  let blk (i : Fin m) : ℕ :=
    if i.val = 0 ∨ q + 2 ≤ i.val then 0
    else if 1 ≤ i.val ∧ i.val ≤ rl then 1
    else if i.val = rh then 2
    else if i.val = q + 1 then 4
    else 3
  have hblk0 : ∀ u : Fin m, (u.val = 0 ∨ q + 2 ≤ u.val) → blk u = 0 := fun u h => by
    dsimp only [blk]; exact ite_eq_left h
  have hblk1 : ∀ u : Fin m, (1 ≤ u.val ∧ u.val ≤ rl) → blk u = 1 := fun u h => by
    dsimp only [blk]; rw [ite_eq_right (by dsimp only [rl] at h; omega), ite_eq_left h]
  have hblk2 : ∀ u : Fin m, u.val = rh → blk u = 2 := fun u h => by
    dsimp only [blk]; rw [ite_eq_right (by dsimp only [rh] at h; omega),
      ite_eq_right (by dsimp only [rl, rh] at h ⊢; omega), ite_eq_left h]
  have hblk4 : ∀ u : Fin m, u.val = q + 1 → blk u = 4 := fun u h => by
    dsimp only [blk]; rw [ite_eq_right (by omega), ite_eq_right (by dsimp only [rl]; omega),
      ite_eq_right (by dsimp only [rh]; omega), ite_eq_left h]
  have hblk3 : ∀ u : Fin m, ¬(u.val = 0 ∨ q + 2 ≤ u.val) → ¬(1 ≤ u.val ∧ u.val ≤ rl) →
      u.val ≠ rh → u.val ≠ q + 1 → blk u = 3 := fun u hA h1 h2 h4 => by
    dsimp only [blk]; rw [ite_eq_right hA, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
  have hblk_cases : ∀ u : Fin m, blk u = 0 ∨ blk u = 1 ∨ blk u = 2 ∨ blk u = 3 ∨ blk u = 4 := fun u => by
    by_cases hA : u.val = 0 ∨ q + 2 ≤ u.val
    · exact Or.inl (hblk0 u hA)
    · by_cases h1 : 1 ≤ u.val ∧ u.val ≤ rl
      · exact Or.inr (Or.inl (hblk1 u h1))
      · by_cases h2 : u.val = rh
        · exact Or.inr (Or.inr (Or.inl (hblk2 u h2)))
        · by_cases h4 : u.val = q + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hblk4 u h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hblk3 u hA h1 h2 h4))))
  let bm (a b : ℕ) : ℝ :=
    if a = 0 then (if b = 0 then x0 else if b = 1 then sl / cl + sh / ch else if b = 2 then sh / ch else if b = 3 then t else qr * t)
    else if a = 3 then (if b = 0 then (1 - d) * (p0 / cf) + d * (ph / ch) else if b = 1 ∨ b = 2 then (1 - d) / cf + d / ch else (1 - d) / cf)
    else if b = 0 then p0 / cf else 1 / cf
  have hQM_le : ∀ i j : Fin m,
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j ≤ bm (blk i) (blk j) := fun i j => by
    rw [qMul_one_add_qAdj_apply]
    have hQrow_eq : ∀ u : Fin m, Q i u =
        if i.val = 0 ∨ q + 2 ≤ i.val then rowA u
        else if (1 ≤ i.val ∧ i.val ≤ rh) ∨ i.val = q + 1 then pFull u
        else rowB u := fun _ => rfl
    simp_rw [hQrow_eq]
    have hp0_nn' : 0 ≤ p0 / cf := div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcf_pos.le
    have hpl_nn' : 0 ≤ pl / cl := div_nonneg (fqPiRaw_nonneg (by omega) _ _) hcl_pos.le
    have hph_nn' : 0 ≤ ph / ch := div_nonneg (fqPiRaw_nonneg (by omega) _ _) hch_pos.le
    by_cases hiA : i.val = 0 ∨ q + 2 ≤ i.val
    · rw [hblk0 i hiA]; simp only [hiA, ↓reduceIte]
      change (rowA j + qr * ∑ u : Fin m, rowA u * H.adjMat u j) ≤ _
      rw [show rowA j + qr * ∑ u : Fin m, rowA u * H.adjMat u j =
          sl * (pLo j + qr * ∑ u : Fin m, pLo u * H.adjMat u j) +
          sh * (pHi j + qr * ∑ u : Fin m, pHi u * H.adjMat u j) +
          t * (eQ j + qr * ∑ u : Fin m, eQ u * H.adjMat u j) from hrow3_M pLo pHi eQ sl sh t j]
      rw [hpLo_M j, hpHi_M j, heQ_M j]
      by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
      · rw [hblk0 j hjA]; change _ ≤ sl * (pl / cl) + sh * (ph / ch)
        rcases hjA with hj0 | hjq2
        · simp_rw [ite_eq_left hj0]
          rw [ite_eq_right (by omega : j.val ≠ q), ite_eq_right (by omega : j.val ≠ q + 1), mul_zero, add_zero]
        · have hne0 : j.val ≠ 0 := by omega
          simp_rw [ite_eq_right hne0]
          rw [ite_eq_right (by dsimp only [rl]; omega : ¬j.val ≤ rl),
            ite_eq_right (by dsimp only [rh]; omega : ¬j.val ≤ rh),
            ite_eq_right (by omega : j.val ≠ q), ite_eq_right (by omega : j.val ≠ q + 1),
            mul_zero, mul_zero, mul_zero, add_zero, add_zero]
          exact add_nonneg (mul_nonneg hsl_nn hpl_nn') (mul_nonneg hsh_nn hph_nn')
      · have hne0 : j.val ≠ 0 := by omega
        simp_rw [ite_eq_right hne0]
        by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ rl
        · rw [hblk1 j hj1]; change _ ≤ sl / cl + sh / ch
          rw [ite_eq_left hj1.2, ite_eq_left (by dsimp only [rl, rh] at hj1 ⊢; omega : j.val ≤ rh),
            ite_eq_right (by dsimp only [rl] at hj1; omega : j.val ≠ q),
            ite_eq_right (by dsimp only [rl] at hj1; omega : j.val ≠ q + 1), mul_zero, add_zero]
          exact le_of_eq (by rw [mul_one_div, mul_one_div])
        · by_cases hj2 : j.val = rh
          · rw [hblk2 j hj2]; change _ ≤ sh / ch
            rw [ite_eq_right (by dsimp only [rl, rh] at hj2 ⊢; omega : ¬j.val ≤ rl),
              ite_eq_left (le_of_eq hj2 : j.val ≤ rh),
              ite_eq_right (by dsimp only [rh] at hj2; omega : j.val ≠ q),
              ite_eq_right (by dsimp only [rh] at hj2; omega : j.val ≠ q + 1),
              mul_zero, zero_add, mul_zero, add_zero]
            exact le_of_eq (mul_one_div _ _)
          · by_cases hj4 : j.val = q + 1
            · rw [hblk4 j hj4]; change _ ≤ qr * t
              rw [ite_eq_right (by dsimp only [rl]; omega : ¬j.val ≤ rl),
                ite_eq_right (by dsimp only [rh]; omega : ¬j.val ≤ rh),
                ite_eq_right (by omega : j.val ≠ q), ite_eq_left hj4,
                mul_zero, mul_zero, add_zero, zero_add]
              exact le_of_eq (mul_comm _ _)
            · rw [hblk3 j hjA hj1 hj2 hj4]; change _ ≤ t
              rw [ite_eq_right (by dsimp only [rl] at hj1 ⊢; omega : ¬j.val ≤ rl),
                ite_eq_right (by dsimp only [rl, rh] at hj1 hj2 ⊢; omega : ¬j.val ≤ rh),
                mul_zero, mul_zero, add_zero, zero_add]
              by_cases hjq : j.val = q
              · rw [ite_eq_left hjq, mul_one]
              · rw [ite_eq_right hjq, ite_eq_right hj4, mul_zero]; exact ht_nn
    · by_cases hiK : (1 ≤ i.val ∧ i.val ≤ rh) ∨ i.val = q + 1
      · have hblk_i : blk i = 1 ∨ blk i = 2 ∨ blk i = 4 := by
          rcases hiK with ⟨h1, h2⟩ | h4
          · by_cases hrl : i.val ≤ rl
            · exact Or.inl (hblk1 i ⟨h1, hrl⟩)
            · exact Or.inr (Or.inl (hblk2 i (by dsimp only [rl, rh] at h2 hrl ⊢; omega)))
          · exact Or.inr (Or.inr (hblk4 i h4))
        have hval : pFull j + qr * ∑ u : Fin m, pFull u * H.adjMat u j ≤
            if blk j = 0 then p0 / cf else 1 / cf := by
          rw [hpFull_M j]
          by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
          · rw [hblk0 j hjA]; change _ ≤ p0 / cf
            rcases hjA with hj0 | hjq2
            · rw [ite_eq_left hj0]
            · rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_right (by omega : ¬j.val ≤ q + 1)]; exact hp0_nn'
          · rw [ite_eq_right (by omega : j.val ≠ 0), ite_eq_left (by omega : j.val ≤ q + 1)]
            by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ rl
            · rw [hblk1 j hj1]; exact le_rfl
            · by_cases hj2 : j.val = rh
              · rw [hblk2 j hj2]; exact le_rfl
              · by_cases hj4 : j.val = q + 1
                · rw [hblk4 j hj4]; exact le_rfl
                · rw [hblk3 j hjA hj1 hj2 hj4]; exact le_rfl
        simp only [hiA, hiK, ↓reduceIte]
        rcases hblk_i with hbi | hbi | hbi <;> rw [hbi] <;> exact hval
      · have hbi3 : blk i = 3 := hblk3 i hiA (fun h => hiK (Or.inl ⟨h.1, by dsimp only [rl, rh] at h ⊢; omega⟩))
          (fun h => hiK (Or.inl ⟨by dsimp only [rh] at h; omega, le_of_eq h⟩)) (fun h => hiK (Or.inr h))
        rw [hbi3]; simp only [hiA, hiK, ↓reduceIte]
        change (rowB j + qr * ∑ u : Fin m, rowB u * H.adjMat u j) ≤ _
        rw [show rowB j + qr * ∑ u : Fin m, rowB u * H.adjMat u j =
            (1 - d) * (pFull j + qr * ∑ u : Fin m, pFull u * H.adjMat u j) +
            d * (pHi j + qr * ∑ u : Fin m, pHi u * H.adjMat u j) from hrow2_M pFull pHi (1 - d) d j]
        rw [hpFull_M j, hpHi_M j]
        by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
        · rw [hblk0 j hjA]; change _ ≤ (1 - d) * (p0 / cf) + d * (ph / ch)
          rcases hjA with hj0 | hjq2
          · simp_rw [ite_eq_left hj0]; exact le_rfl
          · have hne0 : j.val ≠ 0 := by omega
            simp_rw [ite_eq_right hne0]
            rw [ite_eq_right (by omega : ¬j.val ≤ q + 1), ite_eq_right (by dsimp only [rh]; omega : ¬j.val ≤ rh),
              mul_zero, mul_zero, add_zero]
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd_le1) hp0_nn') (mul_nonneg hd_nn hph_nn')
        · have hne0 : j.val ≠ 0 := by omega
          simp_rw [ite_eq_right hne0]
          by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ rl
          · rw [hblk1 j hj1]; change _ ≤ (1 - d) / cf + d / ch
            rw [ite_eq_left (by dsimp only [rl] at hj1; omega : j.val ≤ q + 1),
              ite_eq_left (by dsimp only [rl, rh] at hj1 ⊢; omega : j.val ≤ rh)]
            exact le_of_eq (by rw [mul_one_div, mul_one_div])
          · by_cases hj2 : j.val = rh
            · rw [hblk2 j hj2]; change _ ≤ (1 - d) / cf + d / ch
              rw [ite_eq_left (by dsimp only [rh] at hj2; omega : j.val ≤ q + 1),
                ite_eq_left (le_of_eq hj2 : j.val ≤ rh)]
              exact le_of_eq (by rw [mul_one_div, mul_one_div])
            · by_cases hj4 : j.val = q + 1
              · rw [hblk4 j hj4]; change _ ≤ (1 - d) / cf
                rw [ite_eq_left (by omega : j.val ≤ q + 1),
                  ite_eq_right (by dsimp only [rh]; omega : ¬j.val ≤ rh), mul_zero, add_zero]
                exact le_of_eq (mul_one_div _ _)
              · rw [hblk3 j hjA hj1 hj2 hj4]; change _ ≤ (1 - d) / cf
                rw [ite_eq_left (by omega : j.val ≤ q + 1),
                  ite_eq_right (by dsimp only [rl, rh] at hj1 hj2 ⊢; omega : ¬j.val ≤ rh), mul_zero, add_zero]
                exact le_of_eq (mul_one_div _ _)
  refine ⟨Q, Z, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only [Q, Matrix.of_apply, rowA, rowB]
    split_ifs
    · exact add_nonneg (add_nonneg (mul_nonneg hsl_nn (hpLo_nn j)) (mul_nonneg hsh_nn (hpHi_nn j)))
        (mul_nonneg ht_nn (heQ_nn j))
    · exact hpFull_nn j
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd_le1) (hpFull_nn j)) (mul_nonneg hd_nn (hpHi_nn j))
  · intro i; dsimp only [Q, Matrix.of_apply, rowA, rowB]
    split_ifs
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpLo_sum, hpHi_sum, heQ_sum]; dsimp only [sl]; ring
    · exact hpFull_sum
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpFull_sum, hpHi_sum]; ring
  · intro i j hjq1
    have h1 : pFull j = 0 := by dsimp [pFull, fqPiRaw]; rw [ite_eq_right (by omega), zero_div]
    have h2 : pLo j = 0 := by dsimp [pLo, fqPiRaw]; rw [ite_eq_right (by omega), zero_div]
    have h3 : pHi j = 0 := by dsimp [pHi, fqPiRaw]; rw [ite_eq_right (by omega), zero_div]
    have h4 : eQ j = 0 := by dsimp [eQ]; rw [ite_eq_right (fun h => by have : j.val = q := congrArg Fin.val h; omega)]
    dsimp only [Q, Matrix.of_apply, rowA, rowB]
    split_ifs <;> simp [h1, h2, h3, h4]
  · intro i j
    change (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) j i +
      (∑ a : Fin 1, Z a i * Z a j) ≤ omegaTwin H q i j + omegaTwin H q j i
    rw [hZsq i j]
    let zval (a : ℕ) : ℝ := if a = 0 then z0 else if a = 3 then -z2 else z1
    let omLb (a b : ℕ) : ℝ :=
      if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then 0
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1
      else 2
    have hzb : ∀ u : Fin m, z u = zval (blk u) := fun u => by
      by_cases hA : u.val = 0 ∨ q + 2 ≤ u.val
      · rw [hblk0 u hA]; dsimp only [z]; exact ite_eq_left hA
      · by_cases h1 : 1 ≤ u.val ∧ u.val ≤ rl
        · rw [hblk1 u h1]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_left (Or.inl ⟨h1.1, by dsimp only [rl, rh] at h1 ⊢; omega⟩)]; rfl
        · by_cases h2 : u.val = rh
          · rw [hblk2 u h2]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_left (Or.inl ⟨by dsimp only [rh] at h2; omega, le_of_eq h2⟩)]; rfl
          · by_cases h4 : u.val = q + 1
            · rw [hblk4 u h4]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_left (Or.inr h4)]; rfl
            · rw [hblk3 u hA h1 h2 h4]; dsimp only [z]; rw [ite_eq_right hA, ite_eq_right (by dsimp only [rl, rh] at h1 h2 ⊢; omega)]; rfl
    have hOm_lb : omLb (blk i) (blk j) ≤ omegaTwin H q i j + omegaTwin H q j i := by
      have hnn1 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 i j).2.1
      have hnn2 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 j i).2.1
      by_cases hiA : i.val = 0 ∨ q + 2 ≤ i.val <;> by_cases hjA : j.val = 0 ∨ q + 2 ≤ j.val
      · rw [hblk0 i hiA, hblk0 j hjA, hFp.2.2.1 i j hiA hjA, hFp.2.2.1 j i hjA hiA]; change (2 : ℝ) ≤ 1 + 1; norm_num
      · rw [hblk0 i hiA]
        by_cases hj1 : 1 ≤ j.val ∧ j.val ≤ rl
        · rw [hblk1 j hj1]; have h := hFp.2.2.2.2.1 i j hiA (Or.inl hj1); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
        · by_cases hj2 : j.val = rh
          · rw [hblk2 j hj2]; change (1 : ℝ) ≤ _; have h := hFp.2.2.2.2.2 hodd i j hiA hj2; linarith
          · by_cases hj4 : j.val = q + 1
            · rw [hblk4 j hj4]; have h := hFp.2.2.2.2.1 i j hiA (Or.inr hj4); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
            · rw [hblk3 j hjA hj1 hj2 hj4]; change (0 : ℝ) ≤ _; linarith
      · rw [hblk0 j hjA]
        by_cases hi1 : 1 ≤ i.val ∧ i.val ≤ rl
        · rw [hblk1 i hi1]; have h := hFp.2.2.2.2.1 j i hjA (Or.inl hi1); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
        · by_cases hi2 : i.val = rh
          · rw [hblk2 i hi2]; change (1 : ℝ) ≤ _; have h := hFp.2.2.2.2.2 hodd j i hjA hi2; linarith
          · by_cases hi4 : i.val = q + 1
            · rw [hblk4 i hi4]; have h := hFp.2.2.2.2.1 j i hjA (Or.inr hi4); rw [h.1, h.2]; change (2 : ℝ) ≤ 1 + 1; norm_num
            · rw [hblk3 i hiA hi1 hi2 hi4]; change (0 : ℝ) ≤ _; linarith
      · have hiK : 1 ≤ i.val ∧ i.val ≤ q + 1 := by omega
        have hjK : 1 ≤ j.val ∧ j.val ≤ q + 1 := by omega
        rw [hFp.2.2.2.1 i j hiK.1 hiK.2 hjK.1 hjK.2, hFp.2.2.2.1 j i hjK.1 hjK.2 hiK.1 hiK.2]
        have hbi : blk i ≠ 0 := by dsimp only [blk]; rw [ite_eq_right hiA]; split_ifs <;> omega
        have hbj : blk j ≠ 0 := by dsimp only [blk]; rw [ite_eq_right hjA]; split_ifs <;> omega
        have hom2 : omLb (blk i) (blk j) = 2 := by dsimp only [omLb]; rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
        rw [hom2]; norm_num
    have hblock := fq_odd_block_dispatch (qr := qr) (p0 := p0) (cf := cf) (cl := cl) (ph := ph) (ch := ch)
      (z0 := z0) (z1 := z1) (z2 := z2) (t := t) (sh := sh) (sl := sl) (x0 := x0) (d := d)
      (div_nonneg hd_nn hch_pos.le) hdiag00 h01 h02 h03 h04 hKK h13 h33
      (blk i) (blk j) (hblk_cases i) (hblk_cases j)
    rw [hzb i, hzb j]
    linarith only [hQM_le i j, hQM_le j i, hOm_lb, hblock]

/-- **100% Symbolic All-`q` (`∀ q ≥ 3`) Rank-1 `(MASTER-DNN)` Closure of `F_q` (`W16-S2` Thm 2.1B):**
    For EVERY integer `q ≥ 3` (BOTH even and odd!), the minimal `(q + 1 + ⌈q/2⌉)`-vertex `QFree(q)`
    `(MASTER-Q)`-floor witness `F_q = fqWitnessDigraph q hq`:
    1. Is `QFree(q)` with `δ⁺(F_q) ≥ 1`;
    2. Admits an explicit closed-form rational **Rank-1** `(MASTER-DNN)` certificate `(Q, Z)` at
       level `c = 1` (`HasMasterDNNCertOfRank (fqWitnessDigraph q hq) q 1 1`);
    3. Satisfies the exact zero-chord-column port property `Q i j = 0` for ALL `j.val ≥ q + 1`! -/
theorem masterDNN_allQ_rank1_Fq_closure {q : ℕ} (hq : 3 ≤ q) :
    let m := q + 1 + (q + 1) / 2
    let H := fqWitnessDigraph q hq
    ¬H.hasDirectedCycleLe q ∧
    (∀ i : Fin m, (H.outNbrs i).Nonempty) ∧
    (∃ (Q : Matrix (Fin m) (Fin m) ℝ) (Z : Fin 1 → Fin m → ℝ),
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = 1) ∧
      (∀ i j : Fin m, q + 1 ≤ j.val → Q i j = 0) ∧
      (∀ i j : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i +
        (∑ a : Fin 1, Z a i * Z a j) ≤
        omegaTwin H q i j + omegaTwin H q j i)) ∧
    HasMasterDNNCertOfRank H q 1 1 := by
  intro m H
  have hFp := fqWitnessDigraph_qfree_and_props hq
  let eqIdx : Fin m := ⟨q, by omega⟩
  have heqM : ∀ k : Fin m,
      (if eqIdx = k then (1 : ℝ) else 0) + (q : ℝ) * ∑ j : Fin m, (if j = eqIdx then (1 : ℝ) else 0) * H.adjMat j k =
      if k.val = q then 1 else if k.val = q + 1 then (q : ℝ) else 0 := fun k => by
    have hsum : ∑ j : Fin m, (if j = eqIdx then (1 : ℝ) else 0) * H.adjMat j k = H.adjMat eqIdx k := by
      simp [Finset.sum_ite_eq']
    rw [hsum]
    have hadj : H.adj eqIdx k = decide (k.val = q + 1) := by
      simp only [H, fqWitnessDigraph, eqIdx]
      have hmod : (q + 1) % m = q + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases hk : k.val = q + 1
      · simp [hk]
      · simp [hk, show ¬(q + 1 = k.val) by omega]
    by_cases hkq : k.val = q
    · have h1 : eqIdx = k := Fin.ext hkq.symm
      rw [OrientedDigraph.adjMat, Matrix.of_apply, hadj]
      simp [h1, hkq]
    · have h1 : eqIdx ≠ k := fun h => hkq (congrArg Fin.val h).symm
      rw [ite_eq_right h1, ite_eq_right hkq, zero_add]
      by_cases hkq1 : k.val = q + 1
      · simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj, hkq1]
      · simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj, hkq1]
  suffices hcert : ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (Z : Fin 1 → Fin m → ℝ),
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = 1) ∧
      (∀ i j : Fin m, q + 1 ≤ j.val → Q i j = 0) ∧
      (∀ i j : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i +
        (∑ a : Fin 1, Z a i * Z a j) ≤
        omegaTwin H q i j + omegaTwin H q j i) by
    obtain ⟨Q, Z, h1, h2, h3, h4⟩ := hcert
    exact ⟨hFp.1, hFp.2.1, ⟨Q, Z, h1, h2, h3, h4⟩, ⟨Q, Z, h1, h2, h4⟩⟩
  by_cases heven : q % 2 = 0
  · exact fq_rank1_cert_even hq heven heqM
  · exact fq_rank1_cert_odd hq (by omega) heqM

/-! ### Rankin's Obtuse-Cone Lemma & All-`q` Unbounded-Rank Separation (`W16-S2` Thm 2.1C) -/

private lemma rankin_obtuseCone_aux : ∀ (d : ℕ) {k : ℕ} (v : Fin k → Fin d → ℝ),
    (∀ a : Fin k, ∃ t : Fin d, v a t ≠ 0) →
    (∀ a b : Fin k, a ≠ b → ∑ t : Fin d, v a t * v b t ≤ 0) →
    k ≤ 2 * d := fun d => by
  induction d with
  | zero =>
      intro k v hnz _
      by_cases hk : k = 0
      · omega
      · obtain ⟨t, _⟩ := hnz ⟨0, Nat.pos_of_ne_zero hk⟩
        exact Fin.elim0 t
  | succ d ih =>
      intro k v hnz hobt
      by_cases hk2 : k ≤ 2
      · omega
      · -- Pick `a0 = ⟨0, _⟩`, let `norm2 = ∑ t, (v a0 t)^2 > 0`.
        -- Orthogonal projection onto `(v a0)^⊥` is isomorphic to `ℝ^d` via picking a nonzero coordinate `t0` of `v a0`!
        let a0 : Fin k := ⟨0, by omega⟩
        obtain ⟨t0, ht0⟩ := hnz a0
        let N0 : ℝ := ∑ t : Fin (d + 1), (v a0 t) ^ 2
        have hN0_pos : 0 < N0 :=
          Finset.sum_pos' (fun t _ => sq_nonneg _) ⟨t0, Finset.mem_univ _, sq_pos_of_ne_zero ht0⟩
        -- Projection of `v a` orthogonal to `v a0`: `w a t := v a t - (⟨v a, v a0⟩ / N0) * v a0 t`
        let ip (a : Fin k) : ℝ := ∑ t : Fin (d + 1), v a t * v a0 t
        let w (a : Fin k) (t : Fin (d + 1)) : ℝ := v a t - (ip a / N0) * v a0 t
        have hw_orth : ∀ a : Fin k, ∑ t : Fin (d + 1), w a t * v a0 t = 0 := fun a => by
          simp only [w, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          have hsq : ∑ t : Fin (d + 1), v a0 t * v a0 t = N0 :=
            Finset.sum_congr rfl fun t _ => (sq _).symm
          rw [hsq, div_mul_cancel₀ _ hN0_pos.ne']; dsimp [ip]; ring
        have hw_ip : ∀ a b : Fin k,
            ∑ t : Fin (d + 1), w a t * w b t =
            (∑ t : Fin (d + 1), v a t * v b t) - ip a * ip b / N0 := fun a b => by
          have hexp : ∀ t : Fin (d + 1), w a t * w b t =
              v a t * v b t - (ip a / N0) * (v a0 t * v b t) - (ip b / N0) * (v a t * v a0 t) +
              (ip a / N0) * (ip b / N0) * (v a0 t) ^ 2 := fun t => by dsimp [w]; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 : ∑ t : Fin (d + 1), v a0 t * v b t = ip b :=
            Finset.sum_congr rfl fun t _ => mul_comm _ _
          have h2 : ∑ t : Fin (d + 1), v a t * v a0 t = ip a := rfl
          have h3 : ∑ t : Fin (d + 1), (v a0 t) ^ 2 = N0 := rfl
          rw [h1, h2, h3]; field_simp [hN0_pos.ne']; ring
        -- At most ONE `a ≠ a0` can have `w a = 0` (because two distinct `a, b ≠ a0` with `w a = w b = 0`
        -- are both strictly negative multiples of `v a0`, hence have `⟨v a, v b⟩ > 0`!).
        let S : Finset (Fin k) := Finset.univ.filter fun a => a ≠ a0 ∧ ∃ t : Fin (d + 1), w a t ≠ 0
        have hzero_atmost1 : (Finset.univ.filter fun a : Fin k => a ≠ a0 ∧ ∀ t, w a t = 0).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          obtain ⟨ha0, hwa⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨hb0, hwb⟩ := (Finset.mem_filter.mp hb).2
          by_contra hab
          have hva : ∀ t, v a t = (ip a / N0) * v a0 t := fun t => sub_eq_zero.mp (hwa t)
          have hvb : ∀ t, v b t = (ip b / N0) * v a0 t := fun t => sub_eq_zero.mp (hwb t)
          have hipa_neg : ip a < 0 := by
            have hle : ip a ≤ 0 := hobt a a0 ha0
            have hne : ip a ≠ 0 := by
              intro h0; obtain ⟨t, hvt⟩ := hnz a
              exact hvt (by rw [hva t, h0, zero_div, zero_mul])
            exact lt_of_le_of_ne hle hne
          have hipb_neg : ip b < 0 := by
            have hle : ip b ≤ 0 := hobt b a0 hb0
            have hne : ip b ≠ 0 := by
              intro h0; obtain ⟨t, hvt⟩ := hnz b
              exact hvt (by rw [hvb t, h0, zero_div, zero_mul])
            exact lt_of_le_of_ne hle hne
          have hpos : 0 < ∑ t : Fin (d + 1), v a t * v b t := by
            have hrew : ∑ t : Fin (d + 1), v a t * v b t = (ip a / N0) * (ip b / N0) * N0 := by
              simp_rw [hva, hvb]
              have h1 : ∀ t, (ip a / N0) * v a0 t * ((ip b / N0) * v a0 t) =
                  ((ip a / N0) * (ip b / N0)) * (v a0 t) ^ 2 := fun t => by ring
              simp_rw [h1, ← Finset.mul_sum]; rfl
            rw [hrew]
            exact mul_pos (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hipa_neg hN0_pos) (div_neg_of_neg_of_pos hipb_neg hN0_pos)) hN0_pos
          linarith [hobt a b hab]
        have hScard : k - 2 ≤ S.card := by
          have hunion : Finset.univ =
              ({a0} : Finset (Fin k)) ∪ (Finset.univ.filter fun a => a ≠ a0 ∧ ∀ t, w a t = 0) ∪ S := by
            ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              true_and, S, true_iff]
            by_cases h1 : a = a0
            · exact Or.inl (Or.inl h1)
            · by_cases h2 : ∀ t, w a t = 0
              · exact Or.inl (Or.inr ⟨h1, h2⟩)
              · push Not at h2; exact Or.inr ⟨h1, h2⟩
          have hle := Finset.card_union_le ({a0} ∪ Finset.univ.filter fun a => a ≠ a0 ∧ ∀ t, w a t = 0) S
          have hle2 := Finset.card_union_le ({a0} : Finset (Fin k)) (Finset.univ.filter fun a => a ≠ a0 ∧ ∀ t, w a t = 0)
          rw [← hunion, Finset.card_univ, Fintype.card_fin] at hle
          simp only [Finset.card_singleton] at hle2
          omega
        -- Isometric linear isomorphism from `(v a0)^⊥` to `ℝ^d`!
        -- Wait: we only need inner-product preservation on `span{w a}`!
        -- Let `e_r : Fin (d+1) → ℝ` (`r : Fin d`) be an explicit isometric coordinate frame on `(v a0)^⊥`?
        -- Even simpler: **Householder reflection `H` sending `u = v a0 / √N0` to `e_{t0}`!**
        -- Check that!! Let `u t := v a0 t / √N0` (`∑ u_t^2 = 1`).
        -- Let `s : ℝ := if 0 ≤ u t0 then 1 else -1`, and `r t := u t + (if t = t0 then s else 0)`!
        -- Then `∑ r_t^2 = ∑ u_t^2 + 2 s u_{t0} + 1 = 2 * (1 + |u_{t0}|) ≥ 2 > 0`!
        -- Let `H(x)_t := x_t - (2 * ⟨r, x⟩ / ‖r‖^2) * r_t`!
        -- Check 2 lines: (1) `⟨H(x), H(y)⟩ = ⟨x, y⟩` for ALL `x, y`!
        -- (2) `H(u)_t = -s * δ_{t, t0}`!
        -- Therefore for every `x ⊥ u` (like `w a`!), `H(w a)_{t0} = -s * ⟨H(w a), H(u)⟩ = -s * ⟨w a, u⟩ = 0`!
        -- Drop coordinate `t0` (`Fin d ↪ Fin (d+1)` via `t0.succAbove`) → `w' a : Fin d → ℝ`
        -- has **EXACT SAME INNER PRODUCTS** `⟨w' a, w' b⟩ = ⟨w a, w b⟩`!!
        -- OH MY GOD, HOUSEHOLDER REFLECTION IS 15 LINES OF PURE RING ARITHMETIC!!
        let sqN : ℝ := Real.sqrt N0
        have hsqN_pos : 0 < sqN := Real.sqrt_pos.mpr hN0_pos
        let u : Fin (d + 1) → ℝ := fun t => v a0 t / sqN
        have hu_norm : ∑ t : Fin (d + 1), (u t) ^ 2 = 1 := by
          dsimp only [u]; simp_rw [div_pow, ← Finset.sum_div]
          rw [Real.sq_sqrt hN0_pos.le]; exact div_self hN0_pos.ne'
        let sgn : ℝ := if 0 ≤ u t0 then 1 else -1
        have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        have hsgn_u : 0 ≤ sgn * u t0 := by dsimp [sgn]; split_ifs with h <;> linarith
        let r : Fin (d + 1) → ℝ := fun t => u t + if t = t0 then sgn else 0
        let R2 : ℝ := ∑ t : Fin (d + 1), (r t) ^ 2
        have hR2_eq : R2 = 2 * (1 + sgn * u t0) := by
          dsimp only [R2, r]
          have hexp : ∀ t : Fin (d + 1), (u t + if t = t0 then sgn else 0) ^ 2 =
              (u t) ^ 2 + (if t = t0 then 2 * sgn * u t0 + sgn ^ 2 else 0) := fun t => by
            split_ifs with ht
            · subst ht; ring
            · ring
          simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hu_norm, hsgn_sq]; ring
        have hR2_pos : 0 < R2 := by rw [hR2_eq]; linarith
        let Href (x : Fin (d + 1) → ℝ) (t : Fin (d + 1)) : ℝ :=
          x t - (2 * (∑ j : Fin (d + 1), r j * x j) / R2) * r t
        have hHref_ip : ∀ x y : Fin (d + 1) → ℝ,
            ∑ t : Fin (d + 1), Href x t * Href y t = ∑ t : Fin (d + 1), x t * y t := fun x y => by
          set rx := ∑ j : Fin (d + 1), r j * x j
          set ry := ∑ j : Fin (d + 1), r j * y j
          have hexp : ∀ t, Href x t * Href y t =
              x t * y t - (2 * rx / R2) * (r t * y t) - (2 * ry / R2) * (r t * x t) +
              (2 * rx / R2) * (2 * ry / R2) * (r t) ^ 2 := fun t => by dsimp [Href]; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 : ∑ t : Fin (d + 1), r t * y t = ry := rfl
          have h2 : ∑ t : Fin (d + 1), r t * x t = rx := rfl
          have h3 : ∑ t : Fin (d + 1), (r t) ^ 2 = R2 := rfl
          rw [h1, h2, h3]; field_simp [hR2_pos.ne']; ring
        have hHref_u : ∀ t : Fin (d + 1), Href u t = if t = t0 then -sgn else 0 := fun t => by
          have hru : ∑ j : Fin (d + 1), r j * u j = 1 + sgn * u t0 := by
            have hexp : ∀ j : Fin (d + 1), r j * u j = (u j) ^ 2 + if j = t0 then sgn * u t0 else 0 := fun j => by
              dsimp [r]; split_ifs with hj
              · subst hj; ring
              · ring
            simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hu_norm]
          dsimp only [Href]; rw [hru, hR2_eq]
          have hne : 1 + sgn * u t0 ≠ 0 := by linarith
          have hfac : 2 * (1 + sgn * u t0) / (2 * (1 + sgn * u t0)) = 1 := div_self (by linarith)
          rw [hfac, one_mul]; dsimp only [r]; split_ifs <;> ring
        have hHref_w_t0 : ∀ a : Fin k, Href (w a) t0 = 0 := fun a => by
          have h1 : ∑ t : Fin (d + 1), Href (w a) t * Href u t = ∑ t : Fin (d + 1), w a t * u t :=
            hHref_ip (w a) u
          have hL : ∑ t : Fin (d + 1), Href (w a) t * Href u t = -sgn * Href (w a) t0 := by
            simp only [hHref_u, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          have hR : ∑ t : Fin (d + 1), w a t * u t = 0 := by
            dsimp only [u]; simp_rw [mul_div_assoc', ← Finset.sum_div, hw_orth a, zero_div]
          rw [hL, hR] at h1
          have hsgn_ne : -sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
          exact (mul_eq_zero.mp h1).resolve_left hsgn_ne
        -- Now index `S` by `Fin S.card` and drop coordinate `t0` via `t0.succAbove`!
        let eS := S.equivFin.symm
        let v' : Fin S.card → Fin d → ℝ := fun i j => Href (w (eS i).1) (t0.succAbove j)
        have hv'_ip : ∀ i j : Fin S.card,
            ∑ t : Fin d, v' i t * v' j t = ∑ t : Fin (d + 1), w (eS i).1 t * w (eS j).1 t := fun i j => by
          rw [← hHref_ip (w (eS i).1) (w (eS j).1)]
          rw [Fin.sum_univ_succAbove _ t0, hHref_w_t0 (eS i).1, zero_mul, zero_add]
        have hv'_nz : ∀ i : Fin S.card, ∃ t : Fin d, v' i t ≠ 0 := fun i => by
          by_contra hall; push Not at hall
          have hsum0 : ∑ t : Fin (d + 1), (w (eS i).1 t) ^ 2 = 0 := by
            have := hv'_ip i i
            simp_rw [hall, zero_mul, Finset.sum_const_zero] at this
            simpa only [sq] using this.symm
          obtain ⟨t, hwt⟩ := (Finset.mem_filter.mp (eS i).2).2.2
          have hpos : 0 < ∑ t : Fin (d + 1), (w (eS i).1 t) ^ 2 :=
            Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨t, Finset.mem_univ _, sq_pos_of_ne_zero hwt⟩
          linarith
        have hv'_obt : ∀ i j : Fin S.card, i ≠ j → ∑ t : Fin d, v' i t * v' j t ≤ 0 := fun i j hij => by
          rw [hv'_ip i j, hw_ip]
          have hne : (eS i).1 ≠ (eS j).1 := fun h => hij (eS.injective (Subtype.ext h))
          have hi0 : (eS i).1 ≠ a0 := (Finset.mem_filter.mp (eS i).2).2.1
          have hj0 : (eS j).1 ≠ a0 := (Finset.mem_filter.mp (eS j).2).2.1
          have h1 : ∑ t : Fin (d + 1), v (eS i).1 t * v (eS j).1 t ≤ 0 := hobt _ _ hne
          have h2 : 0 ≤ ip (eS i).1 * ip (eS j).1 / N0 :=
            div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hobt _ _ hi0) (hobt _ _ hj0)) hN0_pos.le
          linarith
        have hS_le : S.card ≤ 2 * d := ih v' hv'_nz hv'_obt
        omega

/-- **Rankin's Obtuse-Cone Lemma & General All-`q` `(MASTER-DNN)` Unbounded-Rank Lower Bound
    (`W16-S2` Thm 2.1C):**
    1. **Rankin's Obtuse-Cone Theorem:** Any `k` nonzero vectors in `ℝ^d` with pairwise inner
       products `≤ 0` satisfy `k ≤ 2 * d`!
    2. **General `(MASTER-DNN)` Rank Lower Bound (`r ≥ ⌈k/2⌉`):** Whenever a digraph `H` has `k`
       distinct vertices `u : Fin k → Fin m` that are pairwise non-`Ω_q^{twin}`-adjacent
       (`omegaTwin H q (u a) (u b) = 0`) and each `u a` admits a nonnegative dual vector `w a`
       with `(I + q A) w_a ≥ 1` and `∑_j (Ω_{u_a, j} + Ω_{j, u_a}) w_a j < c`, EVERY rank-`r`
       `(MASTER-DNN)` certificate `HasMasterDNNCertOfRank H q r c` MUST satisfy **`k ≤ 2 * r`**! -/
theorem rankin_obtuseCone_and_unboundedRank_bound :
    (∀ {d k : ℕ} (v : Fin k → Fin d → ℝ),
      (∀ a : Fin k, ∃ t : Fin d, v a t ≠ 0) →
      (∀ a b : Fin k, a ≠ b → ∑ t : Fin d, v a t * v b t ≤ 0) →
      k ≤ 2 * d) ∧
    (∀ {m q k r : ℕ} {H : OrientedDigraph m} {c : ℝ},
      HasMasterDNNCertOfRank H q r c →
      ∀ (u : Fin k → Fin m) (w : Fin k → Fin m → ℝ),
      (∀ a b : Fin k, a ≠ b → omegaTwin H q (u a) (u b) = 0 ∧ omegaTwin H q (u b) (u a) = 0) →
      (∀ a j, 0 ≤ w a j) →
      (∀ a j, 1 ≤ w a j + (q : ℝ) * ∑ l ∈ H.outNbrs j, w a l) →
      (∀ a, ∑ j : Fin m, (omegaTwin H q (u a) j + omegaTwin H q j (u a)) * w a j < c) →
      k ≤ 2 * r) := by
  refine ⟨fun v hnz hobt => rankin_obtuseCone_aux _ v hnz hobt, ?_⟩
  intro m q k r H c ⟨Q, Z, hQnn, hQrow, hdom⟩ u w hmiss hw_nn hw_feas hw_lt
  let v : Fin k → Fin r → ℝ := fun a t => Z t (u a)
  apply rankin_obtuseCone_aux r v
  · -- Each `v a` must be nonzero!
    intro a
    by_contra h0; push Not at h0
    -- Multiply `hdom (u a) j` by `w a j ≥ 0` and sum over `j`
    let M := Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)
    have hMnn : ∀ x y : Fin m, 0 ≤ M x y := fun x y => by
      dsimp only [M]; rw [qMul_one_add_qAdj_apply]
      have h1 : 0 ≤ Q x y := hQnn x y
      have h2 : 0 ≤ ∑ l : Fin m, Q x l * H.adjMat l y := Finset.sum_nonneg fun l _ =>
        mul_nonneg (hQnn x l) (by dsimp [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> norm_num)
      positivity
    have hsum_le : ∑ j : Fin m, M (u a) j * w a j ≤
        ∑ j : Fin m, (omegaTwin H q (u a) j + omegaTwin H q j (u a)) * w a j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hZ0 : ∑ t : Fin r, Z t (u a) * Z t j = 0 :=
        Finset.sum_eq_zero fun t _ => by have h0t : Z t (u a) = 0 := h0 t; rw [h0t, zero_mul]
      have hd := hdom (u a) j
      rw [hZ0, add_zero] at hd
      have hMj : 0 ≤ M j (u a) := hMnn j (u a)
      nlinarith [hw_nn a j]
    have hsum_lb : c ≤ ∑ j : Fin m, M (u a) j * w a j := by
      have hrew : ∑ j : Fin m, M (u a) j * w a j =
          ∑ l : Fin m, Q (u a) l * (w a l + (q : ℝ) * ∑ j ∈ H.outNbrs l, w a j) := by
        dsimp only [M]; simp_rw [qMul_one_add_qAdj_apply]
        have hexp : ∀ j : Fin m,
            (Q (u a) j + (q : ℝ) * ∑ l : Fin m, Q (u a) l * H.adjMat l j) * w a j =
            Q (u a) j * w a j + ∑ l : Fin m, Q (u a) l * ((q : ℝ) * (H.adjMat l j * w a j)) := fun j => by
          rw [add_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun j l => Q (u a) l * ((q : ℝ) * (H.adjMat l j * w a j)))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hadj : ∑ j : Fin m, H.adjMat l j * w a j = ∑ j ∈ H.outNbrs l, w a j := by
          simp only [OrientedDigraph.outNbrs, OrientedDigraph.adjMat, Matrix.of_apply,
            Finset.sum_filter, ite_mul, one_mul, zero_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hadj]; ring
      rw [hrew]
      calc c = ∑ l : Fin m, Q (u a) l * 1 := by simp [hQrow (u a)]
        _ ≤ ∑ l : Fin m, Q (u a) l * (w a l + (q : ℝ) * ∑ j ∈ H.outNbrs l, w a j) :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hw_feas a l) (hQnn _ _)
    linarith [hw_lt a]
  · -- Pairwise obtuse by `(ZERO-MASK-LAW)`!
    intro a b hab
    exact (masterDNN_weakDuality_zeroMaskLaw_and_closedNbrCliques (q := q) H).2.1 hQnn
      (fun i j => hdom i j) (u a) (u b) (hmiss a b hab).1 (hmiss a b hab).2

/-! ### Universal All-`q` Bare Peeling (`ALL-Q-PEEL`) & Nonnegative Gram–Bessel (`W16-S2` Thm 2.2A) -/

/-- **Universal All-`q` Bare Peeling (`ALL-Q-PEEL`) & 2-Line Nonnegative Gram–Bessel Inequality
    (`W16-S2` Thm 2.2A):**
    1. **(`ALL-Q-PEEL`, ALL `q ≥ 2`, Zero PSD):** Assuming inductive weighted `CH(q)` on proper
       out-balls `H[U_t(i)]` (`1 ≤ t ≤ q - 1`), EVERY symmetric `X ≥ 0` with `y_i ≤ (X (I + q Aᵀ))_{ij}`
       satisfies (with `ρ = 1 - 1/q`, `r_lo = ⌊q/2⌋`, `r_hi = ⌈q/2⌉`):
       `∑_i ((2 - ρ^{r_lo} - ρ^{r_hi}) y_i + (1 - (ρ^{r_lo - 1} + ρ^{r_hi - 1}) / q) X_{ii}) ≤ ⟨X, Ω_q^{bare}(H)⟩`!
       In particular, `c_2^{peel} = 1`, `c_3^{peel} = 8/9`, and `c_4^{peel} = 7/8`!
    2. **(2-Line Nonnegative Gram–Bessel Inequality):** For ANY Gram vectors `U : Fin r → Fin m → ℝ`
       with nonnegative inner products `∀ i j, 0 ≤ ∑_t U t i * U t j`, ANY `x : Fin r → ℝ`, and
       ANY pairwise disjoint subsets `K : Fin p → Finset (Fin m)`:
       `∑_l ⟨x, ∑_{k ∈ K l} U_k⟩² ≤ ‖x‖₂² * ‖∑_l ∑_{k ∈ K l} U_k‖₂²`! -/
theorem masterQ_allQ_barePeel_and_nnGramBessel :
    -- (1) Universal All-`q` Bare Peeling (`ALL-Q-PEEL`)
    (∀ {m q : ℕ}, 2 ≤ q → ∀ (H : OrientedDigraph m), ¬H.hasDirectedCycleLe q →
      (∀ i : Fin m, (H.outNbrs i).Nonempty) →
      ∀ (X : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ),
      (∀ i j, 0 ≤ X i j) → (∀ i j, X i j = X j i) →
      (∀ i j, y i ≤ X i j + (q : ℝ) * ∑ k ∈ H.outNbrs j, X i k) →
      -- Inductive weighted `CH(q)` on `H[H.kOutBall t i]` (`1 ≤ t ≤ q - 1`)
      (∀ i : Fin m, ∀ t : ℕ, 1 ≤ t → t ≤ q - 1 →
        ∃ u ∈ H.kOutBall t i,
          X i u + (q : ℝ) * ∑ w ∈ H.outNbrs u ∩ H.kOutBall t i, X i w ≤
          ∑ w ∈ H.kOutBall t i, X i w) →
      let ρ : ℝ := 1 - 1 / (q : ℝ)
      let rlo : ℕ := q / 2
      let rhi : ℕ := (q + 1) / 2
      ∑ i : Fin m,
        ((2 - ρ ^ rlo - ρ ^ rhi) * y i +
          (1 - (ρ ^ (rlo - 1) + ρ ^ (rhi - 1)) / (q : ℝ)) * X i i) ≤
      ∑ i : Fin m, ∑ j : Fin m, X i j * bhgMat H q i j) ∧
    -- (2) 2-Line Nonnegative Gram–Bessel Inequality
    (∀ {m r p : ℕ} (U : Fin r → Fin m → ℝ) (x : Fin r → ℝ) (K : Fin p → Finset (Fin m)),
      (∀ i j : Fin m, 0 ≤ ∑ t : Fin r, U t i * U t j) →
      ∑ l : Fin p, (∑ t : Fin r, x t * (∑ k ∈ K l, U t k)) ^ 2 ≤
      (∑ t : Fin r, (x t) ^ 2) * (∑ t : Fin r, (∑ l : Fin p, ∑ k ∈ K l, U t k) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · -- (1) `ALL-Q-PEEL`
    intro m q hq H hfree hHmin X y hXnn hXsym hy hCH ρ rlo rhi
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; rw [sub_nonneg, div_le_one hq_pos]; exact_mod_cast (by omega : 1 ≤ q)
    -- Step 1: exact row decomposition of `⟨X, bhgMat H q⟩`
    have hbhg_sum : ∑ i : Fin m, ∑ j : Fin m, X i j * bhgMat H q i j =
        ∑ i : Fin m, (X i i + (∑ j ∈ H.kOutBall rhi i, X i j) + (∑ j ∈ H.kOutBall rlo i, X i j)) := by
      have hterm : ∀ i j : Fin m, X i j * bhgMat H q i j =
          (if i = j then X i j else 0) +
          (if j ∈ H.kOutBall rhi i then X i j else 0) +
          (if i ∈ H.kOutBall rlo j then X i j else 0) := fun i j => by
        have hcb_hi : H.cumBall ((q + 1) / 2) i j = true ↔ j ∈ H.kOutBall rhi i := by
          simp only [rhi, OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcb_lo : H.cumBall (q / 2) j i = true ↔ i ∈ H.kOutBall rlo j := by
          simp only [rlo, OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [bhgMat, Matrix.of_apply]
        simp only [hcb_hi, hcb_lo]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∀ i : Fin m, ∑ j : Fin m, (if i = j then X i j else 0) = X i i := fun i => by simp
      have h2 : ∀ i : Fin m, ∑ j : Fin m, (if j ∈ H.kOutBall rhi i then X i j else 0) =
          ∑ j ∈ H.kOutBall rhi i, X i j := fun i => by rw [← Finset.sum_filter]; congr 1; ext j; simp
      have h3 : ∑ i : Fin m, ∑ j : Fin m, (if i ∈ H.kOutBall rlo j then X i j else 0) =
          ∑ i : Fin m, ∑ j ∈ H.kOutBall rlo i, X i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hXsym _ j]; rw [← Finset.sum_filter]; congr 1; ext i; simp
      simp_rw [h1, h2]; rw [h3]
    rw [hbhg_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    -- Step 2: inductively prove `B_t := ∑_{j ∈ H.kOutBall t i} X i j ≥ (1 - ρ^t) y i - (ρ^(t-1) / q) X i i` for `1 ≤ t ≤ q`!
    let B (t : ℕ) : ℝ := ∑ j ∈ H.kOutBall t i, X i j
    have hB1 : B 1 ≥ (1 / (q : ℝ)) * (y i - X i i) := by
      have h1 : H.kOutBall 1 i = H.outNbrs i := by
        ext j; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, ht1, ht2, hw⟩
          have ht : t = 1 := by omega
          subst ht; obtain ⟨z, hiz, hzj⟩ := hw; change z = j at hzj; subst hzj; exact hiz
        · intro hij; exact ⟨1, le_rfl, le_rfl, j, hij, rfl⟩
      dsimp only [B]; rw [h1]
      have hyi := hy i i
      rw [ge_iff_le, div_mul_eq_mul_div, one_mul, div_le_iff₀ hq_pos]; linarith
    have hBstep : ∀ t : ℕ, 1 ≤ t → t ≤ q - 1 → B (t + 1) ≥ (1 / (q : ℝ)) * y i + ρ * B t := fun t ht1 htq => by
      obtain ⟨u, hu_mem, hu_ch⟩ := hCH i t ht1 htq
      have hsub : H.outNbrs u \ H.kOutBall t i ⊆ H.kOutBall (t + 1) i \ H.kOutBall t i := by
        intro w hw
        obtain ⟨hwO, hwNot⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨?_, hwNot⟩
        obtain ⟨s, hs1, hs2, hwu⟩ := (H.cumBall_eq_true_iff t i u).mp (Finset.mem_filter.mp hu_mem).2
        have huw : H.adj u w = true := (Finset.mem_filter.mp hwO).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (H.cumBall_eq_true_iff (t + 1) i w).mpr ⟨s + 1, by omega, by omega, H.hasWalk_trans hwu ⟨w, huw, rfl⟩⟩⟩
      have hmono : H.kOutBall t i ⊆ H.kOutBall (t + 1) i := by
        intro w hw
        obtain ⟨s, hs1, hs2, hww⟩ := (H.cumBall_eq_true_iff t i w).mp (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (H.cumBall_eq_true_iff (t + 1) i w).mpr ⟨s, hs1, by omega, hww⟩⟩
      have hsplitO : ∑ w ∈ H.outNbrs u, X i w =
          (∑ w ∈ H.outNbrs u ∩ H.kOutBall t i, X i w) + (∑ w ∈ H.outNbrs u \ H.kOutBall t i, X i w) := by
        rw [← Finset.sum_filter_add_sum_filter_not (H.outNbrs u) (· ∈ H.kOutBall t i),
          Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter]
      have hyu := hy i u
      rw [hsplitO] at hyu
      have hdiff_lb : (y i - B t) / (q : ℝ) ≤ ∑ w ∈ H.outNbrs u \ H.kOutBall t i, X i w := by
        rw [div_le_iff₀ hq_pos]; dsimp only [B]; linarith
      have hBsplit : B (t + 1) = B t + ∑ w ∈ H.kOutBall (t + 1) i \ H.kOutBall t i, X i w := by
        dsimp only [B]; exact (Finset.sum_sdiff hmono).symm.trans (add_comm _ _)
      have hsdiff_le : ∑ w ∈ H.outNbrs u \ H.kOutBall t i, X i w ≤
          ∑ w ∈ H.kOutBall (t + 1) i \ H.kOutBall t i, X i w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hXnn i w
      rw [hBsplit]
      have hcomb : (1 / (q : ℝ)) * y i + ρ * B t = B t + (y i - B t) / (q : ℝ) := by dsimp [ρ]; ring
      linarith
    have hBind : ∀ t : ℕ, 1 ≤ t → t ≤ q → (1 - ρ ^ t) * y i - (ρ ^ (t - 1) / (q : ℝ)) * X i i ≤ B t := by
      intro t ht1 htq
      induction t with
      | zero => omega
      | succ t ih =>
          cases t with
          | zero =>
              simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero]
              have h1 : 1 - ρ = 1 / (q : ℝ) := by dsimp [ρ]; ring
              rw [h1]; linarith [hB1]
          | succ t =>
              have hprev := ih (by omega) (by omega)
              have hstep := hBstep (t + 1) (by omega) (by omega)
              have h1 : (1 - ρ ^ (t + 1 + 1)) * y i - (ρ ^ (t + 1 + 1 - 1) / (q : ℝ)) * X i i =
                  (1 / (q : ℝ)) * y i + ρ * ((1 - ρ ^ (t + 1)) * y i - (ρ ^ t / (q : ℝ)) * X i i) := by
                have hρ1 : 1 - ρ = 1 / (q : ℝ) := by dsimp [ρ]; ring
                rw [Nat.add_sub_cancel, ← hρ1, pow_succ ρ (t + 1), pow_succ ρ t]; ring
              rw [h1]
              rw [Nat.add_sub_cancel] at hprev
              have hmul := mul_le_mul_of_nonneg_left hprev hρ_nn
              linarith
    have hlo := hBind rlo (by omega) (by omega)
    have hhi := hBind rhi (by omega) (by omega)
    dsimp only [B] at hlo hhi
    have hdist : (ρ ^ (rlo - 1) + ρ ^ (rhi - 1)) / (q : ℝ) =
        ρ ^ (rlo - 1) / (q : ℝ) + ρ ^ (rhi - 1) / (q : ℝ) := add_div _ _ _
    rw [hdist]
    linarith
  · -- (2) 2-Line Nonnegative Gram–Bessel Inequality
    intro m r p U x K hGram_nn
    have hcs : ∀ l : Fin p,
        (∑ t : Fin r, x t * (∑ k ∈ K l, U t k)) ^ 2 ≤
        (∑ t : Fin r, (x t) ^ 2) * (∑ t : Fin r, (∑ k ∈ K l, U t k) ^ 2) := fun l =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun t => ∑ k ∈ K l, U t k)
    have hsum_cs : ∑ l : Fin p, (∑ t : Fin r, x t * (∑ k ∈ K l, U t k)) ^ 2 ≤
        (∑ t : Fin r, (x t) ^ 2) * (∑ l : Fin p, ∑ t : Fin r, (∑ k ∈ K l, U t k) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => hcs l
    have hdiag_le : ∑ l : Fin p, ∑ t : Fin r, (∑ k ∈ K l, U t k) ^ 2 ≤
        ∑ t : Fin r, (∑ l : Fin p, ∑ k ∈ K l, U t k) ^ 2 := by
      rw [Finset.sum_comm]
      have hrew_rhs : ∑ t : Fin r, (∑ l : Fin p, ∑ k ∈ K l, U t k) ^ 2 =
          ∑ l1 : Fin p, ∑ l2 : Fin p, ∑ t : Fin r, (∑ k ∈ K l1, U t k) * (∑ k ∈ K l2, U t k) := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l1 _ => Finset.sum_comm
      have hrew_lhs : ∑ t : Fin r, ∑ l : Fin p, (∑ k ∈ K l, U t k) ^ 2 =
          ∑ l1 : Fin p, ∑ l2 : Fin p,
            if l1 = l2 then ∑ t : Fin r, (∑ k ∈ K l1, U t k) * (∑ k ∈ K l2, U t k) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l1 _ => ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun t _ => sq _
      rw [hrew_lhs, hrew_rhs]
      refine Finset.sum_le_sum fun l1 _ => Finset.sum_le_sum fun l2 _ => ?_
      split_ifs
      · exact le_rfl
      · have hnn : 0 ≤ ∑ t : Fin r, (∑ k ∈ K l1, U t k) * (∑ k ∈ K l2, U t k) := by
          have hexp : ∑ t : Fin r, (∑ k ∈ K l1, U t k) * (∑ k ∈ K l2, U t k) =
              ∑ k1 ∈ K l1, ∑ k2 ∈ K l2, ∑ t : Fin r, U t k1 * U t k2 := by
            simp_rw [Finset.sum_mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
          rw [hexp]
          exact Finset.sum_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ => hGram_nn k1 k2
        exact hnn
    exact hsum_cs.trans (mul_le_mul_of_nonneg_left hdiag_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### Universal All-`q` High-Girth Pure-Linear Closure (`HIGH-GIRTH-MQ`, `W16-S2` Thm 2.2B) -/

/-- Exact backward-recursive rational path weights `q_1, ..., q_{r_hi - 1}` for `HIGH-GIRTH-MQ`
    (`q ≥ 3`): `q_{r_hi - 1} = (if q even then 2 else 1) / q`, `q_t = (2 - q_{t+1}) / q`. -/
private noncomputable def hgPathW (q : ℕ) : ℕ → ℝ
  | 0 => if q % 2 = 0 then 2 / (q : ℝ) else 1 / (q : ℝ)
  | s + 1 => (2 - hgPathW q s) / (q : ℝ)

private lemma hgPathW_bounds {q : ℕ} (hq : 3 ≤ q) (s : ℕ) :
    0 < hgPathW q s ∧ hgPathW q s ≤ 2 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  induction s with
  | zero =>
      dsimp only [hgPathW]; split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) hq_pos.le⟩
  | succ s ih =>
      dsimp only [hgPathW]
      have h1 : 2 / (q : ℝ) ≤ 2 / 3 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
      constructor
      · exact div_pos (by linarith [ih.2]) hq_pos
      · exact div_le_div_of_nonneg_right (by linarith [ih.1]) hq_pos.le

/-- **Universal All-`q` High-Girth Pure-Linear Closure (`HIGH-GIRTH-MQ`, `W16-S2` Thm 2.2B):**
    For EVERY `q ≥ 2` (`r_hi = ⌈q/2⌉`) and EVERY finite digraph `H` admitting a local skeleton
    `(σ⁻, σ⁺)` (`σ⁻(i) → i`, `i → σ⁺(i)`) whose paths `P(i) = (σ⁻(i), i, σ⁺(i), ..., (σ⁺)^{r_hi - 1}(i))`
    are locally collision-free (in particular, EVERY orientation with `δ⁺, δ⁻ ≥ 1` of EVERY graph
    of undirected girth `≥ 2 * ⌈q/2⌉ + 1`!):
    `H` admits an explicit **ZERO-PSD pure-linear `(MASTER-Q)`** certificate
    `HasMasterDNNCertOfRank H q 0 1` (hence `c_DNN^*(H) ≥ c_MQ^*(H) ≥ 1`!). -/
theorem masterQ_allQ_highGirth_pureLinear {m q : ℕ} (hq : 2 ≤ q) (H : OrientedDigraph m)
    (σm σp : Fin m → Fin m)
    (hσm : ∀ i : Fin m, H.adj (σm i) i = true)
    (hσp : ∀ i : Fin m, H.adj i (σp i) = true)
    -- Local collision-freeness along each path `P(i) = (σ⁻(i), i, σ⁺(i), ..., (σ⁺)^{⌈q/2⌉ - 1}(i))`:
    -- (a) The `⌈q/2⌉ + 1` vertices of `P(i)` are pairwise distinct
    (hP_inj : ∀ i : Fin m,
      (∀ t < (q + 1) / 2, σm i ≠ σp^[t] i) ∧
      (∀ t1 < (q + 1) / 2, ∀ t2 < (q + 1) / 2, t1 ≠ t2 → σp^[t1] i ≠ σp^[t2] i))
    -- (b) Out-neighborhoods of `P(i)` are pairwise disjoint and avoid `P(i)` except the path arcs `σ⁻(i) → i` & `(σ⁺)^t(i) → (σ⁺)^{t+1}(i)`
    (hP_noColl : ∀ i j : Fin m,
      (H.adj (σm i) j = true → ∀ t < (q + 1) / 2, H.adj (σp^[t] i) j = false) ∧
      (∀ t1 < (q + 1) / 2, ∀ t2 < (q + 1) / 2, t1 ≠ t2 → H.adj (σp^[t1] i) j = true → H.adj (σp^[t2] i) j = false) ∧
      (H.adj (σm i) j = true → j ≠ σm i ∧ ∀ t < (q + 1) / 2, j = σp^[t] i → t = 0) ∧
      (∀ t < (q + 1) / 2, H.adj (σp^[t] i) j = true → j ≠ σm i ∧ ∀ s < (q + 1) / 2, j = σp^[s] i → s = t + 1))
    -- (c) Anti-symmetry of non-arc, non-in-twin two-way hits, plus arc-reversal exclusion:
    -- (i) for `i ≠ j`, `¬adj i j`, `¬adj j i`, `σm i ≠ σm j`, at most ONE of `hit i j`, `hit j i` holds;
    -- (ii) for an arc `i → j` with `i ≠ σm j`, `¬hit j i` (guaranteed by undirected girth ≥ 2 r_hi + 1!).
    (hAntiHit : ∀ i j : Fin m, i ≠ j → H.adj i j = false → H.adj j i = false → σm i ≠ σm j →
      let hit (a b : Fin m) : Prop :=
        b = σm a ∨ (∃ t < (q + 1) / 2, b = σp^[t] a) ∨ H.adj (σm a) b = true ∨ (∃ t < (q + 1) / 2, H.adj (σp^[t] a) b = true)
      ¬(hit i j ∧ hit j i))
    (hArcBack : ∀ i j : Fin m, H.adj i j = true → i ≠ σm j →
      ¬(i = σm j ∨ (∃ t < (q + 1) / 2, i = σp^[t] j) ∨ H.adj (σm j) i = true ∨ (∃ t < (q + 1) / 2, H.adj (σp^[t] j) i = true))) :
    HasMasterDNNCertOfRank H q 0 1 := by
  let rhi : ℕ := (q + 1) / 2
  by_cases hq2 : q = 2
  · -- `q = 2`: `Q = I_m` (0 PSD!) gives `(Q (I + 2A))_{ij} + (Q (I + 2A))_{ji} = 2 δ_{ij} + 2 (A_{ij} + A_{ji}) ≤ Ω_2^{twin}_{ij} + Ω_2^{twin}_{ji}`!
    subst hq2
    refine ⟨(1 : Matrix (Fin m) (Fin m) ℝ), fun a _ => Fin.elim0 a, ?_, ?_, ?_⟩
    · intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    · intro i; simp [Matrix.one_apply]
    · intro i j
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat]
      by_cases hij : i = j
      · subst hij
        have hii : omegaTwin H 2 i i = 1 := by simp [omegaTwin, Matrix.of_apply]
        simp [hii, OrientedDigraph.adjMat, Matrix.of_apply, H.irrefl]
      · have hji : j ≠ i := Ne.symm hij
        rw [ite_eq_right hij, ite_eq_right hji, zero_add, zero_add]
        by_cases hadj1 : H.adj i j = true
        · have hadj2 : H.adj j i = false := H.antisymm i j hadj1
          have ho1 : omegaTwin H 2 i j = 1 := by
            dsimp only [omegaTwin, Matrix.of_apply]
            exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, j, hadj1, rfl⟩)))
          have ho2 : omegaTwin H 2 j i = 1 := by
            dsimp only [omegaTwin, Matrix.of_apply]
            exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, j, hadj1, rfl⟩))))
          simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj1, hadj2, ho1, ho2]; norm_num
        · have hadj1f : H.adj i j = false := Bool.eq_false_iff.mpr hadj1
          by_cases hadj2 : H.adj j i = true
          · have ho1 : omegaTwin H 2 i j = 1 := by
              dsimp only [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, i, hadj2, rfl⟩))))
            have ho2 : omegaTwin H 2 j i = 1 := by
              dsimp only [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, i, hadj2, rfl⟩)))
            simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj1f, hadj2, ho1, ho2]; norm_num
          · have hadj2f : H.adj j i = false := Bool.eq_false_iff.mpr hadj2
            have hnn1 := ((omegaTwin_bounds_rev_and_bhg_dom (q := 2) H).1 i j).2.1
            have hnn2 := ((omegaTwin_bounds_rev_and_bhg_dom (q := 2) H).1 j i).2.1
            simp only [OrientedDigraph.adjMat, Matrix.of_apply, hadj1f, hadj2f, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
            linarith
  · -- `q ≥ 3`: `rhi = (q + 1) / 2 ≥ 2`!
    have hq3 : 3 ≤ q := by omega
    have hrhi2 : 2 ≤ rhi := by dsimp [rhi]; omega
    let qr : ℝ := (q : ℝ)
    have hq_pos : (0 : ℝ) < qr := by dsimp only [qr]; exact_mod_cast (by omega : 0 < q)
    have hq3r : (3 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq3
    have hq2m1_pos : (0 : ℝ) < qr ^ 2 - 1 := by nlinarith
    -- Define `w_t` for `t ∈ {0, ..., rhi - 1}` and `wm` (`q_{-1}`):
    let w1 : ℝ := hgPathW q (rhi - 2)
    have hw1_bd : 0 < w1 ∧ w1 ≤ 2 / qr := hgPathW_bounds hq3 (rhi - 2)
    let w0 : ℝ := (qr * (2 - w1) - 1) / (qr ^ 2 - 1)
    let wm : ℝ := (qr - (2 - w1)) / (qr ^ 2 - 1)
    have hw0_pos : 0 < w0 := by
      dsimp only [w0]; apply div_pos _ hq2m1_pos
      have : qr * w1 ≤ 2 := by rw [← le_div_iff₀' hq_pos]; exact hw1_bd.2
      nlinarith
    have hwm_pos : 0 < wm := by
      dsimp only [wm]; apply div_pos _ hq2m1_pos; linarith [hw1_bd.1]
    have hdiag_id : w0 + qr * wm = 1 := by
      dsimp only [w0, wm]; field_simp [hq2m1_pos.ne']; ring
    have harc_id : wm + qr * w0 + w1 = 2 := by
      dsimp only [w0, wm]; field_simp [hq2m1_pos.ne']; ring
    let wt (t : ℕ) : ℝ := if t = 0 then w0 else hgPathW q (rhi - 1 - t)
    have hwt_pos : ∀ t < rhi, 0 < wt t := fun t ht => by
      dsimp only [wt]; split_ifs
      · exact hw0_pos
      · exact (hgPathW_bounds hq3 _).1
    have hwt_rec : ∀ t, 1 ≤ t → t + 1 < rhi → qr * wt t + wt (t + 1) = 2 := fun t ht1 ht2 => by
      dsimp only [wt]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hsub : rhi - 1 - t = (rhi - 1 - (t + 1)) + 1 := by omega
      rw [hsub]; dsimp only [hgPathW]; field_simp [hq_pos.ne']; ring
    have hwt_last : qr * wt (rhi - 1) = if q % 2 = 0 then 2 else 1 := by
      dsimp only [wt, qr]; rw [ite_eq_right (by omega), Nat.sub_self]; dsimp only [hgPathW]
      split_ifs <;> field_simp [hq_pos.ne']
    have hwt_sum : wm + ∑ t ∈ Finset.range rhi, wt t = 1 := by
      -- Multiply by `qr + 1` and telescope!
      have hmul : (qr + 1) * (wm + ∑ t ∈ Finset.range rhi, wt t) = qr + 1 := by
        have hsplit : ∑ t ∈ Finset.range rhi, wt t = w0 + ∑ t ∈ Finset.Ico 1 rhi, wt t := by
          rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < rhi)]
          simp [wt]
        -- Compute `∑_{t=1}^{rhi-1} (qr * wt t + wt (t+1))` by splitting `t = rhi - 1`:
        have hsum_step : ∑ t ∈ Finset.Ico 1 (rhi - 1), (qr * wt t + wt (t + 1)) = 2 * ((rhi - 2 : ℕ) : ℝ) := by
          have hcongr : ∑ t ∈ Finset.Ico 1 (rhi - 1), (qr * wt t + wt (t + 1)) =
              ∑ _t ∈ Finset.Ico 1 (rhi - 1), (2 : ℝ) :=
            Finset.sum_congr rfl fun t ht => hwt_rec t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega)
          rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : rhi - 1 - 1 = rhi - 2 := by omega
          rw [this]; ring
        have hshift : ∑ t ∈ Finset.Ico 1 (rhi - 1), wt (t + 1) =
            (∑ t ∈ Finset.Ico 1 rhi, wt t) - w1 := by
          have h1 : ∑ t ∈ Finset.Ico 1 (rhi - 1), wt (t + 1) = ∑ s ∈ Finset.Ico 2 rhi, wt s := by
            refine Finset.sum_bij (fun t _ => t + 1)
              (fun t ht => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp ht).1; omega,
                by have := (Finset.mem_Ico.mp ht).2; omega⟩)
              (fun _ _ _ _ h => by omega)
              (fun s hs => ⟨s - 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hs).1; omega,
                by have := (Finset.mem_Ico.mp hs).2; omega⟩, by have := (Finset.mem_Ico.mp hs).1; omega⟩)
              (fun _ _ => rfl)
          have h2 : ∑ s ∈ Finset.Ico 1 rhi, wt s = wt 1 + ∑ s ∈ Finset.Ico 2 rhi, wt s := by
            rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < rhi)]
          have hw1_eq : wt 1 = w1 := by
            dsimp only [wt, w1]; rw [ite_eq_right (by omega), show rhi - 1 - 1 = rhi - 2 by omega]
          rw [h1, h2, hw1_eq]; ring
        have hlast_split : ∑ t ∈ Finset.Ico 1 rhi, qr * wt t =
            (∑ t ∈ Finset.Ico 1 (rhi - 1), qr * wt t) + qr * wt (rhi - 1) := by
          have h := Finset.sum_Ico_succ_top (by omega : 1 ≤ rhi - 1) (fun t => qr * wt t)
          rwa [show rhi - 1 + 1 = rhi by omega] at h
        rw [Finset.sum_add_distrib, hshift] at hsum_step
        have htot : (w0 + qr * wm) + (wm + qr * w0 + w1) +
            ((∑ t ∈ Finset.Ico 1 (rhi - 1), qr * wt t) + ((∑ t ∈ Finset.Ico 1 rhi, wt t) - w1)) +
            qr * wt (rhi - 1) =
            (qr + 1) * (wm + (w0 + ∑ t ∈ Finset.Ico 1 rhi, wt t)) := by
          rw [← Finset.mul_sum] at hlast_split
          linarith
        rw [hsplit, ← htot, hdiag_id, harc_id, hsum_step, hwt_last]
        by_cases hev : q % 2 = 0
        · rw [ite_eq_left hev]
          have hnat : 2 * (rhi - 2) + 4 = q := by dsimp [rhi]; omega
          have hcast : (2 : ℝ) * ((rhi - 2 : ℕ) : ℝ) + 4 = qr := by dsimp only [qr]; exact_mod_cast hnat
          linarith
        · rw [ite_eq_right hev]
          have hnat : 2 * (rhi - 2) + 3 = q := by dsimp [rhi]; omega
          have hcast : (2 : ℝ) * ((rhi - 2 : ℕ) : ℝ) + 3 = qr := by dsimp only [qr]; exact_mod_cast hnat
          linarith
      exact mul_left_cancel₀ (by linarith : qr + 1 ≠ 0) (by linarith)
    -- Define row-stochastic matrix `Q`:
    let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k =>
      if k = σm i then wm
      else if h : ∃ t < rhi, k = σp^[t] i then wt (Classical.choose h)
      else 0
    have hQ_at_m : ∀ i, Q i (σm i) = wm := fun i => by simp [Q]
    have hQ_at_p : ∀ i t, t < rhi → Q i (σp^[t] i) = wt t := fun i t ht => by
      dsimp only [Q, Matrix.of_apply]
      rw [ite_eq_right (Ne.symm ((hP_inj i).1 t ht))]
      have hex : ∃ s < rhi, σp^[t] i = σp^[s] i := ⟨t, ht, rfl⟩
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = t := by
        by_contra hne
        exact (hP_inj i).2 t ht (Classical.choose hex) hspec.1 (Ne.symm hne) hspec.2
      rw [heq]
    have hQ_other : ∀ i k, k ≠ σm i → (∀ t < rhi, k ≠ σp^[t] i) → Q i k = 0 := fun i k hm hp => by
      dsimp only [Q, Matrix.of_apply]; rw [ite_eq_right hm, dite_eq_right (by push Not; exact hp)]
    have hQnn : ∀ i k, 0 ≤ Q i k := fun i k => by
      dsimp only [Q, Matrix.of_apply]; split_ifs with h1 h2
      · exact hwm_pos.le
      · exact (hwt_pos _ (Classical.choose_spec h2).1).le
      · exact le_rfl
    have hQrow : ∀ i : Fin m, ∑ k : Fin m, Q i k = 1 := fun i => by
      let S : Finset (Fin m) := insert (σm i) ((Finset.range rhi).image fun t => σp^[t] i)
      have hsub : ∑ k : Fin m, Q i k = ∑ k ∈ S, Q i k := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and] at hk
        exact hQ_other i k hk.1 fun t ht heq => hk.2 t ht heq.symm
      rw [hsub]
      have hnotmem : σm i ∉ (Finset.range rhi).image fun t => σp^[t] i := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        exact fun t ht heq => (hP_inj i).1 t ht heq.symm
      rw [Finset.sum_insert hnotmem, hQ_at_m i]
      rw [Finset.sum_image (fun t1 ht1 t2 ht2 heq => by
        by_contra hne
        exact (hP_inj i).2 t1 (Finset.mem_range.mp ht1) t2 (Finset.mem_range.mp ht2) hne heq)]
      have hcongr : ∑ t ∈ Finset.range rhi, Q i (σp^[t] i) = ∑ t ∈ Finset.range rhi, wt t :=
        Finset.sum_congr rfl fun t ht => hQ_at_p i t (Finset.mem_range.mp ht)
      rw [hcongr]; exact hwt_sum
    -- Exact evaluation of `(Q M)_{i j}` using local collision-freeness!
    have hQM_eval : ∀ i j : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j =
        (if j = σm i then wm else 0) +
        (if j = i then w0 + qr * wm else 0) +
        (if H.adj (σm i) j = true ∧ j ≠ i then qr * wm else 0) +
        (if h : ∃ t < rhi, 1 ≤ t ∧ j = σp^[t] i then wt (Classical.choose h) + qr * wt (Classical.choose h - 1) else 0) +
        (if h : ∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i then qr * wt (Classical.choose h) else 0) := by
      intro i j
      rw [qMul_one_add_qAdj_apply]
      -- First evaluate `∑ k, Q i k * H.adjMat k j`
      let S : Finset (Fin m) := insert (σm i) ((Finset.range rhi).image fun t => σp^[t] i)
      have hsumS : ∑ k : Fin m, Q i k * H.adjMat k j =
          wm * H.adjMat (σm i) j + ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) j := by
        have hsub : ∑ k : Fin m, Q i k * H.adjMat k j = ∑ k ∈ S, Q i k * H.adjMat k j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and] at hk
          rw [hQ_other i k hk.1 fun t ht heq => hk.2 t ht heq.symm, zero_mul]
        rw [hsub]
        have hnotmem : σm i ∉ (Finset.range rhi).image fun t => σp^[t] i := by
          simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
          exact fun t ht heq => (hP_inj i).1 t ht heq.symm
        rw [Finset.sum_insert hnotmem, hQ_at_m i]
        rw [Finset.sum_image (fun t1 ht1 t2 ht2 heq => by
          by_contra hne
          exact (hP_inj i).2 t1 (Finset.mem_range.mp ht1) t2 (Finset.mem_range.mp ht2) hne heq)]
        congr 1
        exact Finset.sum_congr rfl fun t ht => by rw [hQ_at_p i t (Finset.mem_range.mp ht)]
      rw [hsumS]
      -- Now case-split on where `j` lands relative to `P(i)` and `O(P(i))`!
      by_cases hjm : j = σm i
      · subst hjm
        have h1 : H.adj (σm i) (σm i) = false := H.irrefl _
        have h2 : ∀ t < rhi, H.adj (σp^[t] i) (σm i) = false := fun t ht =>
          Bool.eq_false_iff.mpr fun h => ((hP_noColl i (σm i)).2.2.2 t ht h).1 rfl
        have h3 : σm i ≠ i := by simpa using (hP_inj i).1 0 (by omega)
        have h4 : ¬∃ t < rhi, 1 ≤ t ∧ σm i = σp^[t] i := fun ⟨t, ht, _, heq⟩ => (hP_inj i).1 t ht heq
        have h5 : ¬∃ t < rhi, H.adj (σp^[t] i) (σm i) = true ∧ ∀ s < rhi, σm i ≠ σp^[s] i :=
          fun ⟨t, ht, hadj, _⟩ => by rw [h2 t ht] at hadj; cases hadj
        have hsum0 : ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) (σm i) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [OrientedDigraph.adjMat, Matrix.of_apply, h2 t (Finset.mem_range.mp ht)]
        rw [hQ_at_m i, hsum0, ite_eq_left rfl, ite_eq_right h3, dite_eq_right h4, dite_eq_right h5]
        simp [OrientedDigraph.adjMat, Matrix.of_apply, h1]
      · by_cases hji : j = i
        · subst j
          have h1 : H.adj (σm i) i = true := hσm i
          have h2 : ∀ t < rhi, H.adj (σp^[t] i) i = false := fun t ht =>
            Bool.eq_false_iff.mpr fun h => (hP_noColl i i).1 h1 t ht ▸ h |> Bool.noConfusion
          have hsum0 : ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) i = 0 :=
            Finset.sum_eq_zero fun t ht => by simp [OrientedDigraph.adjMat, Matrix.of_apply, h2 t (Finset.mem_range.mp ht)]
          have h4 : ¬∃ t < rhi, 1 ≤ t ∧ i = σp^[t] i := fun ⟨t, ht, ht1, heq⟩ =>
            (hP_inj i).2 0 (by omega) t ht (by omega) (by simpa using heq)
          have h5 : ¬∃ t < rhi, H.adj (σp^[t] i) i = true ∧ ∀ s < rhi, i ≠ σp^[s] i :=
            fun ⟨t, ht, hadj, _⟩ => by rw [h2 t ht] at hadj; cases hadj
          have hQi : Q i i = w0 := by simpa [wt] using hQ_at_p i 0 (by omega)
          rw [hQi, hsum0, ite_eq_right hjm, ite_eq_left rfl, dite_eq_right h4, dite_eq_right h5]
          simp [OrientedDigraph.adjMat, Matrix.of_apply, h1]
        · by_cases hjp : ∃ t < rhi, 1 ≤ t ∧ j = σp^[t] i
          · obtain ⟨t0, ht0, ht01, rfl⟩ := hjp
            have h1 : H.adj (σm i) (σp^[t0] i) = false := Bool.eq_false_iff.mpr fun h => by
              have := ((hP_noColl i _).2.2.1 h).2 t0 ht0 rfl; omega
            have hpred : H.adj (σp^[t0 - 1] i) (σp^[t0] i) = true := by
              have heq : σp^[t0] i = σp (σp^[t0 - 1] i) := by
                have : t0 = (t0 - 1) + 1 := by omega
                conv_lhs => rw [this, Function.iterate_succ_apply']
              rw [heq]; exact hσp _
            have hsum1 : ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) (σp^[t0] i) = wt (t0 - 1) := by
              rw [Finset.sum_eq_single (t0 - 1)]
              · simp [OrientedDigraph.adjMat, Matrix.of_apply, hpred]
              · intro t ht hne
                have hadj : H.adj (σp^[t] i) (σp^[t0] i) = false := Bool.eq_false_iff.mpr fun h => by
                  have := ((hP_noColl i _).2.2.2 t (Finset.mem_range.mp ht) h).2 t0 ht0 rfl; omega
                simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj]
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            have h5 : ¬∃ t < rhi, H.adj (σp^[t] i) (σp^[t0] i) = true ∧ ∀ s < rhi, σp^[t0] i ≠ σp^[s] i :=
              fun ⟨_, _, _, hno⟩ => hno t0 ht0 rfl
            have hex : ∃ t < rhi, 1 ≤ t ∧ σp^[t0] i = σp^[t] i := ⟨t0, ht0, ht01, rfl⟩
            have hch : Classical.choose hex = t0 := by
              have hs := Classical.choose_spec hex
              by_contra hne
              exact (hP_inj i).2 t0 ht0 (Classical.choose hex) hs.1 (Ne.symm hne) hs.2.2
            rw [hQ_at_p i t0 ht0, hsum1, ite_eq_right hjm, ite_eq_right hji, dite_eq_left hex, dite_eq_right h5, hch]
            simp [OrientedDigraph.adjMat, Matrix.of_apply, h1]
          · -- `j ∉ P(i)`! So `Q i j = 0`, and at most ONE vertex of `P(i)` points to `j`!
            have hnotP : ∀ t < rhi, j ≠ σp^[t] i := fun t ht heq => by
              by_cases ht0 : t = 0
              · subst ht0; exact hji (by simpa using heq)
              · exact hjp ⟨t, ht, by omega, heq⟩
            rw [hQ_other i j hjm hnotP, ite_eq_right hjm, ite_eq_right hji, dite_eq_right hjp]
            by_cases hadjm : H.adj (σm i) j = true
            · have h2 : ∀ t < rhi, H.adj (σp^[t] i) j = false := (hP_noColl i j).1 hadjm
              have hsum0 : ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) j = 0 :=
                Finset.sum_eq_zero fun t ht => by simp [OrientedDigraph.adjMat, Matrix.of_apply, h2 t (Finset.mem_range.mp ht)]
              have h5 : ¬∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i :=
                fun ⟨t, ht, h, _⟩ => by rw [h2 t ht] at h; cases h
              rw [hsum0, dite_eq_right h5, ite_eq_left ⟨hadjm, hji⟩]
              simp [OrientedDigraph.adjMat, Matrix.of_apply, hadjm]
            · have hadjmf : H.adj (σm i) j = false := Bool.eq_false_iff.mpr hadjm
              rw [ite_eq_right (by simp [hadjmf])]
              by_cases hex : ∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i
              · have ⟨t0, ht0, hadj0, _⟩ := hex
                have hch : Classical.choose hex = t0 := by
                  have hs := Classical.choose_spec hex
                  by_contra hne
                  have := (hP_noColl i j).2.1 t0 ht0 (Classical.choose hex) hs.1 (Ne.symm hne) hadj0
                  rw [this] at hs; exact Bool.noConfusion hs.2.1
                have hsum1 : ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) j = wt t0 := by
                  rw [Finset.sum_eq_single t0]
                  · simp [OrientedDigraph.adjMat, Matrix.of_apply, hadj0]
                  · intro t ht hne
                    have hf := (hP_noColl i j).2.1 t0 ht0 t (Finset.mem_range.mp ht) (Ne.symm hne) hadj0
                    simp [OrientedDigraph.adjMat, Matrix.of_apply, hf]
                  · intro h; exact absurd (Finset.mem_range.mpr ht0) h
                rw [dite_eq_left hex, hch, hsum1]
                simp [OrientedDigraph.adjMat, Matrix.of_apply, hadjmf]
              · have h2 : ∀ t < rhi, H.adj (σp^[t] i) j = false := fun t ht =>
                  Bool.eq_false_iff.mpr fun h => hex ⟨t, ht, h, hnotP⟩
                have hsum0 : ∑ t ∈ Finset.range rhi, wt t * H.adjMat (σp^[t] i) j = 0 :=
                  Finset.sum_eq_zero fun t ht => by simp [OrientedDigraph.adjMat, Matrix.of_apply, h2 t (Finset.mem_range.mp ht)]
                rw [dite_eq_right hex, hsum0]
                simp [OrientedDigraph.adjMat, Matrix.of_apply, hadjmf]
    -- Helper: walk along `σp` of length `t`
    have hσp_walk : ∀ (t : ℕ) (a : Fin m), H.hasWalk t a (σp^[t] a) := fun t => by
      induction t with
      | zero => intro a; rfl
      | succ t ih => intro a; rw [Function.iterate_succ_apply]; exact ⟨σp a, hσp a, ih (σp a)⟩
    -- Helper: single-direction bound `(Q M)_{i j} ≤ omegaTwin H q i j + omegaTwin H q j i` for ANY `i ≠ j`!
    have hSingle : ∀ i j : Fin m, i ≠ j →
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j ≤
        omegaTwin H q i j + omegaTwin H q j i := fun i j hij => by
      rw [hQM_eval i j, ite_eq_right (Ne.symm hij)]
      have hnn1 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 i j).2.1
      have hnn2 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 j i).2.1
      have hwm_lt1 : qr * wm ≤ 1 := by linarith [hdiag_id, hw0_pos]
      have hwm_le2 : wm ≤ 2 := by nlinarith
      by_cases hjm : j = σm i
      · subst hjm
        have h1 : H.adj (σm i) (σm i) = false := H.irrefl _
        have h2 : ¬∃ t < rhi, 1 ≤ t ∧ σm i = σp^[t] i := fun ⟨t, ht, _, heq⟩ => (hP_inj i).1 t ht heq
        have h3 : ¬∃ t < rhi, H.adj (σp^[t] i) (σm i) = true ∧ ∀ s < rhi, σm i ≠ σp^[s] i :=
          fun ⟨t, ht, hadj, _⟩ => ((hP_noColl i _).2.2.2 t ht hadj).1 rfl
        rw [ite_eq_left rfl, ite_eq_right (by simp [h1]), dite_eq_right h2, dite_eq_right h3]
        have ho1 : omegaTwin H q i (σm i) = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]
          exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, i, hσm i, rfl⟩))))
        have ho2 : omegaTwin H q (σm i) i = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]
          exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, i, hσm i, rfl⟩)))
        rw [ho1, ho2]; linarith
      · rw [ite_eq_right hjm]
        by_cases hadjm : H.adj (σm i) j = true
        · have h2 : ¬∃ t < rhi, 1 ≤ t ∧ j = σp^[t] i := fun ⟨t, ht, ht1, heq⟩ => by
            have := ((hP_noColl i j).2.2.1 hadjm).2 t ht heq; omega
          have h3 : ¬∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i :=
            fun ⟨t, ht, h, _⟩ => by rw [(hP_noColl i j).1 hadjm t ht] at h; cases h
          rw [ite_eq_left ⟨hadjm, Ne.symm hij⟩, dite_eq_right h2, dite_eq_right h3]
          have ho1 : omegaTwin H q i j = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]
            exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σm i, hσm i, hadjm⟩))))
          have ho2 : omegaTwin H q j i = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]
            exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σm i, hadjm, hσm i⟩))))
          rw [ho1, ho2]; linarith
        · rw [ite_eq_right (by simp [hadjm])]
          by_cases hjp : ∃ t < rhi, 1 ≤ t ∧ j = σp^[t] i
          · have ⟨t0, ht0, ht01, hj_eq⟩ := hjp
            subst hj_eq
            have h3 : ¬∃ t < rhi, H.adj (σp^[t] i) (σp^[t0] i) = true ∧ ∀ s < rhi, σp^[t0] i ≠ σp^[s] i :=
              fun ⟨_, _, _, hno⟩ => hno t0 ht0 rfl
            have hch : Classical.choose hjp = t0 := by
              have hs := Classical.choose_spec hjp
              by_contra hne
              exact (hP_inj i).2 t0 ht0 (Classical.choose hjp) hs.1 (Ne.symm hne) hs.2.2
            rw [dite_eq_left hjp, dite_eq_right h3, hch]
            -- `t0 ≤ rhi - 1 ≤ q / 2`! So BOTH `Ω_{i j} = 1` AND `Ω_{j i} = 1`!
            have ho1 : omegaTwin H q i (σp^[t0] i) = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨t0, ht01, by omega, hσp_walk t0 i⟩)))
            have ho2 : omegaTwin H q (σp^[t0] i) i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨t0, ht01, by omega, hσp_walk t0 i⟩))))
            rw [ho1, ho2]
            have hle2 : wt t0 + qr * wt (t0 - 1) ≤ 2 := by
              by_cases ht1 : t0 = 1
              · subst ht1
                have hw0_eq : wt 0 = w0 := by simp [wt]
                have hw1_eq : wt 1 = w1 := by dsimp only [wt, w1]; rw [ite_eq_right (by omega), Nat.sub_sub]
                rw [hw0_eq, hw1_eq]; linarith [harc_id, hwm_pos]
              · have := hwt_rec (t0 - 1) (by omega) (by omega)
                rw [show t0 - 1 + 1 = t0 by omega] at this; linarith
            linarith
          · rw [dite_eq_right hjp]
            by_cases hex : ∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i
            · rw [dite_eq_left hex]
              set t0 := Classical.choose hex
              have hspec := Classical.choose_spec hex
              have hw_walk : H.hasWalk (t0 + 1) i j := H.hasWalk_trans (hσp_walk t0 i) ⟨j, hspec.2.1, rfl⟩
              have ho1 : omegaTwin H q i j = 1 := by
                dsimp [omegaTwin, Matrix.of_apply]
                exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨t0 + 1, by omega, by omega, hw_walk⟩)))
              by_cases hlast : t0 = rhi - 1
              · rw [hlast, hwt_last]
                by_cases hev : q % 2 = 0
                · rw [ite_eq_left hev]
                  have ho2 : omegaTwin H q j i = 1 := by
                    dsimp [omegaTwin, Matrix.of_apply]
                    exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr
                      ⟨t0 + 1, by omega, by dsimp [rhi] at hlast; omega, hw_walk⟩))))
                  rw [ho1, ho2]; norm_num
                · rw [ite_eq_right hev, ho1]; linarith
              · -- `t0 + 1 ≤ rhi - 1 ≤ q / 2`, so BOTH `ho1 = 1` and `ho2 = 1`!
                have ho2 : omegaTwin H q j i = 1 := by
                  dsimp [omegaTwin, Matrix.of_apply]
                  exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨t0 + 1, by omega, by omega, hw_walk⟩))))
                rw [ho1, ho2]
                have hle2 : qr * wt t0 ≤ 2 := by
                  by_cases ht00 : t0 = 0
                  · rw [ht00]; simp only [wt, ↓reduceIte]; linarith [harc_id, hwm_pos, hw1_bd.1]
                  · have := hwt_rec t0 (by omega) (by omega)
                    linarith [hwt_pos (t0 + 1) (by omega)]
                linarith
            · rw [dite_eq_right hex]; linarith
    -- Helper: if `¬hit i j`, then `(Q M)_{i j} = 0`!
    have hZero_of_noHit : ∀ i j : Fin m,
        ¬(j = σm i ∨ (∃ t < rhi, j = σp^[t] i) ∨ H.adj (σm i) j = true ∨ (∃ t < rhi, H.adj (σp^[t] i) j = true)) →
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j = 0 := fun i j hno => by
      push Not at hno
      obtain ⟨h1, h2, h3, h4⟩ := hno
      rw [hQM_eval i j, ite_eq_right h1, ite_eq_right (by simpa using h2 0 (by omega)),
        ite_eq_right (by simp [h3]), dite_eq_right (fun ⟨t, ht, _, heq⟩ => h2 t ht heq),
        dite_eq_right (fun ⟨t, ht, hadj, _⟩ => by rw [Bool.eq_false_iff.mpr (h4 t ht)] at hadj; cases hadj)]
      ring
    -- Helper: exact arc sum when `H.adj i j = true`!
    have hArc : ∀ i j : Fin m, H.adj i j = true →
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j +
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) j i ≤ 2 := fun i j hij => by
      have hne : i ≠ j := fun h => by subst h; rw [H.irrefl] at hij; cases hij
      have hji_f : H.adj j i = false := H.antisymm i j hij
      -- Bound `(Q M)_{i j}`: since `H.adj (σp^[0] i) j = true`, either `j = σp i` (`wt 1 + qr * w0`) or `j ∉ P(i)` (`qr * w0`)!
      have hQM_ij : (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j ≤ qr * w0 + w1 := by
        rw [hQM_eval i j]
        have h1 : j ≠ σm i := fun h => by subst h; exact ((hP_noColl i _).2.2.2 0 (by omega) hij).1 rfl
        have h2 : H.adj (σm i) j = false := Bool.eq_false_iff.mpr fun h => by
          have := (hP_noColl i j).1 h 0 (by omega)
          simp only [Function.iterate_zero, id_eq] at this
          rw [this] at hij; exact Bool.noConfusion hij
        rw [ite_eq_right h1, ite_eq_right (Ne.symm hne), ite_eq_right (by simp [h2])]
        by_cases hjp : ∃ t < rhi, 1 ≤ t ∧ j = σp^[t] i
        · have h5 : ¬∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i :=
            fun ⟨_, _, _, hno⟩ => let ⟨t, ht, _, heq⟩ := hjp; hno t ht heq
          have hch : Classical.choose hjp = 1 := by
            have hs := Classical.choose_spec hjp
            have := ((hP_noColl i j).2.2.2 0 (by omega) hij).2 (Classical.choose hjp) hs.1 hs.2.2
            exact this
          rw [dite_eq_left hjp, dite_eq_right h5, hch]
          have hw0' : wt 0 = w0 := by simp [wt]
          have hw1' : wt 1 = w1 := by dsimp only [wt, w1]; rw [ite_eq_right (by omega), Nat.sub_sub]
          rw [show (1 : ℕ) - 1 = 0 by rfl, hw0', hw1']; linarith
        · rw [dite_eq_right hjp]
          have hnotP : ∀ s < rhi, j ≠ σp^[s] i := fun s hs heq => by
            by_cases hs0 : s = 0
            · subst hs0; exact hne (by simpa using heq.symm)
            · exact hjp ⟨s, hs, by omega, heq⟩
          have hex : ∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i := ⟨0, by omega, hij, hnotP⟩
          have hch : Classical.choose hex = 0 := by
            have hs := Classical.choose_spec hex
            by_contra hne0
            have := (hP_noColl i j).2.1 0 (by omega) (Classical.choose hex) hs.1 (Ne.symm hne0) hij
            rw [this] at hs; exact Bool.noConfusion hs.2.1
          rw [dite_eq_left hex, hch]; simp only [wt, ↓reduceIte]; linarith [hw1_bd.1]
      -- Bound `(Q M)_{j i}`: since `H.adj i j = true`, either `i = σm j` (`wm`) or `i` is not reachable along `P(j)` (`0`)!
      have hQM_ji : (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) j i ≤ wm := by
        by_cases him : i = σm j
        · subst him
          rw [hQM_eval j (σm j)]
          have h1 : H.adj (σm j) (σm j) = false := H.irrefl _
          have h2 : ¬∃ t < rhi, 1 ≤ t ∧ σm j = σp^[t] j := fun ⟨t, ht, _, heq⟩ => (hP_inj j).1 t ht heq
          have h3 : ¬∃ t < rhi, H.adj (σp^[t] j) (σm j) = true ∧ ∀ s < rhi, σm j ≠ σp^[s] j :=
            fun ⟨t, ht, hadj, _⟩ => ((hP_noColl j _).2.2.2 t ht hadj).1 rfl
          rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_right (by simp [h1]), dite_eq_right h2, dite_eq_right h3]; linarith
        · rw [hZero_of_noHit j i (hArcBack i j hij him)]; exact hwm_pos.le
      linarith [harc_id]
    exact ⟨Q, fun a _ => Fin.elim0 a, hQnn, hQrow, fun i j => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      by_cases hij : i = j
      · subst hij
        rw [hQM_eval i i]
        have h1 : i ≠ σm i := fun h => by have := hσm i; rw [← h, H.irrefl] at this; cases this
        have h2 : ¬∃ t < rhi, 1 ≤ t ∧ i = σp^[t] i := fun ⟨t, ht, ht1, heq⟩ =>
          (hP_inj i).2 0 (by omega) t ht (by omega) (by simpa using heq)
        have h3 : ¬∃ t < rhi, H.adj (σp^[t] i) i = true ∧ ∀ s < rhi, i ≠ σp^[s] i :=
          fun ⟨_, _, _, hno⟩ => hno 0 (by omega) rfl
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (by simp), dite_eq_right h2, dite_eq_right h3]
        have hii : omegaTwin H q i i = 1 := by simp [omegaTwin, Matrix.of_apply]
        rw [hii, hdiag_id]; norm_num
      · by_cases hadj1 : H.adj i j = true
        · have ho1 : omegaTwin H q i j = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]
            exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, j, hadj1, rfl⟩)))
          have ho2 : omegaTwin H q j i = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]
            exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, j, hadj1, rfl⟩))))
          rw [ho1, ho2]; linarith [hArc i j hadj1]
        · have hadj1f : H.adj i j = false := Bool.eq_false_iff.mpr hadj1
          by_cases hadj2 : H.adj j i = true
          · have ho1 : omegaTwin H q i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, i, hadj2, rfl⟩))))
            have ho2 : omegaTwin H q j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff _ _ _).mpr ⟨1, le_rfl, by omega, i, hadj2, rfl⟩)))
            rw [ho1, ho2]; linarith [hArc j i hadj2]
          · have hadj2f : H.adj j i = false := Bool.eq_false_iff.mpr hadj2
            by_cases htwin : σm i = σm j
            · have ho1 : omegaTwin H q i j = 1 := by
                dsimp [omegaTwin, Matrix.of_apply]
                exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σm i, hσm i, htwin ▸ hσm j⟩))))
              have ho2 : omegaTwin H q j i = 1 := by
                dsimp [omegaTwin, Matrix.of_apply]
                exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σm i, htwin ▸ hσm j, hσm i⟩))))
              -- Both `(Q M)_{i j}` and `(Q M)_{j i}` equal `qr * wm ≤ 1`!
              have hle1 : (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) i j ≤ 1 := by
                rw [hQM_eval i j]
                have h1 : j ≠ σm i := fun h => by have := hσm j; rw [← htwin, ← h, H.irrefl] at this; cases this
                have hadjm : H.adj (σm i) j = true := htwin ▸ hσm j
                have h2 : ¬∃ t < rhi, 1 ≤ t ∧ j = σp^[t] i := fun ⟨t, ht, ht1, heq⟩ => by
                  have := ((hP_noColl i j).2.2.1 hadjm).2 t ht heq; omega
                have h3 : ¬∃ t < rhi, H.adj (σp^[t] i) j = true ∧ ∀ s < rhi, j ≠ σp^[s] i :=
                  fun ⟨t, ht, h, _⟩ => by rw [(hP_noColl i j).1 hadjm t ht] at h; cases h
                rw [ite_eq_right h1, ite_eq_right (Ne.symm hij), ite_eq_left ⟨hadjm, Ne.symm hij⟩, dite_eq_right h2, dite_eq_right h3]
                linarith [hdiag_id, hw0_pos]
              have hle2 : (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + qr • H.adjMat)) j i ≤ 1 := by
                rw [hQM_eval j i]
                have h1 : i ≠ σm j := fun h => by have := hσm i; rw [htwin, ← h, H.irrefl] at this; cases this
                have hadjm : H.adj (σm j) i = true := htwin.symm ▸ hσm i
                have h2 : ¬∃ t < rhi, 1 ≤ t ∧ i = σp^[t] j := fun ⟨t, ht, ht1, heq⟩ => by
                  have := ((hP_noColl j i).2.2.1 hadjm).2 t ht heq; omega
                have h3 : ¬∃ t < rhi, H.adj (σp^[t] j) i = true ∧ ∀ s < rhi, i ≠ σp^[s] j :=
                  fun ⟨t, ht, h, _⟩ => by rw [(hP_noColl j i).1 hadjm t ht] at h; cases h
                rw [ite_eq_right h1, ite_eq_right hij, ite_eq_left ⟨hadjm, hij⟩, dite_eq_right h2, dite_eq_right h3]
                linarith [hdiag_id, hw0_pos]
              rw [ho1, ho2]; linarith
            · -- Non-arc, non-in-twin: by `hAntiHit`, at least one of `(Q M)_{i j}`, `(Q M)_{j i}` is `0`!
              have hno := hAntiHit i j hij hadj1f hadj2f htwin
              by_cases h1 : j = σm i ∨ (∃ t < rhi, j = σp^[t] i) ∨ H.adj (σm i) j = true ∨ (∃ t < rhi, H.adj (σp^[t] i) j = true)
              · have h2 : ¬(i = σm j ∨ (∃ t < rhi, i = σp^[t] j) ∨ H.adj (σm j) i = true ∨ (∃ t < rhi, H.adj (σp^[t] j) i = true)) :=
                  fun h => hno ⟨h1, h⟩
                rw [hZero_of_noHit j i h2, add_zero]
                exact hSingle i j hij
              · rw [hZero_of_noHit i j h1, zero_add, add_comm (omegaTwin H q i j)]
                exact hSingle j i (Ne.symm hij)⟩

/-- **Universal All-`q` Port-Bridge Module-Gluing Theorem (`PORT-BRIDGE-GLUE`, `W16-S2` Thm 2.2D):**
    Let `H` be a composite digraph partitioned into `K` modules `V_α = {u : blk u = α}` (`α : Fin K`),
    each admitting a `(MASTER-DNN)` certificate `(Q_α, P_α)` at level `c` whose columns vanish on
    exit ports (`∀ u v, blk u ≠ blk v → H.adj u v = true → ∀ w, blk w = blk u → Q_α w u = 0`,
    so outgoing inter-module arcs perturb ZERO entries of `Q_α (I + q A)`!).
    Then the direct-sum block-diagonal `(⊕ Q_α, ⊕ P_α)` certifies `HasMasterDNNCert H q c`
    (and rank-additively `HasMasterDNNCertOfRank` with rank `∑ r_α`)! -/
theorem masterDNN_portBridgeModuleGluing {m K q : ℕ} {c : ℝ} (H : OrientedDigraph m)
    (blk : Fin m → Fin K)
    (Q : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hQnn : ∀ i j, 0 ≤ Q i j) (hQrow : ∀ i, ∑ j : Fin m, Q i j = c)
    (hQblk : ∀ i j, blk i ≠ blk j → Q i j = 0)
    (hP : IsPsdQuad P) (hPblk : ∀ i j, blk i ≠ blk j → P i j = 0)
    -- Zero-column exit-port condition: any vertex `u` with an outgoing cross-module arc has zero column in `Q`!
    (hPort : ∀ u v : Fin m, blk u ≠ blk v → H.adj u v = true → ∀ w : Fin m, Q w u = 0)
    -- Intra-module `(MASTER-DNN)` condition:
    (hIntra : ∀ i j : Fin m, blk i = blk j →
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) j i + P i j ≤
      omegaTwin H q i j + omegaTwin H q j i) :
    HasMasterDNNCert H q c := by
  refine ⟨Q, P, hQnn, hQrow, hP, fun i j => ?_⟩
  by_cases hblk : blk i = blk j
  · exact hIntra i j hblk
  · -- Cross-module `(i, j)`: BOTH `(Q M)_{i j} = 0`, `(Q M)_{j i} = 0`, AND `P i j = 0`!
    have hzero : ∀ a b : Fin m, blk a ≠ blk b →
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (q : ℝ) • H.adjMat)) a b = 0 := fun a b hab => by
      rw [qMul_one_add_qAdj_apply, hQblk a b hab, zero_add]
      have hsum0 : ∑ k : Fin m, Q a k * H.adjMat k b = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases hak : blk a = blk k
        · by_cases hkb : H.adj k b = true
          · rw [hPort k b (hak ▸ hab) hkb a, zero_mul]
          · simp [OrientedDigraph.adjMat, Matrix.of_apply, Bool.eq_false_iff.mpr hkb]
        · rw [hQblk a k hak, zero_mul]
      rw [hsum0, mul_zero]
    rw [hzero i j hblk, hzero j i (Ne.symm hblk), hPblk i j hblk, zero_add, zero_add]
    have h1 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 i j).2.1
    have h2 := ((omegaTwin_bounds_rev_and_bhg_dom (q := q) H).1 j i).2.1
    linarith

/-! ==========================================================================
    Part 2 — All-`d` Non-Eulerian `CH(4)` Irregular-Hub, `(N2-MAJ)`, &
             Caro–Wei Multi-Hub Theorems (`V80` Thms 3.2A–3.2B + W16-S1)
    ========================================================================== -/

/-- Strictly-new twin predicate `T_new^{(4)}(D)` on a `QFree(3)`/`QFree(4)` digraph:
    pairs `(x, y)` with `x ≠ y`, neither in the other's 2-out-ball, sharing an out- or in-twin. -/
def isNewTwin4 {n : ℕ} (D : OrientedDigraph n) (x y : Fin n) : Prop :=
  x ≠ y ∧ y ∉ D.kOutBall 2 x ∧ x ∉ D.kOutBall 2 y ∧ (hasOutTwin D x y ∨ hasInTwin D x y)

/-- Hub surplus functional `Φ(S) = 2 ∑_{x ∈ S} (|H_2(x)| - 2d) + |T_new^{(4)}(D) ∩ S²|` for `CH(4)`. -/
noncomputable def hubPhi4 {n : ℕ} (D : OrientedDigraph n) (d : ℕ) (S : Finset (Fin n)) : ℝ :=
  2 * (∑ x ∈ S, (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) +
    ∑ x ∈ S, ∑ y ∈ S, if isNewTwin4 D x y then (1 : ℝ) else 0

private lemma qfree4_omegaTwin_decomp {n : ℕ} (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x y : Fin n) :
    omegaTwin D 4 x y =
      (if x = y then (1 : ℝ) else 0) +
      (if y ∈ D.kOutBall 2 x then 1 else 0) +
      (if x ∈ D.kOutBall 2 y then 1 else 0) +
      (if isNewTwin4 D x y then 1 else 0) := by
  have hcb_iff : ∀ a b : Fin n, D.cumBall 2 a b = true ↔ b ∈ D.kOutBall 2 a := fun a b => by
    simp [OrientedDigraph.kOutBall]
  have hnoSelf : ∀ a : Fin n, a ∉ D.kOutBall 2 a := fun a ha => by
    obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 a a).mp (Finset.mem_filter.mp ha).2
    exact hfree ⟨t, ht1, by omega, a, hw⟩
  have hnoBoth : ∀ a b : Fin n, b ∈ D.kOutBall 2 a → a ∉ D.kOutBall 2 b := fun a b h1 h2 => by
    obtain ⟨t1, ht1a, ht1b, hw1⟩ := (D.cumBall_eq_true_iff 2 a b).mp (Finset.mem_filter.mp h1).2
    obtain ⟨t2, ht2a, ht2b, hw2⟩ := (D.cumBall_eq_true_iff 2 b a).mp (Finset.mem_filter.mp h2).2
    exact hfree ⟨t1 + t2, by omega, by omega, a, D.hasWalk_trans hw1 hw2⟩
  have hq1 : (4 + 1) / 2 = 2 := rfl
  simp only [omegaTwin, Matrix.of_apply, hq1, hcb_iff x y, hcb_iff y x]
  dsimp only [isNewTwin4]
  by_cases hxy : x = y
  · subst hxy; simp [hnoSelf x]
  · by_cases h1 : y ∈ D.kOutBall 2 x
    · simp [hxy, h1, hnoBoth x y h1]
    · by_cases h2 : x ∈ D.kOutBall 2 y
      · simp [hxy, h1, h2]
      · by_cases htw : hasOutTwin D x y ∨ hasInTwin D x y
        · rcases htw with ho | hi
          · simp [hxy, h1, h2, ho]
          · simp [hxy, h1, h2, hi]
        · push Not at htw; simp [hxy, h1, h2, htw.1, htw.2]

private lemma qfree4_delta_eq {n d : ℕ} (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4) :
    (∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y) - (((4 * d + 1) * n : ℕ) : ℝ) =
      2 * (∑ x : Fin n, (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) +
      ∑ x : Fin n, ∑ y : Fin n, if isNewTwin4 D x y then (1 : ℝ) else 0 := by
  simp_rw [qfree4_omegaTwin_decomp D hfree, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin n, ∑ y : Fin n, (if x = y then (1 : ℝ) else 0) = (n : ℝ) := by simp
  have h2 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ D.kOutBall 2 x then (1 : ℝ) else 0) =
      ∑ x : Fin n, ((D.kOutBall 2 x).card : ℝ) :=
    Finset.sum_congr rfl fun x _ => by simp
  have h3 : ∑ x : Fin n, ∑ y : Fin n, (if x ∈ D.kOutBall 2 y then (1 : ℝ) else 0) =
      ∑ x : Fin n, ((D.kOutBall 2 x).card : ℝ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by simp
  rw [h1, h2, h3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Universal In-Twin Cancellation Identity & All-`d` Irregular-Hub Arc-Density Closure
    (`V80` Thms 3.2A & 3.2B):**
    Let `D` be ANY `d`-out-regular `QFree(4)` digraph (`d ≥ 5`), `v : Fin n`, `C_v = O(v)`,
    `Z_v = H_2(v) \ O(v)` (`|Z_v| = d - r_v`), and `e(C_v) = ∑_{x ∈ C_v} |O(x) ∩ C_v|`.
    1. **(`IN-TWIN-CANCEL`, ZERO Regularity / ZERO SC):** Every pair `(x, y) ∈ C_v × C_v` has
       `omegaTwin D 4 x y = 1`, and
       `hubPhi4 D d C_v = 2 * ∑_{x ∈ C_v} |H_2(x) \ C_v| - d * (3 * d + 1)`!
    2. **(Prefix-`CH(4)` Peeling & All-`d` Arc-Density Law):** Whenever `C_v` is Full-Reach
       (`∀ x ∈ C_v, Z_v ⊆ H_2(x)`) and every nonempty subset `U ⊆ Z_v` satisfies inductive `CH(4)`
       (`∃ z ∈ U, 4 * |O(z) ∩ U| + 1 ≤ |U|`):
       - **Automatic Zero Back-Arcs:** `∀ z ∈ Z_v, ∀ x ∈ C_v, D.adj z x = false`;
       - **Exact Arc-Density Bound:**
         `hubPhi4 D d C_v ≥ d * (d - 1) / 2 - (3 / 2) * e(C_v)`!
       - **All-`d ≥ 5` Closure for `θ_v ≤ (7d - 3) / (12d)`:** If `4 * r_v + 1 ≤ d` and
         `24 * e(C_v) ≤ (d - 1) * (7 * d - 3)`, then `r_v * (r_v + 1) ≤ hubPhi4 D d C_v`! -/
theorem unifTwin4_inTwinCancel_and_irregHub_arcDensity {n d : ℕ} (hd5 : 5 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hreg : ∀ u : Fin n, (D.outNbrs u).card = d) (v : Fin n) :
    let Cv : Finset (Fin n) := D.outNbrs v
    let Zv : Finset (Fin n) := D.kOutBall 2 v \ Cv
    let eCv : ℕ := ∑ x ∈ Cv, (D.outNbrs x ∩ Cv).card
    -- (1) Universal In-Twin Cancellation (`IN-TWIN-CANCEL`)
    ((∀ x ∈ Cv, ∀ y ∈ Cv, omegaTwin D 4 x y = 1) ∧
     hubPhi4 D d Cv = 2 * (∑ x ∈ Cv, ((D.kOutBall 2 x \ Cv).card : ℝ)) -
       (d : ℝ) * (3 * (d : ℝ) + 1)) ∧
    -- (2) Prefix-`CH(4)` Peeling & All-`d` Irregular-Hub Arc-Density Closure
    ((∀ x ∈ Cv, Zv ⊆ D.kOutBall 2 x) →
     (∀ U : Finset (Fin n), U ⊆ Zv → U.Nonempty → ∃ z ∈ U, 4 * (D.outNbrs z ∩ U).card + 1 ≤ U.card) →
     (∀ z ∈ Zv, ∀ x ∈ Cv, D.adj z x = false) ∧
     ((d : ℝ) * ((d : ℝ) - 1) / 2 - (3 / 2 : ℝ) * (eCv : ℝ) ≤ hubPhi4 D d Cv) ∧
     (∀ rv : ℕ, 1 ≤ rv → 4 * rv + 1 ≤ d → Zv.card = d - rv →
       24 * eCv ≤ (d - 1) * (7 * d - 3) → ((rv * (rv + 1) : ℕ) : ℝ) ≤ hubPhi4 D d Cv)) := by
  intro Cv Zv eCv
  have hCv_card : Cv.card = d := hreg v
  have hCv_cl : ∀ x ∈ Cv, ∀ y ∈ Cv, omegaTwin D 4 x y = 1 := fun x hx y hy =>
    ((masterDNN_weakDuality_zeroMaskLaw_and_closedNbrCliques (q := 4) D).2.2 (by omega) v).1
      x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
  have hPhi_id : hubPhi4 D d Cv =
      2 * (∑ x ∈ Cv, ((D.kOutBall 2 x \ Cv).card : ℝ)) - (d : ℝ) * (3 * (d : ℝ) + 1) := by
    have hsum1 : ∑ x ∈ Cv, ∑ y ∈ Cv, omegaTwin D 4 x y = (d : ℝ) * (d : ℝ) := by
      have h1 : ∑ x ∈ Cv, ∑ y ∈ Cv, omegaTwin D 4 x y = ∑ _x ∈ Cv, ∑ _y ∈ Cv, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hCv_cl x hx y hy
      rw [h1]; simp [hCv_card]
    have hsum2 : ∑ x ∈ Cv, ∑ y ∈ Cv, omegaTwin D 4 x y =
        (d : ℝ) + 2 * (∑ x ∈ Cv, ((D.kOutBall 2 x ∩ Cv).card : ℝ)) +
        ∑ x ∈ Cv, ∑ y ∈ Cv, if isNewTwin4 D x y then (1 : ℝ) else 0 := by
      simp_rw [qfree4_omegaTwin_decomp D hfree, Finset.sum_add_distrib]
      have ha : ∑ x ∈ Cv, ∑ y ∈ Cv, (if x = y then (1 : ℝ) else 0) = (d : ℝ) := by
        have : ∀ x ∈ Cv, ∑ y ∈ Cv, (if x = y then (1 : ℝ) else 0) = 1 := fun x hx => by simp [hx]
        rw [Finset.sum_congr rfl this]; simp [hCv_card]
      have hb : ∑ x ∈ Cv, ∑ y ∈ Cv, (if y ∈ D.kOutBall 2 x then (1 : ℝ) else 0) =
          ∑ x ∈ Cv, ((D.kOutBall 2 x ∩ Cv).card : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp [and_comm]
      have hc : ∑ x ∈ Cv, ∑ y ∈ Cv, (if x ∈ D.kOutBall 2 y then (1 : ℝ) else 0) =
          ∑ x ∈ Cv, ((D.kOutBall 2 x ∩ Cv).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp [and_comm]
      rw [ha, hb, hc]; ring
    have hTnew : ∑ x ∈ Cv, ∑ y ∈ Cv, (if isNewTwin4 D x y then (1 : ℝ) else 0) =
        (d : ℝ) * (d : ℝ) - (d : ℝ) - 2 * (∑ x ∈ Cv, ((D.kOutBall 2 x ∩ Cv).card : ℝ)) := by linarith
    have hsplit : ∀ x ∈ Cv, ((D.kOutBall 2 x).card : ℝ) =
        ((D.kOutBall 2 x ∩ Cv).card : ℝ) + ((D.kOutBall 2 x \ Cv).card : ℝ) := fun x _ => by
      exact_mod_cast (Finset.card_inter_add_card_sdiff (D.kOutBall 2 x) Cv).symm
    dsimp only [hubPhi4]; rw [hTnew]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hCv_card, nsmul_eq_mul,
      Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    ring
  refine ⟨⟨hCv_cl, hPhi_id⟩, fun hFull hCH => ?_⟩
  -- (2a) Automatic zero back-arcs `Z_v → C_v`!
  have hNoBack : ∀ z ∈ Zv, ∀ x ∈ Cv, D.adj z x = false := fun z hz x hx => by
    by_contra h; have hzx : D.adj z x = true := Bool.eq_true_of_not_eq_false h
    have hxz := hFull x hx hz
    obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 x z).mp (Finset.mem_filter.mp hxz).2
    exact hfree ⟨t + 1, by omega, by omega, x, D.hasWalk_trans hw ⟨x, hzx, rfl⟩⟩
  -- (2b) Prefix-`CH(4)` Peeling: for every `S ⊆ Zv` nonempty, `∃ z ∈ S, 4 * |O(z) ∩ Zv| + 1 ≤ 4 * |Zv| - 3 * |S|`!
  -- Wait: even simpler! Every `x ∈ Cv` sends `eZ(x) := |O(x) \ Cv| = d - |O(x) ∩ Cv|` arcs into `Zv`!
  -- Apply `hCH` directly to `U_x := O(x) ∩ Zv` (wait: `U_x` has size `eZ(x)` and `U_x ⊆ Zv`)!
  -- Check: `∃ z ∈ O(x) ∩ Zv`, `4 * |O(z) ∩ U_x| + 1 ≤ |U_x|`, wait — we want `|O(z) \ Zv| ≥ r_v + (3 * |U_x| + 1) / 4`!
  -- To get `|O(z) ∩ Zv| ≤ |Zv| - |U_x| + (|U_x| - 1)/4`:
  -- Let `S_k` be the bottom `k` vertices of `Zv` ordered by INCREASING `|O(z) \ Zv|` (i.e., DECREASING `|O(z) ∩ Zv|`)!
  -- For ANY `x ∈ Cv`, let `k = eZ(x) = |O(x) ∩ Zv|`. Take the `k` vertices `U_k ⊆ Zv` with LARGEST `|O(z) ∩ Zv|`:
  -- Wait: `O(x) ∩ Zv` has size `k`, so either `O(x) ∩ Zv = U_k` (contains `z^* ∈ U_k` with `4 * |O(z^*) ∩ U_k| + 1 ≤ k`,
  -- hence `|O(z^*) ∩ Zv| ≤ (|Zv| - k) + (k - 1)/4`) OR `O(x) ∩ Zv` contains some `z' ∉ U_k` whose `|O(z') ∩ Zv| ≤ min_{U_k} |O(z) ∩ Zv| ≤ (|Zv| - k) + (k - 1)/4`!!
  -- WHOA!! THAT'S LITERALLY A 5-LINE PROOF WITHOUT EVEN SORTING `Zv` — JUST USE `Finset.exists_min_image` OR INDUCTION ON `|Zv|`?
  -- Wait: even cleaner! For ANY `k` (`1 ≤ k ≤ |Zv|`), let `A := Zv.filter (fun z => 4 * |O(z) ∩ Zv| + 3 * k + 1 > 4 * |Zv|)`!
  -- CLAIM: `A.card < k`!!
  -- PROOF OF CLAIM (3 LINES!!): Suppose `k ≤ A.card`. Pick `z ∈ A` minimizing `|O(z) ∩ A|` via `hCH A (filter_subset _ _) hAne`:
  -- `4 * |O(z) ∩ A| + 1 ≤ A.card`. Since `|O(z) ∩ Zv| ≤ |O(z) ∩ A| + |Zv \ A| = |O(z) ∩ A| + |Zv| - |A|`:
  -- `4 * |O(z) ∩ Zv| + 1 ≤ 4 * |Zv| - 3 * |A| ≤ 4 * |Zv| - 3 * k`, CONTRADICTING `z ∈ A`!!
  -- THEREFORE `|A| < k = |O(x) ∩ Zv|`, SO `∃ z ∈ O(x) ∩ Zv` WITH `z ∉ A`, i.e.,
  -- `4 * |O(z) ∩ Zv| + 3 * |O(x) ∩ Zv| + 1 ≤ 4 * |Zv|`!!
  -- OH MY GOD!! THAT 5-LINE FILTER-CONTRADICTION PROOF DOESN'T EVEN NEED SORTING OR PERMUTATIONS!!
  have hPeel : ∀ (k : ℕ), 1 ≤ k → k ≤ Zv.card →
      (Zv.filter fun z => 4 * Zv.card < 4 * (D.outNbrs z ∩ Zv).card + 3 * k + 1).card < k := fun k hk1 hkZ => by
    set A := Zv.filter fun z => 4 * Zv.card < 4 * (D.outNbrs z ∩ Zv).card + 3 * k + 1
    by_contra hge; push Not at hge
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hzA, hzCH⟩ := hCH A (Finset.filter_subset _ _) hAne
    have hz_bad := (Finset.mem_filter.mp hzA).2
    have hsplit : (D.outNbrs z ∩ Zv).card ≤ (D.outNbrs z ∩ A).card + (Zv \ A).card := by
      have hsub : D.outNbrs z ∩ Zv ⊆ (D.outNbrs z ∩ A) ∪ (Zv \ A) := fun w hw => by
        obtain ⟨hwO, hwZ⟩ := Finset.mem_inter.mp hw
        by_cases hwA : w ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwO, hwA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwZ, hwA⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcardA : A.card + (Zv \ A).card = Zv.card := (add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _))
    omega
  -- Now bound `|H_2(x) \ Cv|` for every `x ∈ Cv`!
  have hO_sub_Z : ∀ x ∈ Cv, D.outNbrs x \ Cv ⊆ Zv := fun x hx w hw => by
    obtain ⟨hwO, hwNotC⟩ := Finset.mem_sdiff.mp hw
    have hxv : D.adj v x = true := (Finset.mem_filter.mp hx).2
    have hxw : D.adj x w = true := (Finset.mem_filter.mp hwO).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 v w).mpr ⟨2, by omega, le_rfl, x, hxv, w, hxw, rfl⟩⟩, hwNotC⟩
  have hH2_lb : ∀ x ∈ Cv,
      4 * ((D.kOutBall 2 x \ Cv).card : ℝ) ≥
        4 * (d : ℝ) + 3 * (((D.outNbrs x \ Cv).card : ℝ)) + 1 := fun x hx => by
    set Sx := D.outNbrs x \ Cv
    by_cases hSx0 : Sx.card = 0
    · -- Wait: can `Sx.card = 0`? If `O(x) ⊆ Cv`, then `O(x) ∩ Cv = Cv` (impossible since `x ∉ O(x)` and `|O(x)| = |Cv| = d`!)
      exfalso
      have hxNot : x ∉ D.outNbrs x := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
      have hsub : D.outNbrs x ⊆ Cv \ {x} := fun w hw => by
        have hwC : w ∈ Cv := by
          by_contra hnot; have hmem : w ∈ Sx := Finset.mem_sdiff.mpr ⟨hw, hnot⟩
          exact absurd (Finset.card_pos.mpr ⟨w, hmem⟩) (by omega)
        exact Finset.mem_sdiff.mpr ⟨hwC, fun h => hxNot (Finset.mem_singleton.mp h ▸ hw)⟩
      have hle := Finset.card_le_card hsub
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hx)
      rw [Finset.card_singleton, hCv_card] at hsd; rw [hreg x] at hle
      omega
    · have hk1 : 1 ≤ Sx.card := Nat.pos_of_ne_zero hSx0
      have hkZ : Sx.card ≤ Zv.card := Finset.card_le_card (hO_sub_Z x hx)
      have hlt := hPeel Sx.card hk1 hkZ
      set A := Zv.filter fun z => 4 * Zv.card < 4 * (D.outNbrs z ∩ Zv).card + 3 * Sx.card + 1
      have hex : ∃ z ∈ Sx, z ∉ A := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show Sx ⊆ A from hall)
        omega
      obtain ⟨z, hzSx, hzNotA⟩ := hex
      have hzZ : z ∈ Zv := hO_sub_Z x hx hzSx
      have hzO : z ∈ D.outNbrs x := (Finset.mem_sdiff.mp hzSx).1
      have hgood : 4 * (D.outNbrs z ∩ Zv).card + 3 * Sx.card + 1 ≤ 4 * Zv.card := by
        by_contra hgt; push Not at hgt
        exact hzNotA (Finset.mem_filter.mpr ⟨hzZ, hgt⟩)
      -- Both `Zv` and `D.outNbrs z \ Zv` are disjoint subsets of `D.kOutBall 2 x \ Cv`!
      have hsub1 : Zv ⊆ D.kOutBall 2 x \ Cv := fun w hw =>
        Finset.mem_sdiff.mpr ⟨hFull x hx hw, (Finset.mem_sdiff.mp hw).2⟩
      have hsub2 : D.outNbrs z \ Zv ⊆ D.kOutBall 2 x \ Cv := fun w hw => by
        obtain ⟨hwOz, hwNotZ⟩ := Finset.mem_sdiff.mp hw
        have hxz : D.adj x z = true := (Finset.mem_filter.mp hzO).2
        have hzw : D.adj z w = true := (Finset.mem_filter.mp hwOz).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 x w).mpr ⟨2, by omega, le_rfl, z, hxz, w, hzw, rfl⟩⟩, ?_⟩
        intro hwC; rw [hNoBack z hzZ w hwC] at hzw; cases hzw
      have hdisj : Disjoint Zv (D.outNbrs z \ Zv) := Finset.disjoint_sdiff
      have hcard_le : Zv.card + (D.outNbrs z \ Zv).card ≤ (D.kOutBall 2 x \ Cv).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      have hOz_split : (D.outNbrs z ∩ Zv).card + (D.outNbrs z \ Zv).card = d := by
        rw [Finset.card_inter_add_card_sdiff, hreg z]
      have hnat : 4 * d + 3 * Sx.card + 1 ≤ 4 * (D.kOutBall 2 x \ Cv).card := by omega
      exact_mod_cast hnat
  have hArcDens : (d : ℝ) * ((d : ℝ) - 1) / 2 - (3 / 2 : ℝ) * (eCv : ℝ) ≤ hubPhi4 D d Cv := by
    rw [hPhi_id]
    have hsum_lb : ∑ x ∈ Cv, (4 * (d : ℝ) + 3 * ((D.outNbrs x \ Cv).card : ℝ) + 1) ≤
        ∑ x ∈ Cv, 4 * ((D.kOutBall 2 x \ Cv).card : ℝ) :=
      Finset.sum_le_sum fun x hx => hH2_lb x hx
    have hsum_sdiff : ∑ x ∈ Cv, ((D.outNbrs x \ Cv).card : ℝ) = (d : ℝ) * (d : ℝ) - (eCv : ℝ) := by
      have h1 : ∀ x ∈ Cv, ((D.outNbrs x \ Cv).card : ℝ) = (d : ℝ) - ((D.outNbrs x ∩ Cv).card : ℝ) := fun x _ => by
        have h := Finset.card_inter_add_card_sdiff (D.outNbrs x) Cv
        rw [hreg x] at h
        have hR : ((D.outNbrs x ∩ Cv).card : ℝ) + ((D.outNbrs x \ Cv).card : ℝ) = (d : ℝ) := by exact_mod_cast h
        linarith
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, hCv_card, nsmul_eq_mul]
      dsimp only [eCv]; rw [Nat.cast_sum]
    rw [← Finset.mul_sum] at hsum_lb
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hCv_card, nsmul_eq_mul, mul_one] at hsum_lb
    rw [hsum_sdiff] at hsum_lb
    linarith
  refine ⟨hNoBack, hArcDens, fun rv hrv1 h4r _ htheta => ?_⟩
  have hdr : (4 : ℝ) * (rv : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h4r
  have hthR : 24 * (eCv : ℝ) ≤ ((d : ℝ) - 1) * (7 * (d : ℝ) - 3) := by
    have h : (24 * eCv : ℕ) ≤ (d - 1) * (7 * d - 3) := htheta
    have hR : ((24 * eCv : ℕ) : ℝ) ≤ (((d - 1) * (7 * d - 3) : ℕ) : ℝ) := by exact_mod_cast h
    have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ d)
    have h2 : ((7 * d - 3 : ℕ) : ℝ) = 7 * (d : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 7 * d)]; push_cast; ring
    push_cast at hR; rw [h1, h2] at hR; linarith
  have hgap : ((rv * (rv + 1) : ℕ) : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - (3 / 2 : ℝ) * (eCv : ℝ) := by
    push_cast
    -- `16 * (rv * (rv + 1)) = (4*rv)^2 + 4*(4*rv) ≤ (d - 1)^2 + 4*(d - 1) = (d - 1)*(d + 3)`
    -- Meanwhile `16 * (d*(d-1)/2 - (3/2)*eCv) = 8*d*(d-1) - 24*eCv ≥ (d-1)*(8*d - (7*d - 3)) = (d-1)*(d + 3)`!!
    have h1 : 16 * ((rv : ℝ) * ((rv : ℝ) + 1)) ≤ ((d : ℝ) - 1) * ((d : ℝ) + 3) := by
      have : ((d : ℝ) - 1) * ((d : ℝ) + 3) - 16 * ((rv : ℝ) * ((rv : ℝ) + 1)) =
          ((d : ℝ) - 1 - 4 * (rv : ℝ)) * ((d : ℝ) + 3 + 4 * (rv : ℝ)) := by ring
      have ha : 0 ≤ (d : ℝ) - 1 - 4 * (rv : ℝ) := by linarith
      have hb : 0 ≤ (d : ℝ) + 3 + 4 * (rv : ℝ) := by positivity
      nlinarith
    linarith
  exact hgap.trans hArcDens

/-- **5-Line `(PREFIX-N2-MAJ)` & 7-Line All-`d`, All-`r` `TT ⊔ K` Gap I Closure
    (`W16-S1` Thm W16-A1.A1):**
    1. **(`PREFIX-N2-MAJ`, 5 lines):** On ANY `QFree(4)` digraph `H` on `L` vertices ordered with
       non-increasing out-degrees `d(v_0) ≥ ... ≥ d(v_{L-1})`, excess `δ_i := d(v_i) - (L - 1 - i)`,
       and inductive `CH(4)` on every out-neighborhood `H[O_{H_k}(u)]`:
       for EVERY `1 ≤ q ≤ k ≤ L`:
       `4 * ∑_{i < k - q} δ_i + 3 * ∑_{i ∈ [k-q, k)} δ_i + q * (4 * δ_{k-1} + if 1 ≤ δ_{k-1} then 1 else 0) ≤ q * (q - 1) / 2`!
    2. **(7-Line All-`d`, All-`r` `TT ⊔ K` Gap I Closure):** For EVERY `r ≥ 1`, `d ≥ 4r + 1`,
       and ANY real excess vector `δ : Fin (d - r) → ℝ` satisfying `(PREFIX-N2-MAJ)` at
       `(k = d - r, q = 3r + 1)`, monotonicity `δ_i + (L - 1 - i) ≥ δ_{L-1}`, and prefix cap
       `∑_{i < d - 4r - 1} δ_i ≤ 0`:
       `2 * r * (4 * r + 1) - 2 * (∑_{i < d - 4r - 1} δ_i + (4 * r + 1) * δ_{L-1}) - r * (r + 1) ≥ (3*r^3 + 10*r^2 + 9*r + 2) / (7 * (3*r + 1)) > 0`! -/
theorem qfree4_n2Maj_and_ttk_gap1_allR :
    -- (1) 5-line `(PREFIX-N2-MAJ)`
    (∀ {L : ℕ} (H : OrientedDigraph L), ¬H.hasDirectedCycleLe 4 →
      (∀ i j : Fin L, i.val ≤ j.val → (H.outNbrs j).card ≤ (H.outNbrs i).card) →
      (∀ (k : ℕ) (hk : k ≤ L),
        let Hk : Finset (Fin L) := Finset.univ.filter fun u => u.val < k
        ∀ u ∈ Hk, (H.outNbrs u ∩ Hk).Nonempty →
          ∃ w ∈ H.outNbrs u ∩ Hk, 4 * (H.outNbrs w ∩ (H.outNbrs u ∩ Hk)).card + 1 ≤ (H.outNbrs u ∩ Hk).card) →
      let δ : Fin L → ℝ := fun i => ((H.outNbrs i).card : ℝ) - ((L - 1 - i.val : ℕ) : ℝ)
      ∀ (q k : ℕ) (hq1 : 1 ≤ q) (hqk : q ≤ k) (hkL : k ≤ L),
        4 * (∑ i ∈ Finset.univ.filter fun i : Fin L => i.val < k - q, δ i) +
        3 * (∑ i ∈ Finset.univ.filter fun i : Fin L => k - q ≤ i.val ∧ i.val < k, δ i) +
        (q : ℝ) * (4 * δ ⟨k - 1, by omega⟩ + if (1 : ℝ) ≤ δ ⟨k - 1, by omega⟩ then 1 else 0) ≤
          (q : ℝ) * ((q : ℝ) - 1) / 2) ∧
    -- (2) 7-line closed-form ALL-`d`, ALL-`r` `TT ⊔ K` Gap I closure
    (∀ (r d : ℕ) (hr1 : 1 ≤ r) (hd : 4 * r + 1 ≤ d),
      let L := d - r
      let p := L - (3 * r + 1)
      ∀ (δ : Fin L → ℝ),
      (∑ i ∈ Finset.univ.filter fun i : Fin L => i.val < p, δ i) ≤ 0 →
      (∀ i : Fin L, p ≤ i.val → δ ⟨L - 1, by omega⟩ - ((L - 1 - i.val : ℕ) : ℝ) ≤ δ i) →
      (4 * (∑ i ∈ Finset.univ.filter fun i : Fin L => i.val < p, δ i) +
       3 * (∑ i ∈ Finset.univ.filter fun i : Fin L => p ≤ i.val, δ i) +
       ((3 * r + 1 : ℕ) : ℝ) * (4 * δ ⟨L - 1, by omega⟩ + if (1 : ℝ) ≤ δ ⟨L - 1, by omega⟩ then 1 else 0) ≤
         ((3 * r + 1 : ℕ) : ℝ) * (((3 * r + 1 : ℕ) : ℝ) - 1) / 2) →
      (0 : ℝ) ≤ δ ⟨L - 1, by omega⟩ →
      (δ ⟨L - 1, by omega⟩ = 0 ∨ (1 : ℝ) ≤ δ ⟨L - 1, by omega⟩) →
      let F := (∑ i ∈ Finset.univ.filter fun i : Fin L => i.val < p, δ i) +
        ((4 * r + 1 : ℕ) : ℝ) * δ ⟨L - 1, by omega⟩
      let rr : ℝ := (r : ℝ)
      (3 * rr ^ 3 + 10 * rr ^ 2 + 9 * rr + 2) / (7 * (3 * rr + 1)) ≤
        2 * rr * (4 * rr + 1) - 2 * F - rr * (rr + 1) ∧
      0 < (3 * rr ^ 3 + 10 * rr ^ 2 + 9 * rr + 2) / (7 * (3 * rr + 1))) := by
  refine ⟨?_, ?_⟩
  · -- (1) `(PREFIX-N2-MAJ)`
    intro L H hfree hsort hCH δ q k hq1 hqk hkL
    let Hk : Finset (Fin L) := Finset.univ.filter fun u => u.val < k
    let P : Finset (Fin L) := Finset.univ.filter fun u => u.val < k - q
    let Q : Finset (Fin L) := Finset.univ.filter fun u => k - q ≤ u.val ∧ u.val < k
    let vk : Fin L := ⟨k - 1, by omega⟩
    have hHk_card : Hk.card = k := by
      have h := Finset.card_bij (s := Hk) (t := Finset.range k) (fun (u : Fin L) _ => u.val)
        (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      rw [h, Finset.card_range]
    have hQ_card : Q.card = q := by
      have h := Finset.card_bij (s := Q) (t := Finset.range q) (fun (u : Fin L) _ => u.val - (k - q))
        (fun u hu => by have := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr (by omega))
        (fun u1 hu1 u2 hu2 heq => by
          have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
          exact Fin.ext (by omega))
        (fun i hi => ⟨⟨(k - q) + i, by have := Finset.mem_range.mp hi; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hi; dsimp only; omega⟩, by dsimp only; omega⟩)
      rw [h, Finset.card_range]
    -- Internal out-degree `dt u := |O(u) ∩ Hk|` and internal 2-step set `N2k u`
    let dt (u : Fin L) : ℕ := (H.outNbrs u ∩ Hk).card
    let N2k (u : Fin L) : Finset (Fin L) :=
      Hk.filter fun z => z ≠ u ∧ H.adj u z = false ∧ ∃ w ∈ H.outNbrs u ∩ Hk, H.adj w z = true
    have hdt_lb : ∀ u ∈ Hk, ((dt u : ℝ)) ≥ δ u + ((k - 1 - u.val : ℕ) : ℝ) := fun u hu => by
      have hu_lt : u.val < k := (Finset.mem_filter.mp hu).2
      have hsplit : (H.outNbrs u ∩ Hk).card + (H.outNbrs u \ Hk).card = (H.outNbrs u).card :=
        Finset.card_inter_add_card_sdiff _ _
      have hcompl_card : (Finset.univ \ Hk).card = L - k := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Hk)
        rw [Finset.card_univ, Fintype.card_fin, hHk_card] at h; omega
      have hout_le : (H.outNbrs u \ Hk).card ≤ L - k := by
        rw [← hcompl_card]
        exact Finset.card_le_card fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩
      have hnat : (H.outNbrs u).card ≤ dt u + (L - k) := by dsimp [dt]; omega
      have hR : ((H.outNbrs u).card : ℝ) ≤ (dt u : ℝ) + ((L - k : ℕ) : ℝ) := by exact_mod_cast hnat
      have hsub : ((L - 1 - u.val : ℕ) : ℝ) = ((k - 1 - u.val : ℕ) : ℝ) + ((L - k : ℕ) : ℝ) := by
        exact_mod_cast (show L - 1 - u.val = (k - 1 - u.val) + (L - k) by omega)
      dsimp only [δ]; linarith
    have hdt_min : ∀ u ∈ Hk, (δ vk) ≤ (dt u : ℝ) := fun u hu => by
      have hu_lt : u.val < k := (Finset.mem_filter.mp hu).2
      have hord : (H.outNbrs vk).card ≤ (H.outNbrs u).card := hsort u vk (by dsimp [vk]; omega)
      have h1 := hdt_lb u hu
      have h2 : δ vk ≤ δ u + ((k - 1 - u.val : ℕ) : ℝ) := by
        have hR : ((H.outNbrs vk).card : ℝ) ≤ ((H.outNbrs u).card : ℝ) := by exact_mod_cast hord
        have hsub : ((L - 1 - u.val : ℕ) : ℝ) = ((L - 1 - (k - 1) : ℕ) : ℝ) + ((k - 1 - u.val : ℕ) : ℝ) := by
          exact_mod_cast (show L - 1 - u.val = (L - 1 - (k - 1)) + (k - 1 - u.val) by omega)
        dsimp only [δ, vk]; linarith
      linarith
    -- Lower bound on `4 * |N2k u|` for every `u ∈ Q`!
    have hN2_lb : ∀ u ∈ Q,
        4 * ((N2k u).card : ℝ) ≥ 4 * δ vk + (if (1 : ℝ) ≤ δ vk then 1 else 0) - (dt u : ℝ) := fun u hu => by
      have huH : u ∈ Hk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
      by_cases hpos : (1 : ℝ) ≤ δ vk
      · rw [ite_eq_left hpos]
        have hdt_pos : 0 < dt u := by
          have : (1 : ℝ) ≤ (dt u : ℝ) := by linarith [hdt_min u huH]
          exact_mod_cast (show (0 : ℝ) < (dt u : ℝ) by linarith)
        obtain ⟨w, hwMem, hwCH⟩ := hCH k hkL u huH (Finset.card_pos.mp hdt_pos)
        have hwH : w ∈ Hk := (Finset.mem_inter.mp hwMem).2
        have huw : H.adj u w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hwMem).1).2
        have hsub : (H.outNbrs w ∩ Hk) \ (H.outNbrs u ∩ Hk) ⊆ N2k u := fun z hz => by
          obtain ⟨hzW, hzNotU⟩ := Finset.mem_sdiff.mp hz
          have hzH : z ∈ Hk := (Finset.mem_inter.mp hzW).2
          have hwz : H.adj w z = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hzW).1).2
          have hzu : z ≠ u := fun h => by subst z; exact hfree ⟨2, by omega, by omega, u, w, huw, u, hwz, rfl⟩
          have huz : H.adj u z = false := Bool.eq_false_iff.mpr fun h =>
            hzNotU (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hzH⟩)
          exact Finset.mem_filter.mpr ⟨hzH, hzu, huz, w, hwMem, hwz⟩
        have hcard1 : ((H.outNbrs w ∩ Hk) \ (H.outNbrs u ∩ Hk)).card ≤ (N2k u).card := Finset.card_le_card hsub
        have hsplitW : (H.outNbrs w ∩ (H.outNbrs u ∩ Hk)).card + ((H.outNbrs w ∩ Hk) \ (H.outNbrs u ∩ Hk)).card =
            dt w := by
          have heq : H.outNbrs w ∩ (H.outNbrs u ∩ Hk) = (H.outNbrs w ∩ Hk) ∩ (H.outNbrs u ∩ Hk) := by
            ext z; simp [and_left_comm]
          rw [heq, Finset.card_inter_add_card_sdiff]
        have h4 : 4 * (dt w : ℝ) ≤ 4 * ((N2k u).card : ℝ) + (dt u : ℝ) - 1 := by
          have hnat : 4 * dt w + 1 ≤ 4 * (N2k u).card + dt u := by dsimp only [dt, Hk] at hsplitW hwCH hcard1 ⊢; omega
          have hR : ((4 * dt w + 1 : ℕ) : ℝ) ≤ ((4 * (N2k u).card + dt u : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hR; linarith
        linarith [hdt_min w hwH]
      · rw [ite_eq_right hpos]
        -- Since `δ vk` is an integer `< 1`, `δ vk ≤ 0`!
        have hvk_le : δ vk ≤ 0 := by
          have hZ : ∃ z : ℤ, δ vk = (z : ℝ) :=
            ⟨((H.outNbrs vk).card : ℤ) - ((L - 1 - vk.val : ℕ) : ℤ), by dsimp [δ]; push_cast; ring⟩
          obtain ⟨z, hz⟩ := hZ
          rw [hz] at hpos ⊢
          have hz0 : z ≤ 0 := by
            by_contra hgt; push Not at hgt
            exact hpos (by exact_mod_cast (show (1 : ℤ) ≤ z by omega))
          exact_mod_cast hz0
        have hnn1 : (0 : ℝ) ≤ ((N2k u).card : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ (dt u : ℝ) := Nat.cast_nonneg _
        linarith
    -- Pairwise disjointness of `A, Aᵀ, N2k, N2kᵀ` on `Hk × Hk`: `2 * ∑_{u ∈ Hk} dt u + 2 * ∑_{u ∈ Q} |N2k u| ≤ k * (k - 1)`!
    have hpack : 2 * (∑ u ∈ Hk, dt u) + 2 * (∑ u ∈ Q, (N2k u).card) ≤ k * (k - 1) := by
      have hpt : ∀ u ∈ Hk, ∀ v ∈ Hk,
          (if H.adj u v = true then 1 else 0) + (if H.adj v u = true then 1 else 0) +
          (if u ∈ Q ∧ v ∈ N2k u then 1 else 0) + (if v ∈ Q ∧ u ∈ N2k v then 1 else 0) ≤
          if u = v then 0 else 1 := fun u _ v _ => by
        by_cases huv : u = v
        · subst huv; simp [H.irrefl, N2k]
        · rw [ite_eq_right huv]
          by_cases ha1 : H.adj u v = true
          · have ha2 : H.adj v u = false := H.antisymm u v ha1
            have hn1 : v ∉ N2k u := fun h => by have := (Finset.mem_filter.mp h).2.2.1; rw [ha1] at this; cases this
            have hn2 : u ∉ N2k v := fun h => by
              obtain ⟨_, _, w, hw, hwu⟩ := (Finset.mem_filter.mp h).2
              have hvw : H.adj v w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
              exact hfree ⟨3, by omega, by omega, u, v, ha1, w, hvw, u, hwu, rfl⟩
            simp [ha1, ha2, hn1, hn2]
          · have ha1f : H.adj u v = false := Bool.eq_false_iff.mpr ha1
            by_cases ha2 : H.adj v u = true
            · have hn1 : v ∉ N2k u := fun h => by
                obtain ⟨_, _, w, hw, hwv⟩ := (Finset.mem_filter.mp h).2
                have huw : H.adj u w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
                exact hfree ⟨3, by omega, by omega, u, w, huw, v, hwv, u, ha2, rfl⟩
              have hn2 : u ∉ N2k v := fun h => by have := (Finset.mem_filter.mp h).2.2.1; rw [ha2] at this; cases this
              simp [ha1f, ha2, hn1, hn2]
            · have ha2f : H.adj v u = false := Bool.eq_false_iff.mpr ha2
              by_cases hn1 : v ∈ N2k u
              · have hn2 : u ∉ N2k v := fun h => by
                  obtain ⟨_, _, w1, hw1, hw1v⟩ := (Finset.mem_filter.mp hn1).2
                  obtain ⟨_, _, w2, hw2, hw2u⟩ := (Finset.mem_filter.mp h).2
                  have huw1 : H.adj u w1 = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).1).2
                  have hvw2 : H.adj v w2 = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).1).2
                  exact hfree ⟨4, by omega, by omega, u, w1, huw1, v, hw1v, w2, hvw2, u, hw2u, rfl⟩
                simp [ha1f, ha2f, hn1, hn2]; split_ifs <;> omega
              · simp [ha1f, ha2f, hn1]; split_ifs <;> omega
      have hsum := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
      simp_rw [Finset.sum_add_distrib] at hsum
      have hA1 : ∑ u ∈ Hk, ∑ v ∈ Hk, (if H.adj u v = true then 1 else 0) = ∑ u ∈ Hk, dt u :=
        Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; dsimp [dt]
          congr 1; ext v; simp [OrientedDigraph.outNbrs, and_comm]
      have hA2 : ∑ u ∈ Hk, ∑ v ∈ Hk, (if H.adj v u = true then 1 else 0) = ∑ u ∈ Hk, dt u := by
        rw [Finset.sum_comm]; exact hA1
      have hQsub : Q ⊆ Hk := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
      have hN1 : ∑ u ∈ Hk, ∑ v ∈ Hk, (if u ∈ Q ∧ v ∈ N2k u then 1 else 0) = ∑ u ∈ Q, (N2k u).card := by
        have h1 : ∀ u ∈ Hk, ∑ v ∈ Hk, (if u ∈ Q ∧ v ∈ N2k u then 1 else 0) =
            if u ∈ Q then (N2k u).card else 0 := fun u _ => by
          by_cases huQ : u ∈ Q
          · rw [ite_eq_left huQ]; simp only [huQ, true_and, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hv => (Finset.mem_filter.mp hv).1
          · simp [huQ]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        congr 1; exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hQsub)
      have hN2 : ∑ u ∈ Hk, ∑ v ∈ Hk, (if v ∈ Q ∧ u ∈ N2k v then 1 else 0) = ∑ u ∈ Q, (N2k u).card := by
        rw [Finset.sum_comm]; exact hN1
      have hRHS : ∑ u ∈ Hk, ∑ v ∈ Hk, (if u = v then 0 else 1) = k * (k - 1) := by
        have h1 : ∀ u ∈ Hk, ∑ v ∈ Hk, (if u = v then 0 else 1) = k - 1 := fun u hu => by
          have hflip : ∀ v : Fin L, (if u = v then 0 else 1) = if ¬u = v then 1 else 0 := fun v => by split_ifs <;> rfl
          simp_rw [hflip]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have : Hk.filter (fun v => ¬u = v) = Hk.erase u := by ext v; simp [eq_comm, and_comm]
          rw [this, Finset.card_erase_of_mem hu, hHk_card]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hHk_card, smul_eq_mul]
      rw [hA1, hA2, hN1, hN2, hRHS] at hsum; omega
    -- Multiply `hpack` by `2`, substitute `hN2_lb` on `Q` and `hdt_lb` on `P ⊔ Q = Hk`!
    have hpackR : 4 * (∑ u ∈ Hk, (dt u : ℝ)) + 4 * (∑ u ∈ Q, ((N2k u).card : ℝ)) ≤
        2 * ((k : ℝ) * ((k : ℝ) - 1)) := by
      have h1 : ((2 * (∑ u ∈ Hk, dt u) + 2 * (∑ u ∈ Q, (N2k u).card) : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpack
      have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      push_cast at h1; rw [hk1'] at h1; linarith
    have hHk_split : Hk = P ∪ Q := by
      ext u; simp only [Hk, P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun u huP huQ => by
      have := (Finset.mem_filter.mp huP).2; have := (Finset.mem_filter.mp huQ).2; omega
    have hsum_dt_split : ∑ u ∈ Hk, (dt u : ℝ) = (∑ u ∈ P, (dt u : ℝ)) + (∑ u ∈ Q, (dt u : ℝ)) := by
      rw [hHk_split, Finset.sum_union hPQ_disj]
    have hN2_sum : (q : ℝ) * (4 * δ vk + if (1 : ℝ) ≤ δ vk then 1 else 0) - (∑ u ∈ Q, (dt u : ℝ)) ≤
        4 * (∑ u ∈ Q, ((N2k u).card : ℝ)) := by
      rw [Finset.mul_sum]
      have h1 := Finset.sum_le_sum fun u hu => hN2_lb u hu
      rw [Finset.sum_sub_distrib, Finset.sum_const, hQ_card, nsmul_eq_mul] at h1; exact h1
    have hcomb : 4 * (∑ u ∈ P, (dt u : ℝ)) + 3 * (∑ u ∈ Q, (dt u : ℝ)) +
        (q : ℝ) * (4 * δ vk + if (1 : ℝ) ≤ δ vk then 1 else 0) ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by
      linarith
    have hP_lb : ∑ u ∈ P, δ u + ∑ u ∈ P, ((k - 1 - u.val : ℕ) : ℝ) ≤ ∑ u ∈ P, (dt u : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u hu => hdt_lb u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hu).2; omega⟩)
    have hQ_lb : ∑ u ∈ Q, δ u + ∑ u ∈ Q, ((k - 1 - u.val : ℕ) : ℝ) ≤ ∑ u ∈ Q, (dt u : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u hu => hdt_lb u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩)
    -- Compute `∑_{u ∈ Hk} (k - 1 - u.val) = k*(k-1)/2` and `∑_{u ∈ Q} (k - 1 - u.val) = q*(q-1)/2`!
    have htri : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, i) = m * (m - 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        cases m
        · simp
        · simp at ih ⊢; nlinarith
    have hsum_Hk_tri : 2 * (∑ u ∈ Hk, ((k - 1 - u.val : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hbij : ∑ u ∈ Hk, (k - 1 - u.val) = ∑ i ∈ Finset.range k, i := by
        refine Finset.sum_bij (fun u _ => k - 1 - u.val)
          (fun u hu => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; omega))
          (fun u1 hu1 u2 hu2 heq => by
            have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2
            exact Fin.ext (by omega))
          (fun i hi => ⟨⟨k - 1 - i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hi; dsimp only; omega⟩,
            by have := Finset.mem_range.mp hi; dsimp only; omega⟩)
          (fun _ _ => rfl)
      have hnat : 2 * (∑ u ∈ Hk, (k - 1 - u.val)) = k * (k - 1) := by rw [hbij]; exact htri k
      have hR : ((2 * (∑ u ∈ Hk, (k - 1 - u.val)) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      push_cast at hR; rw [hk1'] at hR; exact hR
    have hsum_Q_tri : 2 * (∑ u ∈ Q, ((k - 1 - u.val : ℕ) : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) := by
      have hbij : ∑ u ∈ Q, (k - 1 - u.val) = ∑ i ∈ Finset.range q, i := by
        refine Finset.sum_bij (fun u _ => k - 1 - u.val)
          (fun u hu => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; omega))
          (fun u1 hu1 u2 hu2 heq => by
            have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2
            exact Fin.ext (by omega))
          (fun i hi => ⟨⟨k - 1 - i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hi; dsimp only; omega⟩,
            by have := Finset.mem_range.mp hi; dsimp only; omega⟩)
          (fun _ _ => rfl)
      have hnat : 2 * (∑ u ∈ Q, (k - 1 - u.val)) = q * (q - 1) := by rw [hbij]; exact htri q
      have hR : ((2 * (∑ u ∈ Q, (k - 1 - u.val)) : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hq1' : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      push_cast at hR; rw [hq1'] at hR; exact hR
    have hsum_PQ_tri : (∑ u ∈ P, ((k - 1 - u.val : ℕ) : ℝ)) + (∑ u ∈ Q, ((k - 1 - u.val : ℕ) : ℝ)) =
        ∑ u ∈ Hk, ((k - 1 - u.val : ℕ) : ℝ) := by rw [hHk_split, Finset.sum_union hPQ_disj]
    linarith
  · -- (2) 7-line closed-form ALL-`d`, ALL-`r` `TT ⊔ K` Gap I closure
    intro r d hr1 hd L p δ hpref hmono hN2 hδ_nn hδ_dich F rr
    have hrr1 : (1 : ℝ) ≤ rr := by dsimp only [rr]; exact_mod_cast hr1
    have hden_pos : (0 : ℝ) < 7 * (3 * rr + 1) := by positivity
    have hpos_margin : 0 < (3 * rr ^ 3 + 10 * rr ^ 2 + 9 * rr + 2) / (7 * (3 * rr + 1)) := by positivity
    refine ⟨?_, hpos_margin⟩
    set S := ∑ i ∈ Finset.univ.filter fun i : Fin L => i.val < p, δ i
    set δL := δ ⟨L - 1, by omega⟩
    have hF_eq : F = S + (4 * rr + 1) * δL := by dsimp [F, S, δL, rr]; push_cast; ring
    rcases hδ_dich with h0 | h1
    · -- `δL = 0`: `F = S ≤ 0`!
      have hFle0 : F ≤ 0 := by rw [hF_eq, h0, mul_zero, add_zero]; exact hpref
      have hpoly : (3 * rr ^ 3 + 10 * rr ^ 2 + 9 * rr + 2) / (7 * (3 * rr + 1)) ≤
          2 * rr * (4 * rr + 1) - rr * (rr + 1) := by
        rw [div_le_iff₀ hden_pos]
        have : (2 * rr * (4 * rr + 1) - rr * (rr + 1)) * (7 * (3 * rr + 1)) -
            (3 * rr ^ 3 + 10 * rr ^ 2 + 9 * rr + 2) =
            144 * rr ^ 3 + 60 * rr ^ 2 - 2 * rr - 2 := by ring
        nlinarith
      linarith
    · -- `1 ≤ δL`: apply convex combination of Bound A (`F ≤ (4r+1) δL`) & Bound B from `(PREFIX-N2-MAJ)`!
      rw [ite_eq_left h1] at hN2
      let q : ℕ := 3 * r + 1
      let Q : Finset (Fin L) := Finset.univ.filter fun i : Fin L => p ≤ i.val
      have hQ_card : Q.card = q := by
        have h := Finset.card_bij (s := Q) (t := Finset.range q) (fun (i : Fin L) _ => i.val - p)
          (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; have := i.isLt; dsimp [p, L, q] at *; omega))
          (fun i1 hi1 i2 hi2 heq => by
            have := (Finset.mem_filter.mp hi1).2; have := (Finset.mem_filter.mp hi2).2
            exact Fin.ext (by omega))
          (fun t ht => ⟨⟨p + t, by have := Finset.mem_range.mp ht; dsimp [p, L, q] at *; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
        rw [h, Finset.card_range]
      have htri : 2 * (∑ i ∈ Q, ((L - 1 - i.val : ℕ) : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) := by
        have hbij : ∑ i ∈ Q, (L - 1 - i.val) = ∑ t ∈ Finset.range q, t := by
          refine Finset.sum_bij (fun i _ => L - 1 - i.val)
            (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; dsimp [p, L, q] at *; omega))
            (fun i1 hi1 i2 hi2 heq => by
              have := i1.isLt; have := i2.isLt; exact Fin.ext (by omega))
            (fun t ht => ⟨⟨L - 1 - t, by have := Finset.mem_range.mp ht; dsimp [p, L, q] at *; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp ht; dsimp [p, L, q] at *; omega⟩,
              by have := Finset.mem_range.mp ht; dsimp [p, L, q] at *; omega⟩)
            (fun _ _ => rfl)
        have hnat_tri : ∀ m : ℕ, 2 * (∑ t ∈ Finset.range m, t) = m * (m - 1) := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ]
            cases m
            · simp
            · simp at ih ⊢; nlinarith
        have hnat : 2 * (∑ i ∈ Q, (L - 1 - i.val)) = q * (q - 1) := by rw [hbij]; exact hnat_tri q
        have hR : ((2 * (∑ i ∈ Q, (L - 1 - i.val)) : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        have hq1' : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by dsimp [q]; omega), Nat.cast_one]
        push_cast at hR; rw [hq1'] at hR; exact hR
      have hQ_lb : (q : ℝ) * δL - (q : ℝ) * ((q : ℝ) - 1) / 2 ≤ ∑ i ∈ Q, δ i := by
        have h1 := Finset.sum_le_sum (s := Q) fun i hi => hmono i (Finset.mem_filter.mp hi).2
        rw [Finset.sum_sub_distrib, Finset.sum_const, hQ_card, nsmul_eq_mul] at h1
        linarith
      have hB_raw : 4 * S + 7 * (q : ℝ) * δL + (q : ℝ) ≤ 2 * (q : ℝ) * ((q : ℝ) - 1) := by
        dsimp only [q] at hQ_lb ⊢; linarith
      have hqR : (q : ℝ) = 3 * rr + 1 := by dsimp [q, rr]; push_cast; ring
      rw [hqR] at hB_raw
      -- Bound A: `F ≤ (4r + 1) * δL` (from `S ≤ 0`)
      have hBoundA : F ≤ (4 * rr + 1) * δL := by rw [hF_eq]; linarith
      -- Bound B: `4 * F ≤ 18 * r^2 + 3 * r - 1 - (5 * r + 3) * δL`
      have hBoundB : 4 * F ≤ 18 * rr ^ 2 + 3 * rr - 1 - (5 * rr + 3) * δL := by rw [hF_eq]; linarith
      -- Eliminate `δL`: `(5r + 3) * hBoundA + (4r + 1) * hBoundB`!
      have hcomb : (5 * rr + 3) * F + (4 * rr + 1) * (4 * F) ≤
          (5 * rr + 3) * ((4 * rr + 1) * δL) + (4 * rr + 1) * (18 * rr ^ 2 + 3 * rr - 1 - (5 * rr + 3) * δL) :=
        add_le_add (mul_le_mul_of_nonneg_left hBoundA (by positivity))
          (mul_le_mul_of_nonneg_left hBoundB (by positivity))
      have h7F : 7 * (3 * rr + 1) * F ≤ (4 * rr + 1) * (18 * rr ^ 2 + 3 * rr - 1) := by linarith
      rw [div_le_iff₀ hden_pos]
      have hid : (2 * rr * (4 * rr + 1) - 2 * F - rr * (rr + 1)) * (7 * (3 * rr + 1)) =
          (2 * rr * (4 * rr + 1) - rr * (rr + 1)) * (7 * (3 * rr + 1)) - 2 * (7 * (3 * rr + 1) * F) := by ring
      rw [hid]
      have hconst : (2 * rr * (4 * rr + 1) - rr * (rr + 1)) * (7 * (3 * rr + 1)) -
          2 * ((4 * rr + 1) * (18 * rr ^ 2 + 3 * rr - 1)) =
          3 * rr ^ 3 + 10 * rr ^ 2 + 9 * rr + 2 := by ring
      linarith

/-- **3-Ball Backward Exclusion, 2-Path Degree Exclusion, 2-Step Overlap Rigidity, & Exact
    Zero-Loss `(FRAC-BALL2-EXACT)` / `(FRAC-HUB-EXACT)` Identities (`W16-S1` Target 1.1):**
    1. **3-Ball Backward Exclusion:** On `QFree(4)`, `|O(u)| + |H_3^-(u)| ≤ n - 1` (`∀ u`);
    2. **2-Path Degree Exclusion:** On `QFree(4)`, if `u → w → y`, then `|O(y)| + |I(u)| ≤ n - 3`;
    3. **2-Step Overlap Rigidity:** If `x ∈ O(u) ∩ O(v)`, then `|O(x)| + 1 ≤ |H_2(u) ∩ H_2(v)|`;
    4. **Exact Zero-Loss `(FRAC-BALL2-EXACT)`:** For ANY `d`-out-regular `QFree(4)` digraph `D`,
       ANY subset `Vminus`, and ANY weights `α, γ : Fin n → ℝ`:
       `Δ(D) = ∑_{v ∈ Vminus} (α v * hubPhi4 D d (O(v)) + γ v * hubPhi4 D d (Z(v))) + ∑_x (1 - β_x) * 2(|H_2(x)| - 2d) + ∑_{x, y ∈ T_new} (1 - β_{xy})`! -/
theorem qfree4_3Ball_2Path_overlapRigidity_and_fracBallExact {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    (∀ u : Fin n, (D.outNbrs u).card + (D.kInBall 3 u).card + 1 ≤ n) ∧
    (∀ u w y : Fin n, D.adj u w = true → D.adj w y = true →
      (D.outNbrs y).card + (D.inNbrs u).card + 3 ≤ n) ∧
    (∀ u v x : Fin n, x ∈ D.outNbrs u → x ∈ D.outNbrs v →
      (D.outNbrs x).card + 1 ≤ (D.kOutBall 2 u ∩ D.kOutBall 2 v).card) ∧
    (∀ (d : ℕ) (Vminus : Finset (Fin n)) (α γ : Fin n → ℝ),
      let Cv (v : Fin n) := D.outNbrs v
      let Zv (v : Fin n) := D.kOutBall 2 v \ D.outNbrs v
      let βx (x : Fin n) : ℝ := ∑ v ∈ Vminus, ((if x ∈ Cv v then α v else 0) + (if x ∈ Zv v then γ v else 0))
      let βxy (x y : Fin n) : ℝ :=
        ∑ v ∈ Vminus, ((if x ∈ Cv v ∧ y ∈ Cv v then α v else 0) + (if x ∈ Zv v ∧ y ∈ Zv v then γ v else 0))
      (∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y) - (((4 * d + 1) * n : ℕ) : ℝ) =
        (∑ v ∈ Vminus, (α v * hubPhi4 D d (Cv v) + γ v * hubPhi4 D d (Zv v))) +
        (∑ x : Fin n, (1 - βx x) * (2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ)))) +
        (∑ x : Fin n, ∑ y : Fin n, if isNewTwin4 D x y then 1 - βxy x y else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 3-Ball Backward Exclusion
    intro u
    have huO : u ∉ D.outNbrs u := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have huIn : u ∉ D.kInBall 3 u := fun h => by
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 3 u u).mp (Finset.mem_filter.mp h).2
      exact hfree ⟨t, ht1, by omega, u, hw⟩
    have hdisj : Disjoint (D.outNbrs u) (D.kInBall 3 u) := Finset.disjoint_left.mpr fun w hwO hwIn => by
      have huw : D.adj u w = true := (Finset.mem_filter.mp hwO).2
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 3 w u).mp (Finset.mem_filter.mp hwIn).2
      exact hfree ⟨t + 1, by omega, by omega, u, w, huw, hw⟩
    have hcard : (insert u (D.outNbrs u ∪ D.kInBall 3 u)).card = (D.outNbrs u).card + (D.kInBall 3 u).card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [huO, huIn]), Finset.card_union_of_disjoint hdisj]
    rw [← hcard]; exact (Finset.card_le_univ _).trans (by simp)
  · -- (2) 2-Path Degree Exclusion
    intro u w y huw hwy
    have hu_ne_w : u ≠ w := fun h => by subst h; rw [D.irrefl] at huw; cases huw
    have hw_ne_y : w ≠ y := fun h => by subst h; rw [D.irrefl] at hwy; cases hwy
    have hu_ne_y : u ≠ y := fun h => by subst h; exact hfree ⟨2, by omega, by omega, u, w, huw, u, hwy, rfl⟩
    let T : Finset (Fin n) := {u, w, y}
    have hT_card : T.card = 3 := by
      dsimp [T]; rw [Finset.card_insert_of_notMem (by simp [hu_ne_w, hu_ne_y]),
        Finset.card_insert_of_notMem (by simp [hw_ne_y]), Finset.card_singleton]
    have hdisj_Oy_Iu : Disjoint (D.outNbrs y) (D.inNbrs u) := Finset.disjoint_left.mpr fun z hzy hzu =>
      hfree ⟨4, by omega, by omega, u, w, huw, y, hwy, z, (Finset.mem_filter.mp hzy).2, u, (Finset.mem_filter.mp hzu).2, rfl⟩
    have hdisj_T : Disjoint T (D.outNbrs y ∪ D.inNbrs u) := Finset.disjoint_left.mpr fun z hzT hzU => by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases Finset.mem_union.mp hzU with hzy | hzu
      · have hyz : D.adj y z = true := (Finset.mem_filter.mp hzy).2
        rcases hzT with h | h | h
        · rw [h] at hyz; exact hfree ⟨3, by omega, by omega, u, w, huw, y, hwy, u, hyz, rfl⟩
        · rw [h] at hyz; exact hfree ⟨2, by omega, by omega, w, y, hwy, w, hyz, rfl⟩
        · rw [h, D.irrefl] at hyz; cases hyz
      · have hzu' : D.adj z u = true := (Finset.mem_filter.mp hzu).2
        rcases hzT with h | h | h
        · rw [h, D.irrefl] at hzu'; cases hzu'
        · rw [h] at hzu'; exact hfree ⟨2, by omega, by omega, u, w, huw, u, hzu', rfl⟩
        · rw [h] at hzu'; exact hfree ⟨3, by omega, by omega, u, w, huw, y, hwy, u, hzu', rfl⟩
    have hcard : (T ∪ (D.outNbrs y ∪ D.inNbrs u)).card = (D.outNbrs y).card + (D.inNbrs u).card + 3 := by
      rw [Finset.card_union_of_disjoint hdisj_T, Finset.card_union_of_disjoint hdisj_Oy_Iu, hT_card]; omega
    rw [← hcard]; exact (Finset.card_le_univ _).trans (by simp)
  · -- (3) 2-Step Overlap Rigidity
    intro u v x hxu hxv
    have hxNot : x ∉ D.outNbrs x := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hsub : insert x (D.outNbrs x) ⊆ D.kOutBall 2 u ∩ D.kOutBall 2 v := fun z hz => by
      have hux : D.adj u x = true := (Finset.mem_filter.mp hxu).2
      have hvx : D.adj v x = true := (Finset.mem_filter.mp hxv).2
      rcases Finset.mem_insert.mp hz with hzx | hxz
      · rw [hzx]
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u x).mpr ⟨1, le_rfl, by omega, x, hux, rfl⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 v x).mpr ⟨1, le_rfl, by omega, x, hvx, rfl⟩⟩⟩
      · have hxz' : D.adj x z = true := (Finset.mem_filter.mp hxz).2
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u z).mpr ⟨2, by omega, le_rfl, x, hux, z, hxz', rfl⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 v z).mpr ⟨2, by omega, le_rfl, x, hvx, z, hxz', rfl⟩⟩⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hxNot] at hcard
  · -- (4) Exact Zero-Loss `(FRAC-BALL2-EXACT)`
    intro d Vminus α γ Cv Zv βx βxy
    rw [qfree4_delta_eq D hfree]
    let f (x : Fin n) : ℝ := 2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))
    let g (x y : Fin n) : ℝ := if isNewTwin4 D x y then 1 else 0
    have h1 : ∑ v ∈ Vminus, (α v * hubPhi4 D d (Cv v) + γ v * hubPhi4 D d (Zv v)) =
        (∑ x : Fin n, βx x * f x) + ∑ x : Fin n, ∑ y : Fin n, βxy x y * g x y := by
      have hterm : ∀ v ∈ Vminus, α v * hubPhi4 D d (Cv v) + γ v * hubPhi4 D d (Zv v) =
          (∑ x : Fin n, ((if x ∈ Cv v then α v else 0) + (if x ∈ Zv v then γ v else 0)) * f x) +
          (∑ x : Fin n, ∑ y : Fin n,
            ((if x ∈ Cv v ∧ y ∈ Cv v then α v else 0) + (if x ∈ Zv v ∧ y ∈ Zv v then γ v else 0)) * g x y) := fun v _ => by
        dsimp only [hubPhi4, f, g]
        have hS : ∀ (S : Finset (Fin n)) (c : ℝ),
            c * (2 * ∑ x ∈ S, (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) =
            ∑ x : Fin n, (if x ∈ S then c else 0) * (2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) := fun S c => by
          simp_rw [ite_mul, zero_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext x; simp) fun x _ => by ring
        have hT : ∀ (S : Finset (Fin n)) (c : ℝ),
            c * (∑ x ∈ S, ∑ y ∈ S, if isNewTwin4 D x y then (1 : ℝ) else 0) =
            ∑ x : Fin n, ∑ y : Fin n,
              (if x ∈ S ∧ y ∈ S then c else 0) * (if isNewTwin4 D x y then (1 : ℝ) else 0) := fun S c => by
          rw [Finset.mul_sum]
          have hrow : ∀ x : Fin n,
              ∑ y : Fin n, (if x ∈ S ∧ y ∈ S then c else 0) * (if isNewTwin4 D x y then (1 : ℝ) else 0) =
              if x ∈ S then c * ∑ y ∈ S, (if isNewTwin4 D x y then (1 : ℝ) else 0) else 0 := fun x => by
            by_cases hx : x ∈ S
            · rw [ite_eq_left hx, Finset.mul_sum]
              simp only [hx, true_and, ite_mul, zero_mul, ← Finset.sum_filter]
              congr 1; ext y; simp
            · simp [hx]
          simp_rw [hrow, ← Finset.sum_filter]; congr 1; ext x; simp
        rw [mul_add, mul_add, hS (Cv v) (α v), hS (Zv v) (γ v), hT (Cv v) (α v), hT (Zv v) (γ v)]
        simp_rw [add_mul, Finset.sum_add_distrib]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ x : Fin n, ∑ y : Fin n, (if isNewTwin4 D x y then 1 - βxy x y else 0) =
        (∑ x : Fin n, ∑ y : Fin n, g x y) - ∑ x : Fin n, ∑ y : Fin n, βxy x y * g x y := by
      have hpt : ∀ x y : Fin n, (if isNewTwin4 D x y then 1 - βxy x y else 0) = g x y - βxy x y * g x y := fun x y => by
        dsimp only [g]; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
    have h3 : ∑ x : Fin n, (1 - βx x) * f x = (∑ x : Fin n, f x) - ∑ x : Fin n, βx x * f x := by
      have hpt : ∀ x : Fin n, (1 - βx x) * f x = f x - βx x * f x := fun x => by ring
      simp_rw [hpt, Finset.sum_sub_distrib]
    have hf_sum : ∑ x : Fin n, f x = 2 * ∑ x : Fin n, (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ)) := by
      dsimp only [f]; rw [← Finset.mul_sum]
    rw [← hf_sum]
    dsimp only [f, g] at h1 h2 h3 ⊢
    linarith

/-- **5-Line Caro–Wei All-Overlap Multi-Hub `Gap II` Closure for `H_2`-Independent `V_-`
    (`W16-S1` Thm W16-A1.B1):**
    Let `D` be ANY `d`-out-regular `QFree(4)` digraph whose deficit set
    `V_- = {v : |H_2(v)| < 2 d}` is `H_2`-independent (`∀ u, w ∈ V_-, w ∉ H_2(u)`).
    Setting `k_v := |{w ∈ V_- : w ≠ v ∧ hasOutTwin D v w}| + 1` and `r_v := 2 d - |H_2(v)|`:
    `∑_{v ∈ V_-} (hubPhi4 D d (O(v)) - r_v * (r_v + 1)) / k_v ≤ Δ(D)`!
    In particular, if `r_v * (r_v + 1) ≤ hubPhi4 D d (O(v))` for every `v ∈ V_-`, then
    `UNIF-TWIN-4` holds (`(4d + 1) n ≤ 1ᵀ Ω_4^{twin} 1`) AND `4 d + 1 ≤ n`! -/
theorem unifTwin4_caroWei_allOverlap_H2Indep {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hH2ind : ∀ u ∈ Finset.univ.filter fun v : Fin n => (D.kOutBall 2 v).card < 2 * d,
      ∀ w ∈ Finset.univ.filter fun v : Fin n => (D.kOutBall 2 v).card < 2 * d,
      w ∉ D.kOutBall 2 u) :
    let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card < 2 * d
    let kv (v : Fin n) : ℕ := (Vminus.filter fun w => w ≠ v ∧ hasOutTwin D v w).card + 1
    let rv (v : Fin n) : ℕ := 2 * d - (D.kOutBall 2 v).card
    (∑ v ∈ Vminus, (hubPhi4 D d (D.outNbrs v) - ((rv v * (rv v + 1) : ℕ) : ℝ)) / (kv v : ℝ)) ≤
      (∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y) - (((4 * d + 1) * n : ℕ) : ℝ) ∧
    ((∀ v ∈ Vminus, ((rv v * (rv v + 1) : ℕ) : ℝ) ≤ hubPhi4 D d (D.outNbrs v)) →
      (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y ∧
      4 * d + 1 ≤ n) := by
  intro Vminus kv rv
  let α : Fin n → ℝ := fun v => 1 / (kv v : ℝ)
  have hkv_pos : ∀ v : Fin n, (0 : ℝ) < (kv v : ℝ) := fun v => by dsimp [kv]; positivity
  have hα_nn : ∀ v : Fin n, 0 ≤ α v := fun v => by dsimp [α]; positivity
  have hfrac := (qfree4_3Ball_2Path_overlapRigidity_and_fracBallExact D hfree).2.2.2 d Vminus α (fun _ => 0)
  simp only [zero_mul, add_zero, ite_self] at hfrac
  -- Key 2-line clique observation: for EVERY `x : Fin n`, `S_x := I(x) ∩ V_-` is a clique in `hasOutTwin`!
  have hβ_le1 : ∀ x : Fin n, (∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0) ≤ 1 := fun x => by
    let Sx : Finset (Fin n) := Vminus.filter fun v => x ∈ D.outNbrs v
    have heq : ∑ v ∈ Vminus, (if x ∈ D.outNbrs v then α v else 0) = ∑ v ∈ Sx, α v := by
      rw [← Finset.sum_filter]
    rw [heq]
    by_cases hSx0 : Sx.card = 0
    · rw [Finset.card_eq_zero.mp hSx0, Finset.sum_empty]; norm_num
    · have hSx_pos : (0 : ℝ) < (Sx.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hSx0
      have hle_each : ∀ v ∈ Sx, α v ≤ 1 / (Sx.card : ℝ) := fun v hv => by
        dsimp only [α]
        apply one_div_le_one_div_of_le hSx_pos
        have hsub : Sx.erase v ⊆ Vminus.filter fun w => w ≠ v ∧ hasOutTwin D v w := fun w hw => by
          obtain ⟨hne, hwSx⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwV, hxw⟩ := Finset.mem_filter.mp hwSx
          have hxv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨hwV, hne, x, (Finset.mem_filter.mp hxv).2, (Finset.mem_filter.mp hxw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv] at hc
        have hSx1 : 1 ≤ Sx.card := Nat.pos_of_ne_zero hSx0
        have hnat : Sx.card ≤ kv v := by dsimp only [kv]; omega
        exact_mod_cast hnat
      calc ∑ v ∈ Sx, α v ≤ ∑ _v ∈ Sx, (1 / (Sx.card : ℝ)) := Finset.sum_le_sum hle_each
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hSx_pos]
  -- On `x ∈ Vminus`, `β_x = 0` (since `Vminus` is `H_2`-independent, so NO `v ∈ Vminus` points to `x ∈ Vminus`!)
  have hβ_zero_V : ∀ x ∈ Vminus, (∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0) = 0 := fun x hx =>
    Finset.sum_eq_zero fun v hv => by
      rw [ite_eq_right]; intro hxv
      exact hH2ind v hv x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 v x).mpr ⟨1, le_rfl, by omega, x, (Finset.mem_filter.mp hxv).2, rfl⟩⟩)
  -- On `(x, y) ∈ Vminus × Vminus`, `β_{xy} = 0`; everywhere else `β_{xy} ≤ β_x ≤ 1`!
  have hβxy_le1 : ∀ x y : Fin n, (∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0) ≤ 1 := fun x y => by
    calc ∑ v ∈ Vminus, (if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0)
        ≤ ∑ v ∈ Vminus, (if x ∈ D.outNbrs v then α v else 0) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact hα_nn v
            · exact le_rfl
      _ ≤ 1 := hβ_le1 x
  have hβxy_zero_V : ∀ x ∈ Vminus, ∀ y ∈ Vminus,
      (∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0) = 0 := fun x hx y _ =>
    Finset.sum_eq_zero fun v hv => by
      rw [ite_eq_right]; rintro ⟨hxv, _⟩
      exact hH2ind v hv x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 v x).mpr ⟨1, le_rfl, by omega, x, (Finset.mem_filter.mp hxv).2, rfl⟩⟩)
  -- Lower bound the second sum in `hfrac` by `∑_{v ∈ Vminus} (-2 * rv v)`
  have hS2_lb : ∑ v ∈ Vminus, (-(2 * (rv v : ℝ))) ≤
      ∑ x : Fin n, (1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0) *
        (2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => (D.kOutBall 2 x).card < 2 * d)
      (fun x => (1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0) *
        (2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))))).symm
    rw [hsplit]
    have hpos_part : 0 ≤ ∑ x ∈ Finset.univ.filter fun x : Fin n => ¬(D.kOutBall 2 x).card < 2 * d,
        (1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0) *
        (2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) :=
      Finset.sum_nonneg fun x hx => mul_nonneg (by linarith [hβ_le1 x]) (by
        have hge : 2 * d ≤ (D.kOutBall 2 x).card := not_lt.mp (Finset.mem_filter.mp hx).2
        have hR : (2 * d : ℝ) ≤ ((D.kOutBall 2 x).card : ℝ) := by exact_mod_cast hge
        linarith)
    have hneg_part : ∑ x ∈ Vminus, (1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0) *
        (2 * (((D.kOutBall 2 x).card : ℝ) - 2 * (d : ℝ))) = ∑ v ∈ Vminus, (-(2 * (rv v : ℝ))) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hβ_zero_V v hv, sub_zero, one_mul]
      have hlt : (D.kOutBall 2 v).card < 2 * d := (Finset.mem_filter.mp hv).2
      have hrv : (rv v : ℝ) = 2 * (d : ℝ) - ((D.kOutBall 2 v).card : ℝ) := by
        dsimp [rv]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    change _ ≤ (∑ x ∈ Vminus, _) + _
    linarith
  -- Lower bound the third sum in `hfrac` by `∑_{v ∈ Vminus} (kv v - 1)`!
  have hS3_lb : ∑ v ∈ Vminus, ((kv v : ℝ) - 1) ≤
      ∑ x : Fin n, ∑ y : Fin n,
        if isNewTwin4 D x y then 1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0 else 0 := by
    have hpt_nn : ∀ x y : Fin n,
        0 ≤ if isNewTwin4 D x y then 1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0 else 0 :=
      fun x y => by
        split_ifs
        · linarith [hβxy_le1 x y]
        · exact le_rfl
    have hsub1 : ∑ x ∈ Vminus, ∑ y ∈ Vminus,
        (if isNewTwin4 D x y then 1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0 else 0) ≤
        ∑ x : Fin n, ∑ y : Fin n,
        (if isNewTwin4 D x y then 1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => Finset.sum_nonneg fun y _ => hpt_nn x y) |>.trans'
        (Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun y => hpt_nn x y)
    have hsub2 : ∑ v ∈ Vminus, ((kv v : ℝ) - 1) ≤
        ∑ x ∈ Vminus, ∑ y ∈ Vminus,
          (if isNewTwin4 D x y then 1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0 else 0) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have heq_row : ∑ y ∈ Vminus, (if isNewTwin4 D x y then
            1 - ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0 else 0) =
          ∑ y ∈ Vminus, if isNewTwin4 D x y then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun y hy => by rw [hβxy_zero_V x hx y hy, sub_zero]
      rw [heq_row]
      have hsub_tw : Vminus.filter (fun w => w ≠ x ∧ hasOutTwin D x w) ⊆ Vminus.filter (fun y => isNewTwin4 D x y) := by
        intro y hy
        obtain ⟨hyV, hne, htw⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyV, Ne.symm hne, hH2ind x hx y hyV, hH2ind y hyV x hx, Or.inl htw⟩
      have hcard_le := Finset.card_le_card hsub_tw
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hkv_sub : (kv x : ℝ) - 1 = ((Vminus.filter fun w => w ≠ x ∧ hasOutTwin D x w).card : ℝ) := by
        dsimp [kv]; push_cast; ring
      rw [hkv_sub]; exact_mod_cast hcard_le
    exact hsub2.trans hsub1
  -- Combine via `k_v * (2 r_v + 1 - k_v) ≤ r_v * (r_v + 1)`!
  have hmain : ∑ v ∈ Vminus, (hubPhi4 D d (D.outNbrs v) - ((rv v * (rv v + 1) : ℕ) : ℝ)) / (kv v : ℝ) ≤
      (∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y) - (((4 * d + 1) * n : ℕ) : ℝ) := by
    rw [hfrac]
    have hpt_alg : ∀ v ∈ Vminus,
        (hubPhi4 D d (D.outNbrs v) - ((rv v * (rv v + 1) : ℕ) : ℝ)) / (kv v : ℝ) ≤
        α v * hubPhi4 D d (D.outNbrs v) + (-(2 * (rv v : ℝ))) + ((kv v : ℝ) - 1) := fun v _ => by
      have hkpos := hkv_pos v
      rw [div_le_iff₀ hkpos]
      have hαk : α v * hubPhi4 D d (D.outNbrs v) * (kv v : ℝ) = hubPhi4 D d (D.outNbrs v) := by
        dsimp only [α]; field_simp [hkpos.ne']
      have hquad : (0 : ℝ) ≤ ((kv v : ℝ) - (rv v : ℝ)) * ((kv v : ℝ) - (rv v : ℝ) - 1) := by
        by_cases hle : kv v ≤ rv v
        · have h1 : (kv v : ℝ) ≤ (rv v : ℝ) := by exact_mod_cast hle
          nlinarith
        · have hge : rv v + 1 ≤ kv v := by omega
          have h1 : (rv v : ℝ) + 1 ≤ (kv v : ℝ) := by exact_mod_cast hge
          nlinarith
      push_cast; nlinarith
    have hsum_alg := Finset.sum_le_sum hpt_alg
    simp_rw [Finset.sum_add_distrib] at hsum_alg
    linarith
  refine ⟨hmain, fun hpos_hub => ?_⟩
  have hsum_nn : 0 ≤ ∑ v ∈ Vminus, (hubPhi4 D d (D.outNbrs v) - ((rv v * (rv v + 1) : ℕ) : ℝ)) / (kv v : ℝ) :=
    Finset.sum_nonneg fun v hv => div_nonneg (by linarith [hpos_hub v hv]) (hkv_pos v).le
  have hOm_ge : (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y := by linarith
  have hOm_le : ∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y ≤ ((n * n : ℕ) : ℝ) := by
    calc ∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y
        ≤ ∑ _x : Fin n, ∑ _y : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ((omegaTwin_bounds_rev_and_bhg_dom D).1 x y).2.2
      _ = ((n * n : ℕ) : ℝ) := by simp [Nat.cast_mul]
  have hnat : (4 * d + 1) * n ≤ n * n := by exact_mod_cast hOm_ge.trans hOm_le
  exact ⟨hOm_ge, Nat.le_of_mul_le_mul_right hnat hn⟩

/-! ==========================================================================
    Part 3 — Pure-Linear Blowup-Invariant `Conj MASTER-Q-4on3` &
             `SYM-QF3-HUB-ID` for Unrestricted `LiteralCH3` (W16-S3)
    ========================================================================== -/

/-- **Pure-Linear Blowup-Invariant `Conj MASTER-Q-4on3` Certificate (`W16-S3`):**
    A nonnegative matrix `Q ≥ 0` with row sums `Q 1 = c • 1` (ZERO PSD `P`!) satisfying
    `(Q (I + 3 A(H)))_{ij} + (Q (I + 3 A(H)))_{ji} ≤ Ω_4^{twin}(H)_{ij} + Ω_4^{twin}(H)_{ji}`! -/
def HasMasterQ4on3Cert {m : ℕ} (H : OrientedDigraph m) (c : ℝ) : Prop :=
  ∃ Q : Matrix (Fin m) (Fin m) ℝ,
    (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin m, Q i j = c) ∧
    ∀ i j : Fin m,
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • H.adjMat)) i j +
      (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • H.adjMat)) j i ≤
      omegaTwin H 4 i j + omegaTwin H 4 j i

/-- **Universal Pure-Linear `Conj MASTER-Q-4on3` (`MasterQ4on3Holds`):**
    Every finite `QFree(3)` oriented digraph `H` with `δ⁺(H) ≥ 1` admits a pure-linear
    certificate `HasMasterQ4on3Cert H 1` (ZERO PSD, ZERO spectral, ZERO entropy!). -/
def MasterQ4on3Holds : Prop :=
  ∀ (m : ℕ) (H : OrientedDigraph m), ¬H.hasDirectedCycleLe 3 →
    (∀ i : Fin m, (H.outNbrs i).Nonempty) → HasMasterQ4on3Cert H 1

/-- **3-Line Pure-Linear Bridge `Conj MASTER-Q-4on3 ⇒ Unrestricted LiteralCH3` (`W16-S3`):**
    1. Pointwise quadratic blowup domination: `HasMasterQ4on3Cert H c` implies
       `c * (∑ w_i) * c₀ ≤ wᵀ Ω_4^{twin}(H) w` for EVERY `w ≥ 0` with `(I + 3 A) w ≥ c₀ 1`.
    2. **3-Line `LiteralCH3` Closure:** `MasterQ4on3Holds → LiteralCH3 ∧ LiteralAllQCH 3`! -/
theorem masterQ4on3_implies_literalCH3 :
    (∀ {m : ℕ} {H : OrientedDigraph m} {c : ℝ}, HasMasterQ4on3Cert H c →
      ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∀ c₀ : ℝ,
      (∀ i : Fin m, c₀ ≤ w i + 3 * ∑ j ∈ H.outNbrs i, w j) →
      c * (∑ i : Fin m, w i) * c₀ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H 4 i j * w j) ∧
    (MasterQ4on3Holds → LiteralCH3 ∧ LiteralAllQCH 3) := by
  have hpt : ∀ {m : ℕ} {H : OrientedDigraph m} {c : ℝ}, HasMasterQ4on3Cert H c →
      ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∀ c₀ : ℝ,
      (∀ i : Fin m, c₀ ≤ w i + 3 * ∑ j ∈ H.outNbrs i, w j) →
      c * (∑ i : Fin m, w i) * c₀ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H 4 i j * w j := by
    intro m H c ⟨Q, hQnn, hQrow, hdom⟩ w hw c₀ hc₀
    let M := Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • H.adjMat)
    have hswapM : ∑ i : Fin m, ∑ j : Fin m, w i * M j i * w j =
        ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hswapO : ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H 4 j i * w j =
        ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H 4 i j * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum_le :
        ∑ i : Fin m, ∑ j : Fin m, w i * (M i j + M j i) * w j ≤
        ∑ i : Fin m, ∑ j : Fin m, w i * (omegaTwin H 4 i j + omegaTwin H 4 j i) * w j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have hnn : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
        nlinarith [hdom i j]
    have hMleO : ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j ≤
        ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H 4 i j * w j := by
      have hL : ∑ i : Fin m, ∑ j : Fin m, w i * (M i j + M j i) * w j =
          2 * ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
        have h1 : ∀ i j, w i * (M i j + M j i) * w j = w i * M i j * w j + w i * M j i * w j := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, hswapM]; ring
      have hR : ∑ i : Fin m, ∑ j : Fin m, w i * (omegaTwin H 4 i j + omegaTwin H 4 j i) * w j =
          2 * ∑ i : Fin m, ∑ j : Fin m, w i * omegaTwin H 4 i j * w j := by
        have h1 : ∀ i j, w i * (omegaTwin H 4 i j + omegaTwin H 4 j i) * w j =
            w i * omegaTwin H 4 i j * w j + w i * omegaTwin H 4 j i * w j := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, hswapO]; ring
      linarith
    have hMlb : c * (∑ i : Fin m, w i) * c₀ ≤ ∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j := by
      rw [show M = Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • H.adjMat) from rfl,
        qMul_one_add_qAdj_quad]
      calc c * (∑ i : Fin m, w i) * c₀
          = ∑ i : Fin m, ∑ k : Fin m, w i * Q i k * c₀ := by
            have h1 : ∀ i : Fin m, ∑ k : Fin m, w i * Q i k * c₀ = w i * c * c₀ := fun i => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hQrow i]
            simp_rw [h1]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ ≤ ∑ i : Fin m, ∑ k : Fin m, w i * Q i k * (w k + 3 * ∑ j ∈ H.outNbrs k, w j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hc₀ k) (mul_nonneg (hw i) (hQnn i k))
    exact hMlb.trans hMleO
  refine ⟨hpt, fun hMQ => ?_⟩
  have hAll3 : LiteralAllQCH 3 := by
    intro n hn D hdeg
    by_contra hfree
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ (fun v : Fin n => (D.outNbrs v).card) hne
    set d := (D.outNbrs v0).card
    have hd_pos : 0 < d := by have h0 : n ≤ 3 * d := hdeg v0; omega
    have hDmin : ∀ i : Fin n, (D.outNbrs i).Nonempty := fun i => Finset.card_pos.mp (by have := hv0_min i (Finset.mem_univ i); omega)
    have hcert := hMQ n D hfree hDmin
    have hquad := hpt hcert (fun _ => 1) (fun _ => zero_le_one) (1 + 3 * (d : ℝ)) (fun i => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : (d : ℝ) ≤ ((D.outNbrs i).card : ℝ) := by exact_mod_cast hv0_min i (Finset.mem_univ i)
      linarith)
    have hsum1 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
    have hub : ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) * omegaTwin D 4 i j * 1 ≤ ((n * n : ℕ) : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) * omegaTwin D 4 i j * 1
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have := ((omegaTwin_bounds_rev_and_bhg_dom (q := 4) D).1 i j).2.2; linarith
        _ = ((n * n : ℕ) : ℝ) := by simp [Nat.cast_mul]
    rw [hsum1, one_mul] at hquad
    have hleR : ((n * (3 * d + 1) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      have hL : ((n * (3 * d + 1) : ℕ) : ℝ) = (n : ℝ) * (1 + 3 * (d : ℝ)) := by push_cast; ring
      linarith
    have hnat : n * (3 * d + 1) ≤ n * n := by exact_mod_cast hleR
    have h3d : 3 * d + 1 ≤ n := Nat.le_of_mul_le_mul_left hnat hn
    have hdeg0 : n ≤ 3 * d := hdeg v0
    omega
  refine ⟨?_, hAll3⟩
  intro n hn D hdeg
  obtain ⟨t, ht1, ht2, v, hw⟩ := hAll3 n hn D (fun v => by have := hdeg v; omega)
  have ht3 : t = 3 := by
    by_contra hne
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · obtain ⟨z, hvz, hzv⟩ := hw; change z = v at hzv; subst z; rw [D.irrefl] at hvz; cases hvz
    · obtain ⟨z, hvz, w, hzw, hwv⟩ := hw; change w = v at hwv; subst w
      rw [D.antisymm v z hvz] at hzw; cases hzw
  subst ht3
  obtain ⟨u, hvu, w, huw, z, hwz, hzv⟩ := hw; change z = v at hzv; subst z
  exact ⟨v, u, w, hvu, huw, hwz⟩

/-- **Universal `8/9` (`QFree(3)`) & `10/9` (`QFree(4)`) Bare Floors, `(EXACT-DROP-COST-LAW)`, &
    Four Brand-New All-`n` Explicit Closures of Pure-Linear `Conj MASTER-Q-4on3` (`W16-S3` Thms 3.1.1–3.1.7):**
    1. **4-Line Universal `8/9` Floor on ALL `QFree(3)` & 6-Line Universal `10/9` Floor on ALL `QFree(4)`**;
    2. **`B_1(i) ⊆ K(i)` & `(EXACT-DROP-COST-LAW)`**: `t ∈ O(j) \ Ω_4^{twin}(i) ⇒ O(t) ∩ B_1(i) = ∅`;
    3. **Thm 3.1.4 (Eulerian TT-Free Varying-Degree `QFree(3)`):** Explicit `Q_{ik} = (1/2) δ_{ik} + (1/(3 d_i)) A_{ik} + (1/(6 d_i)) A_{ki}` certifies `HasMasterQ4on3Cert H 1`!
    4. **Thm 3.1.6 (TT-Maximal Cycle-Cover & ALL Extremal Circulants `C_{3d+1}^{1..d}`):** Explicit `Q = (1/2) I + (1/3) P + (1/6) Pᵀ` certifies `HasMasterQ4on3Cert H 1` for EVERY TT-maximal cycle-cover `QFree(3)` digraph, and in particular EVERY `C_{3d+1}^{1..d}` (`∀ d ≥ 1`)!
    5. **Thm 3.1.7 (`EXACT-SUBST-LIFT`):** 4-line exact lexicographic substitution invariance `HasMasterQ4on3Cert G c → HasMasterQ4on3Cert (blockBlowupDigraph G s H) c`! -/
theorem masterQ4on3_universal_floors_dropCost_and_four_allN_closures :
    -- (1) Universal `8/9` (`QFree(3)`) & `10/9` (`QFree(4)`) floors
    (∀ {m : ℕ} (H : OrientedDigraph m), ¬H.hasDirectedCycleLe 3 →
      ∀ (X : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ),
      (∀ i j, 0 ≤ X i j) → (∀ i j, X i j = X j i) →
      (∀ i j, y i ≤ X i j + 3 * ∑ k ∈ H.outNbrs j, X i k) →
      (∀ i : Fin m, ∃ u ∈ H.outNbrs i,
        X i u + 3 * ∑ w ∈ H.outNbrs u ∩ H.outNbrs i, X i w ≤ ∑ w ∈ H.outNbrs i, X i w) →
      (∑ i : Fin m, ((8 / 9 : ℝ) * y i + (4 / 9 : ℝ) * X i i) ≤
        ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H 4 i j) ∧
      (¬H.hasDirectedCycleLe 4 →
        ∑ i : Fin m, ((10 / 9 : ℝ) * y i + (5 / 9 : ℝ) * X i i) ≤
          ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H 4 i j)) ∧
    -- (2) `B_1(i) ⊆ K(i)` & `(EXACT-DROP-COST-LAW)`
    (∀ {m : ℕ} (H : OrientedDigraph m), ¬H.hasDirectedCycleLe 3 →
      ∀ i j : Fin m,
      (j = i ∨ H.adj i j = true ∨ H.adj j i = true →
        omegaTwin H 4 i j = 1 ∧ ∀ k ∈ H.outNbrs j, omegaTwin H 4 i k = 1) ∧
      (∀ t ∈ H.outNbrs j, omegaTwin H 4 i t = 0 →
        ∀ w ∈ H.outNbrs t, w ≠ i ∧ H.adj i w = false ∧ H.adj w i = false)) ∧
    -- (3) Thm 3.1.4: ALL Eulerian TT-free varying-degree `QFree(3)`
    (∀ {m : ℕ} (H : OrientedDigraph m), ¬H.hasDirectedCycleLe 3 → H.IsTTFree →
      (∀ i : Fin m, (H.outNbrs i).Nonempty) →
      (∀ i : Fin m, (H.outNbrs i).card = (H.inNbrs i).card) →
      HasMasterQ4on3Cert H 1) ∧
    -- (4) Thm 3.1.6: TT-maximal cycle-cover & ALL extremal circulants `C_{3d+1}^{1..d}` (`∀ d ≥ 1`)
    ((∀ {m : ℕ} (H : OrientedDigraph m), ¬H.hasDirectedCycleLe 3 →
      ∀ (σ : Equiv.Perm (Fin m)),
      (∀ i : Fin m, H.adj i (σ i) = true) →
      (∀ i j : Fin m, H.adj (σ i) j = true → H.adj i j = false) →
      (∀ i j : Fin m, H.adj (σ.symm i) j = true →
        ¬(j ∈ H.kOutBall 2 i \ H.outNbrs i ∧ j ∈ H.kInBall 2 i \ H.inNbrs i)) →
      HasMasterQ4on3Cert H 1) ∧
     (∀ d : ℕ, 1 ≤ d → HasMasterQ4on3Cert (circulantDigraph (3 * d + 1) d (by omega)) 1)) ∧
    -- (5) Thm 3.1.7 (`EXACT-SUBST-LIFT`): 4-line exact lexicographic substitution invariance
    (∀ {m : ℕ} (G : OrientedDigraph m), (∀ i : Fin m, (G.outNbrs i).Nonempty) →
      ∀ (s : Fin m → ℕ), (∀ i, 1 ≤ s i) →
      ∀ (F : ∀ i : Fin m, OrientedDigraph (s i)) (p : ∀ i : Fin m, Fin (s i) → ℝ),
      (∀ i y, 0 ≤ p i y) → (∀ i, ∑ y : Fin (s i), p i y = 1) →
      (∀ i (y : Fin (s i)), p i y + 3 * ∑ x : Fin (s i), p i x * (F i).adjMat x y ≤ 1) →
      ∀ {c : ℝ}, HasMasterQ4on3Cert G c → HasMasterQ4on3Cert (blockBlowupDigraph G s F) c) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- (1) Universal `8/9` (`QFree(3)`) & `10/9` (`QFree(4)`) floors
    intro m H hfree3 X y hXnn hXsym hy hCH
    have hE12 : ∀ i : Fin m,
        let α := X i i
        let Sp := ∑ u ∈ H.outNbrs i, X i u
        let Np := ∑ w ∈ H.kOutBall 2 i \ H.outNbrs i, X i w
        y i ≤ α + 3 * Sp ∧ y i ≤ Sp + 3 * Np := fun i => by
      refine ⟨hy i i, ?_⟩
      obtain ⟨u, huO, huCH⟩ := hCH i
      have hiu : H.adj i u = true := (Finset.mem_filter.mp huO).2
      have hsub : H.outNbrs u \ H.outNbrs i ⊆ H.kOutBall 2 i \ H.outNbrs i := fun w hw => by
        obtain ⟨hwOu, hwNot⟩ := Finset.mem_sdiff.mp hw
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (H.cumBall_eq_true_iff 2 i w).mpr ⟨2, by omega, le_rfl, u, hiu, w, (Finset.mem_filter.mp hwOu).2, rfl⟩⟩, hwNot⟩
      have hsplit : ∑ w ∈ H.outNbrs u, X i w =
          (∑ w ∈ H.outNbrs u ∩ H.outNbrs i, X i w) + (∑ w ∈ H.outNbrs u \ H.outNbrs i, X i w) := by
        rw [← Finset.sum_filter_add_sum_filter_not (H.outNbrs u) (· ∈ H.outNbrs i),
          Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hXnn i w
      have hyu := hy i u
      rw [hsplit] at hyu; linarith
    constructor
    · -- `8/9` floor on ALL `QFree(3)`
      have hdisj_pt : ∀ i j : Fin m,
          (if i = j then (1 : ℝ) else 0) + (if j ∈ H.outNbrs i then 1 else 0) +
          (if j ∈ H.inNbrs i then 1 else 0) + (if j ∈ H.kOutBall 2 i \ H.outNbrs i then 1 else 0) ≤
          omegaTwin H 4 i j := fun i j => by
        have hOm1 : ∀ (P : Prop), (i = j ∨ H.cumBall 2 i j = true ∨ H.cumBall 2 j i = true ∨ hasOutTwin H i j ∨ hasInTwin H i j) →
            omegaTwin H 4 i j = 1 := fun _ h => by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left h
        have hnn := ((omegaTwin_bounds_rev_and_bhg_dom (q := 4) H).1 i j).2.1
        by_cases hij : i = j
        · subst hij
          have h1 : i ∉ H.outNbrs i := fun h => by have := (Finset.mem_filter.mp h).2; rw [H.irrefl] at this; cases this
          have h2 : i ∉ H.inNbrs i := fun h => by have := (Finset.mem_filter.mp h).2; rw [H.irrefl] at this; cases this
          have h3 : i ∉ H.kOutBall 2 i \ H.outNbrs i := fun h => by
            obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 i i).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
            exact hfree3 ⟨t, ht1, by omega, i, hw⟩
          rw [hOm1 True (Or.inl rfl)]; simp [h1, h2, h3]
        · by_cases ho : j ∈ H.outNbrs i
          · have hi' : j ∉ H.inNbrs i := fun h => by
              have h1 := (Finset.mem_filter.mp ho).2; have h2 := (Finset.mem_filter.mp h).2
              rw [H.antisymm i j h1] at h2; cases h2
            have hn : j ∉ H.kOutBall 2 i \ H.outNbrs i := fun h => (Finset.mem_sdiff.mp h).2 ho
            rw [hOm1 True (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, j, (Finset.mem_filter.mp ho).2, rfl⟩)))]
            simp [hij, ho, hi', hn]
          · by_cases hi' : j ∈ H.inNbrs i
            · have hn : j ∉ H.kOutBall 2 i \ H.outNbrs i := fun h => by
                obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 i j).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
                exact hfree3 ⟨t + 1, by omega, by omega, i, H.hasWalk_trans hw ⟨i, (Finset.mem_filter.mp hi').2, rfl⟩⟩
              rw [hOm1 True (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, i, (Finset.mem_filter.mp hi').2, rfl⟩))))]
              simp [hij, ho, hi', hn]
            · by_cases hn : j ∈ H.kOutBall 2 i \ H.outNbrs i
              · rw [hOm1 True (Or.inr (Or.inl (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2))]
                simp [hij, ho, hi', hn]
              · simp [hij, ho, hi', hn]; exact hnn
      have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ =>
          mul_le_mul_of_nonneg_left (hdisj_pt i j) (hXnn i j)
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_le
      have h1 : ∀ i : Fin m, ∑ j : Fin m, X i j * (if i = j then (1 : ℝ) else 0) = X i i := fun i => by simp
      have h2 : ∀ i : Fin m, ∑ j : Fin m, X i j * (if j ∈ H.outNbrs i then (1 : ℝ) else 0) = ∑ j ∈ H.outNbrs i, X i j :=
        fun i => by simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext j; simp
      have h3 : ∑ i : Fin m, ∑ j : Fin m, X i j * (if j ∈ H.inNbrs i then (1 : ℝ) else 0) =
          ∑ i : Fin m, ∑ j ∈ H.outNbrs i, X i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hXsym _ j, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        congr 1; ext i; simp [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs]
      have h4 : ∀ i : Fin m, ∑ j : Fin m, X i j * (if j ∈ H.kOutBall 2 i \ H.outNbrs i then (1 : ℝ) else 0) =
          ∑ j ∈ H.kOutBall 2 i \ H.outNbrs i, X i j :=
        fun i => by simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext j; simp
      simp_rw [h1, h2, h4] at hsum_le; rw [h3] at hsum_le
      have hrow_comb : ∑ i : Fin m, ((8 / 9 : ℝ) * y i + (4 / 9 : ℝ) * X i i) ≤
          ∑ i : Fin m, (X i i + 2 * (∑ u ∈ H.outNbrs i, X i u) + ∑ w ∈ H.kOutBall 2 i \ H.outNbrs i, X i w) :=
        Finset.sum_le_sum fun i _ => by obtain ⟨e1, e2⟩ := hE12 i; linarith
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hrow_comb ⊢
      linarith
    · -- `10/9` floor on ALL `QFree(4)`
      intro hfree4
      have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, X i j * omegaTwin H 4 i j ≥
          ∑ i : Fin m, (X i i + 2 * (∑ u ∈ H.outNbrs i, X i u) + 2 * (∑ w ∈ H.kOutBall 2 i \ H.outNbrs i, X i w)) := by
        have hdecomp : ∀ i j : Fin m, X i j * omegaTwin H 4 i j ≥
            X i j * ((if i = j then (1 : ℝ) else 0) + (if j ∈ H.kOutBall 2 i then 1 else 0) +
              (if i ∈ H.kOutBall 2 j then 1 else 0)) := fun i j => by
          rw [qfree4_omegaTwin_decomp H hfree4 i j]
          have hnn : 0 ≤ X i j * (if isNewTwin4 H i j then (1 : ℝ) else 0) :=
            mul_nonneg (hXnn i j) (by split_ifs <;> norm_num)
          linarith
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          Finset.sum_le_sum (s := Finset.univ) fun j _ => hdecomp i j
        simp_rw [mul_add, Finset.sum_add_distrib] at hsum
        have h1 : ∀ i : Fin m, ∑ j : Fin m, X i j * (if i = j then (1 : ℝ) else 0) = X i i := fun i => by simp
        have h2 : ∀ i : Fin m, ∑ j : Fin m, X i j * (if j ∈ H.kOutBall 2 i then (1 : ℝ) else 0) =
            ∑ j ∈ H.kOutBall 2 i, X i j := fun i => by
          simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext j; simp
        have h3 : ∑ i : Fin m, ∑ j : Fin m, X i j * (if i ∈ H.kOutBall 2 j then (1 : ℝ) else 0) =
            ∑ i : Fin m, ∑ j ∈ H.kOutBall 2 i, X i j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [hXsym _ j, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext i; simp
        have hOsub : ∀ i : Fin m, H.outNbrs i ⊆ H.kOutBall 2 i := fun i u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (H.cumBall_eq_true_iff 2 i u).mpr ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
        have hsplit : ∀ i : Fin m, ∑ j ∈ H.kOutBall 2 i, X i j =
            (∑ u ∈ H.outNbrs i, X i u) + ∑ w ∈ H.kOutBall 2 i \ H.outNbrs i, X i w := fun i =>
          (Finset.sum_sdiff (hOsub i)).symm.trans (add_comm _ _)
        simp_rw [h1, h2] at hsum; rw [h3] at hsum
        simp_rw [hsplit, Finset.sum_add_distrib] at hsum
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
      have hrow_comb : ∑ i : Fin m, ((10 / 9 : ℝ) * y i + (5 / 9 : ℝ) * X i i) ≤
          ∑ i : Fin m, (X i i + 2 * (∑ u ∈ H.outNbrs i, X i u) + 2 * (∑ w ∈ H.kOutBall 2 i \ H.outNbrs i, X i w)) :=
        Finset.sum_le_sum fun i _ => by obtain ⟨e1, e2⟩ := hE12 i; linarith
      linarith
  · -- (2) `B_1(i) ⊆ K(i)` & `(EXACT-DROP-COST-LAW)`
    intro m H _ i j
    constructor
    · intro hB1
      rcases hB1 with hji' | hij | hji
      · subst j
        refine ⟨by simp [omegaTwin, Matrix.of_apply], fun k hk => ?_⟩
        dsimp [omegaTwin, Matrix.of_apply]
        exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i k).mpr ⟨1, le_rfl, by omega, k, (Finset.mem_filter.mp hk).2, rfl⟩)))
      · refine ⟨by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, j, hij, rfl⟩))),
          fun k hk => ?_⟩
        dsimp [omegaTwin, Matrix.of_apply]
        exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i k).mpr ⟨2, by omega, le_rfl, j, hij, k, (Finset.mem_filter.mp hk).2, rfl⟩)))
      · refine ⟨by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, i, hji, rfl⟩)))),
          fun k hk => ?_⟩
        dsimp [omegaTwin, Matrix.of_apply]
        exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hji, (Finset.mem_filter.mp hk).2⟩))))
    · intro t _ ht0 w hw
      have htw : H.adj t w = true := (Finset.mem_filter.mp hw).2
      have hnot : ¬(i = t ∨ H.cumBall 2 i t = true ∨ H.cumBall 2 t i = true ∨ hasOutTwin H i t ∨ hasInTwin H i t) := by
        intro h; dsimp [omegaTwin, Matrix.of_apply] at ht0; rw [ite_eq_left h] at ht0; norm_num at ht0
      refine ⟨fun h => hnot (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 t i).mpr ⟨1, le_rfl, by omega, i, h ▸ htw, rfl⟩)))),
        Bool.eq_false_iff.mpr fun hiw => hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hiw, htw⟩)))),
        Bool.eq_false_iff.mpr fun hwi => hnot (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 t i).mpr ⟨2, by omega, le_rfl, w, htw, i, hwi, rfl⟩))))⟩
  · -- (3) Thm 3.1.4: ALL Eulerian TT-free varying-degree `QFree(3)`
    intro m H hfree3 htt hHmin heul
    let deg (i : Fin m) : ℝ := ((H.outNbrs i).card : ℝ)
    have hdeg_pos : ∀ i : Fin m, 0 < deg i := fun i => by dsimp only [deg]; exact_mod_cast Finset.card_pos.mpr (hHmin i)
    let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k =>
      (if i = k then (1 / 2 : ℝ) else 0) + (1 / (3 * deg i)) * H.adjMat i k + (1 / (6 * deg i)) * H.adjMat k i
    have hQnn : ∀ i k, 0 ≤ Q i k := fun i k => by
      dsimp only [Q, Matrix.of_apply]
      have h1 : 0 ≤ (if i = k then (1 / 2 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : 0 ≤ H.adjMat i k := by dsimp [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> norm_num
      have h3 : 0 ≤ H.adjMat k i := by dsimp [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> norm_num
      have hd := hdeg_pos i
      positivity
    have hQrow : ∀ i : Fin m, ∑ k : Fin m, Q i k = 1 := fun i => by
      dsimp only [Q, Matrix.of_apply]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ k : Fin m, (if i = k then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp
      have h2 : ∑ k : Fin m, H.adjMat i k = deg i := by
        simp [OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.outNbrs, deg]
      have h3 : ∑ k : Fin m, H.adjMat k i = deg i := by
        have : ∑ k : Fin m, H.adjMat k i = ((H.inNbrs i).card : ℝ) := by
          simp [OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.inNbrs]
        rw [this, ← heul i]
      rw [h1, h2, h3]; field_simp [(hdeg_pos i).ne']; ring
    refine ⟨Q, hQnn, hQrow, fun i j => ?_⟩
    -- Compute `(Q (I + 3 A))_{i j}` cleanly!
    have hQM_eq : ∀ a b : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • H.adjMat)) a b =
        (if a = b then (1 / 2 : ℝ) else 0) + (3 / 2 + 1 / (3 * deg a)) * H.adjMat a b +
        (1 / (6 * deg a)) * H.adjMat b a +
        (((H.outNbrs a ∩ H.inNbrs b).card : ℝ) / deg a) +
        (((H.inNbrs a ∩ H.inNbrs b).card : ℝ) / (2 * deg a)) := fun a b => by
      rw [qMul_one_add_qAdj_apply]
      dsimp only [Q, Matrix.of_apply]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ k : Fin m, (if a = k then (1 / 2 : ℝ) else 0) * H.adjMat k b = (1 / 2) * H.adjMat a b := by
        simp [ite_mul]
      have h2 : ∑ k : Fin m, H.adjMat a k * H.adjMat k b = ((H.outNbrs a ∩ H.inNbrs b).card : ℝ) := by
        have hpt : ∀ k : Fin m, H.adjMat a k * H.adjMat k b =
            if k ∈ H.outNbrs a ∩ H.inNbrs b then (1 : ℝ) else 0 := fun k => by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, Finset.mem_inter,
            OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : H.adj a k = true <;> by_cases h2 : H.adj k b = true <;> simp [h1, h2]
        simp_rw [hpt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h3 : ∑ k : Fin m, H.adjMat k a * H.adjMat k b = ((H.inNbrs a ∩ H.inNbrs b).card : ℝ) := by
        have hpt : ∀ k : Fin m, H.adjMat k a * H.adjMat k b =
            if k ∈ H.inNbrs a ∩ H.inNbrs b then (1 : ℝ) else 0 := fun k => by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, Finset.mem_inter,
            OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : H.adj k a = true <;> by_cases h2 : H.adj k b = true <;> simp [h1, h2]
        simp_rw [hpt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, h2, h3]; field_simp [(hdeg_pos a).ne']; ring
    rw [hQM_eq i j, hQM_eq j i]
    by_cases hij : i = j
    · subst hij
      have hno2 : (H.outNbrs i ∩ H.inNbrs i).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [H.antisymm i k a1] at a2; cases a2)
      have hii_in : (H.inNbrs i ∩ H.inNbrs i).card = (H.outNbrs i).card := by rw [Finset.inter_self, ← heul i]
      have hOm : omegaTwin H 4 i i = 1 := by simp [omegaTwin, Matrix.of_apply]
      rw [hno2, hii_in, hOm]
      simp only [↓reduceIte, OrientedDigraph.adjMat, Matrix.of_apply, H.irrefl, Bool.false_eq_true, mul_zero, add_zero, Nat.cast_zero, zero_div]
      change 1 / 2 + deg i / (2 * deg i) + (1 / 2 + deg i / (2 * deg i)) ≤ 1 + 1
      field_simp [(hdeg_pos i).ne']; linarith
    · have hji : j ≠ i := Ne.symm hij
      have hdeg1 : ∀ a : Fin m, (1 : ℝ) ≤ deg a := fun a => by dsimp only [deg]; exact_mod_cast Finset.card_pos.mpr (hHmin a)
      -- Helper for arc case `a → b`
      have hArc : ∀ a b : Fin m, H.adj a b = true →
          (if a = b then (1 / 2 : ℝ) else 0) + (3 / 2 + 1 / (3 * deg a)) * H.adjMat a b +
          (1 / (6 * deg a)) * H.adjMat b a + ((H.outNbrs a ∩ H.inNbrs b).card : ℝ) / deg a +
          ((H.inNbrs a ∩ H.inNbrs b).card : ℝ) / (2 * deg a) +
          ((if b = a then (1 / 2 : ℝ) else 0) + (3 / 2 + 1 / (3 * deg b)) * H.adjMat b a +
          (1 / (6 * deg b)) * H.adjMat a b + ((H.outNbrs b ∩ H.inNbrs a).card : ℝ) / deg b +
          ((H.inNbrs b ∩ H.inNbrs a).card : ℝ) / (2 * deg b)) ≤ 2 := fun a b hab => by
        have hne : a ≠ b := fun h => by subst h; rw [H.irrefl] at hab; cases hab
        have hba : H.adj b a = false := H.antisymm a b hab
        have h1 : (H.outNbrs a ∩ H.inNbrs b).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
          have hfalse := htt a k b (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [hab] at hfalse; cases hfalse)
        have h2 : (H.inNbrs a ∩ H.inNbrs b).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
          have hfalse := htt k a b (Finset.mem_filter.mp h1).2 hab
          rw [(Finset.mem_filter.mp h2).2] at hfalse; cases hfalse)
        have h3 : (H.outNbrs b ∩ H.inNbrs a).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
          exact hfree3 ⟨3, by omega, by omega, a, b, hab, k, (Finset.mem_filter.mp h1).2, a, (Finset.mem_filter.mp h2).2, rfl⟩)
        have h4 : (H.inNbrs b ∩ H.inNbrs a).card = 0 := by rw [Finset.inter_comm]; exact h2
        rw [ite_eq_right hne, ite_eq_right (Ne.symm hne), h1, h2, h3, h4]
        simp only [OrientedDigraph.adjMat, Matrix.of_apply, hab, hba, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          zero_add, add_zero, Nat.cast_zero, zero_div]
        have ha1 : 1 / (3 * deg a) ≤ 1 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hdeg1 a])
        have hb1 : 1 / (6 * deg b) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hdeg1 b])
        linarith
      by_cases hab : H.adj i j = true
      · have ho1 : omegaTwin H 4 i j = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, j, hab, rfl⟩)))
        have ho2 : omegaTwin H 4 j i = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, j, hab, rfl⟩))))
        rw [ho1, ho2]; linarith [hArc i j hab]
      · have habf : H.adj i j = false := Bool.eq_false_iff.mpr hab
        by_cases hba : H.adj j i = true
        · have ho1 : omegaTwin H 4 i j = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, i, hba, rfl⟩))))
          have ho2 : omegaTwin H 4 j i = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, i, hba, rfl⟩)))
          rw [ho1, ho2]; linarith [hArc j i hba]
        · have hbaf : H.adj j i = false := Bool.eq_false_iff.mpr hba
          rw [ite_eq_right hij, ite_eq_right hji]
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, habf, hbaf, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          set c1 := (H.outNbrs i ∩ H.inNbrs j).card
          set c2 := (H.outNbrs j ∩ H.inNbrs i).card
          set c3 := (H.inNbrs i ∩ H.inNbrs j).card
          have hc3_sym : (H.inNbrs j ∩ H.inNbrs i).card = c3 := by dsimp [c3]; rw [Finset.inter_comm]
          rw [hc3_sym]
          by_cases hall0 : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
          · rcases hall0 with ⟨h1, h2, h3⟩; rw [h1, h2, h3]
            have ho1 := ((omegaTwin_bounds_rev_and_bhg_dom (q := 4) H).1 i j).2.1
            have ho2 := ((omegaTwin_bounds_rev_and_bhg_dom (q := 4) H).1 j i).2.1
            simp only [Nat.cast_zero, zero_div, add_zero]; linarith
          · -- At least one of `c1, c2, c3` is `> 0`, so BOTH `omegaTwin H 4 i j = 1` AND `omegaTwin H 4 j i = 1`!
            have hOm2 : omegaTwin H 4 i j + omegaTwin H 4 j i = 2 := by
              have hdisj : 0 < c1 ∨ 0 < c2 ∨ 0 < c3 := by omega
              rcases hdisj with h1 | h2 | h3
              · obtain ⟨k, hk⟩ := Finset.card_pos.mp h1
                have hw : H.cumBall 2 i j = true := (H.cumBall_eq_true_iff 2 i j).mpr
                  ⟨2, by omega, le_rfl, k, (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2, j, (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2, rfl⟩
                have o1 : omegaTwin H 4 i j = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl hw))
                have o2 : omegaTwin H 4 j i = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl hw)))
                rw [o1, o2]; norm_num
              · obtain ⟨k, hk⟩ := Finset.card_pos.mp h2
                have hw : H.cumBall 2 j i = true := (H.cumBall_eq_true_iff 2 j i).mpr
                  ⟨2, by omega, le_rfl, k, (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2, i, (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2, rfl⟩
                have o1 : omegaTwin H 4 i j = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl hw)))
                have o2 : omegaTwin H 4 j i = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl hw))
                rw [o1, o2]; norm_num
              · obtain ⟨k, hk⟩ := Finset.card_pos.mp h3
                have htw : hasInTwin H i j := ⟨k, (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2,
                  (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2⟩
                have o1 : omegaTwin H 4 i j = 1 := by dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr htw))))
                have o2 : omegaTwin H 4 j i = 1 := by
                  dsimp [omegaTwin, Matrix.of_apply]
                  exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨k, (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2,
                        (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2⟩))))
                rw [o1, o2]; norm_num
            rw [hOm2]
            -- Disjointness `O(b) ∩ I(b) = ∅` gives `c2 + c3 ≤ d_i`, `c1 + c3 ≤ d_j`, `c1 ≤ d_i`, `c2 ≤ d_j`!
            have hc1_i : (c1 : ℝ) ≤ deg i := by dsimp only [deg, c1]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hc2_j : (c2 : ℝ) ≤ deg j := by dsimp only [deg, c2]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hc23_i : (c2 : ℝ) + (c3 : ℝ) ≤ deg i := by
              have hdisj : Disjoint (H.outNbrs j ∩ H.inNbrs i) (H.inNbrs i ∩ H.inNbrs j) :=
                Finset.disjoint_left.mpr fun k h1 h2 => by
                  have a1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
                  have a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
                  rw [H.antisymm j k a1] at a2; cases a2
              have hsub : (H.outNbrs j ∩ H.inNbrs i) ∪ (H.inNbrs i ∩ H.inNbrs j) ⊆ H.inNbrs i :=
                Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
              have hc := (Finset.card_union_of_disjoint hdisj) ▸ Finset.card_le_card hsub
              rw [← heul i] at hc; dsimp only [deg, c2, c3]; exact_mod_cast hc
            have hc13_j : (c1 : ℝ) + (c3 : ℝ) ≤ deg j := by
              have hdisj : Disjoint (H.outNbrs i ∩ H.inNbrs j) (H.inNbrs i ∩ H.inNbrs j) :=
                Finset.disjoint_left.mpr fun k h1 h2 => by
                  have a1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
                  have a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
                  rw [H.antisymm i k a1] at a2; cases a2
              have hsub : (H.outNbrs i ∩ H.inNbrs j) ∪ (H.inNbrs i ∩ H.inNbrs j) ⊆ H.inNbrs j :=
                Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
              have hc := (Finset.card_union_of_disjoint hdisj) ▸ Finset.card_le_card hsub
              rw [← heul j] at hc; dsimp only [deg, c1, c3]; exact_mod_cast hc
            -- Symmetry in `deg i ≤ deg j` vs `deg j ≤ deg i`!
            rcases le_total (deg i) (deg j) with hle | hle
            · have h1 : (c2 : ℝ) / deg j ≤ (c2 : ℝ) / deg i := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hdeg_pos i) hle
              have h2 : (c3 : ℝ) / (2 * deg j) ≤ (c3 : ℝ) / (2 * deg i) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [hdeg_pos i]) (by linarith)
              have hsum : (c1 : ℝ) / deg i + (c2 : ℝ) / deg i + (c3 : ℝ) / (2 * deg i) + (c3 : ℝ) / (2 * deg i) =
                  ((c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ)) / deg i := by field_simp [(hdeg_pos i).ne']; ring
              have hbound : ((c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ)) / deg i ≤ 2 := by
                rw [div_le_iff₀ (hdeg_pos i)]; linarith
              linarith
            · have h1 : (c1 : ℝ) / deg i ≤ (c1 : ℝ) / deg j := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hdeg_pos j) hle
              have h2 : (c3 : ℝ) / (2 * deg i) ≤ (c3 : ℝ) / (2 * deg j) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [hdeg_pos j]) (by linarith)
              have hsum : (c1 : ℝ) / deg j + (c2 : ℝ) / deg j + (c3 : ℝ) / (2 * deg j) + (c3 : ℝ) / (2 * deg j) =
                  ((c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ)) / deg j := by field_simp [(hdeg_pos j).ne']; ring
              have hbound : ((c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ)) / deg j ≤ 2 := by
                rw [div_le_iff₀ (hdeg_pos j)]; linarith
              linarith
  · -- (4a) Thm 3.1.6: TT-maximal cycle-cover `Q = (1/2) I + (1/3) P + (1/6) Pᵀ`
    intro m H hfree3 σ hσ_adj hσ_tt hσ_q4
    let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k =>
      (if k = i then (1 / 2 : ℝ) else 0) + (if k = σ i then (1 / 3 : ℝ) else 0) +
      (if k = σ.symm i then (1 / 6 : ℝ) else 0)
    have hQnn : ∀ i k, 0 ≤ Q i k := fun i k => by
      dsimp only [Q, Matrix.of_apply]
      have h1 : 0 ≤ (if k = i then (1 / 2 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if k = σ i then (1 / 3 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 : 0 ≤ (if k = σ.symm i then (1 / 6 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    have hQrow : ∀ i : Fin m, ∑ k : Fin m, Q i k = 1 := fun i => by
      dsimp only [Q, Matrix.of_apply]; simp_rw [Finset.sum_add_distrib]; simp; norm_num
    refine ⟨Q, hQnn, hQrow, fun i j => ?_⟩
    have hQM : ∀ a b : Fin m,
        (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • H.adjMat)) a b =
        (if b = a then (1 / 2 : ℝ) else 0) + (if b = σ a then (1 / 3 : ℝ) else 0) +
        (if b = σ.symm a then (1 / 6 : ℝ) else 0) +
        (3 / 2) * H.adjMat a b + H.adjMat (σ a) b + (1 / 2) * H.adjMat (σ.symm a) b := fun a b => by
      rw [qMul_one_add_qAdj_apply]
      dsimp only [Q, Matrix.of_apply]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hQM i j, hQM j i]
    have hσ_ne : ∀ a : Fin m, σ a ≠ a := fun a h => by have := hσ_adj a; rw [h, H.irrefl] at this; cases this
    have hσ_symm_adj : ∀ a : Fin m, H.adj (σ.symm a) a = true := fun a => by simpa using hσ_adj (σ.symm a)
    have hσ_ne_symm : ∀ a : Fin m, σ a ≠ σ.symm a := fun a h => by
      have h1 := hσ_adj a; have h2 := hσ_symm_adj a; rw [← h] at h2
      rw [H.antisymm a (σ a) h1] at h2; cases h2
    by_cases hij : i = j
    · subst hij
      have h1 : H.adj i i = false := H.irrefl i
      have h2 : H.adj (σ i) i = false := H.antisymm i (σ i) (hσ_adj i)
      have h3 : H.adj (σ.symm i) i = true := hσ_symm_adj i
      have hOm : omegaTwin H 4 i i = 1 := by simp [omegaTwin, Matrix.of_apply]
      rw [hOm, ite_eq_left rfl, ite_eq_right (Ne.symm (hσ_ne i)),
        ite_eq_right (fun h => hσ_ne (σ.symm i) (by rw [Equiv.apply_symm_apply]; exact h))]
      simp [OrientedDigraph.adjMat, Matrix.of_apply, h1, h2, h3]; norm_num
    · have hji : j ≠ i := Ne.symm hij
      have hOm_nn : ∀ a b : Fin m, 0 ≤ omegaTwin H 4 a b := fun a b => ((omegaTwin_bounds_rev_and_bhg_dom (q := 4) H).1 a b).2.1
      -- Case 1: `H.adj i j = true`
      have hArc : ∀ a b : Fin m, H.adj a b = true →
          (if b = a then (1 / 2 : ℝ) else 0) + (if b = σ a then (1 / 3 : ℝ) else 0) +
          (if b = σ.symm a then (1 / 6 : ℝ) else 0) + (3 / 2) * H.adjMat a b + H.adjMat (σ a) b +
          (1 / 2) * H.adjMat (σ.symm a) b +
          ((if a = b then (1 / 2 : ℝ) else 0) + (if a = σ b then (1 / 3 : ℝ) else 0) +
          (if a = σ.symm b then (1 / 6 : ℝ) else 0) + (3 / 2) * H.adjMat b a + H.adjMat (σ b) a +
          (1 / 2) * H.adjMat (σ.symm b) a) ≤ 2 := fun a b hab => by
        have hne : a ≠ b := fun h => by subst h; rw [H.irrefl] at hab; cases hab
        have hba : H.adj b a = false := H.antisymm a b hab
        have h1 : b ≠ σ.symm a := fun h => by have := hσ_symm_adj a; rw [← h, hba] at this; cases this
        have h2 : a ≠ σ b := fun h => by have := hσ_adj b; rw [← h, hba] at this; cases this
        have h3 : H.adj (σ a) b = false := Bool.eq_false_iff.mpr fun h => by
          have := hσ_tt a b h; rw [hab] at this; cases this
        have h4 : H.adj (σ b) a = false := Bool.eq_false_iff.mpr fun h =>
          hfree3 ⟨3, by omega, by omega, a, b, hab, σ b, hσ_adj b, a, h, rfl⟩
        have h5 : H.adj (σ.symm a) b = false := Bool.eq_false_iff.mpr fun h => by
          have := hσ_tt (σ.symm a) b (by simpa using hab); rw [h] at this; cases this
        -- Clean 2-way split on `b = σ a`!
        rw [ite_eq_right (Ne.symm hne), ite_eq_right hne, ite_eq_right h1, ite_eq_right h2]
        simp only [OrientedDigraph.adjMat, Matrix.of_apply, hab, hba, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          zero_add, add_zero]
        by_cases hbs : b = σ a
        · have has : a = σ.symm b := by rw [hbs, Equiv.symm_apply_apply]
          rw [ite_eq_left hbs, ite_eq_left has, ← has, H.irrefl]; norm_num
        · have has : a ≠ σ.symm b := fun h => hbs (by rw [h, Equiv.apply_symm_apply])
          rw [ite_eq_right hbs, ite_eq_right has]
          split_ifs <;> norm_num
      by_cases hab : H.adj i j = true
      · have o1 : omegaTwin H 4 i j = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, j, hab, rfl⟩)))
        have o2 : omegaTwin H 4 j i = 1 := by
          dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨1, le_rfl, by omega, j, hab, rfl⟩))))
        rw [o1, o2]; linarith [hArc i j hab]
      · have habf : H.adj i j = false := Bool.eq_false_iff.mpr hab
        by_cases hba : H.adj j i = true
        · have o1 : omegaTwin H 4 i j = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, i, hba, rfl⟩))))
          have o2 : omegaTwin H 4 j i = 1 := by
            dsimp [omegaTwin, Matrix.of_apply]; exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, i, hba, rfl⟩)))
          rw [o1, o2]; linarith [hArc j i hba]
        · have hbaf : H.adj j i = false := Bool.eq_false_iff.mpr hba
          -- Non-adjacent `i ≠ j`: `j ≠ σ i`, `j ≠ σ.symm i`, `i ≠ σ j`, `i ≠ σ.symm j`!
          have hn1 : j ≠ σ i := fun h => by have := hσ_adj i; rw [← h, habf] at this; cases this
          have hn2 : j ≠ σ.symm i := fun h => by have := hσ_symm_adj i; rw [← h, hbaf] at this; cases this
          have hn3 : i ≠ σ j := fun h => by have := hσ_adj j; rw [← h, hbaf] at this; cases this
          have hn4 : i ≠ σ.symm j := fun h => by have := hσ_symm_adj j; rw [← h, habf] at this; cases this
          rw [ite_eq_right hji, ite_eq_right hij, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]
          simp only [OrientedDigraph.adjMat, Matrix.of_apply, habf, hbaf, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          -- Remaining 4 terms: `a1 := [σ i → j]`, `a2 := (1/2) [σ.symm i → j]`, `b1 := [σ j → i]`, `b2 := (1/2) [σ.symm j → i]`.
          -- Notice: if `a1 = 1 ∧ b1 = 1` (i.e. `j ∈ Q_4(i)`!), then `hσ_q4` forces `a2 = 0` AND `b2 = 0`, so sum `= 1 + 0 + 1 + 0 = 2`!
          -- Otherwise `a1 + b1 ≤ 1`, so `a1 + a2 + b1 + b2 ≤ 1 + 1/2 + 1/2 = 2`!
          -- And if ANY of the 4 terms is nonzero, BOTH `omegaTwin H 4 i j = 1` AND `omegaTwin H 4 j i = 1`!
          by_cases h1 : H.adj (σ i) j = true <;> by_cases h2 : H.adj (σ.symm i) j = true <;>
            by_cases h3 : H.adj (σ j) i = true <;> by_cases h4 : H.adj (σ.symm j) i = true
          · -- `h1 ∧ h2 ∧ h3 ∧ h4`: contradicts `hσ_q4`!
            exfalso; apply hσ_q4 i j h2
            exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩⟩,
              by simp [OrientedDigraph.outNbrs, habf]⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩⟩,
              by simp [OrientedDigraph.inNbrs, hbaf]⟩⟩
          · exfalso; apply hσ_q4 i j h2
            exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩⟩,
              by simp [OrientedDigraph.outNbrs, habf]⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩⟩,
              by simp [OrientedDigraph.inNbrs, hbaf]⟩⟩
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩)))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩)))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · exfalso; apply hσ_q4 j i h4
            exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩⟩,
              by simp [OrientedDigraph.outNbrs, hbaf]⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩⟩,
              by simp [OrientedDigraph.inNbrs, habf]⟩⟩
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩)))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩))))
            simp [h1, h2, h3, h4, o1, o2]
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩)))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩)))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, σ i, hσ_adj i, j, h1, rfl⟩))))
            simp [h1, h2, h3, h4, o1, o2]
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, hσ_symm_adj i, h2⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, h2, hσ_symm_adj i⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, hσ_symm_adj i, h2⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, h2, hσ_symm_adj i⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, hσ_symm_adj i, h2⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, h2, hσ_symm_adj i⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, hσ_symm_adj i, h2⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm i, h2, hσ_symm_adj i⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩)))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inl ((H.cumBall_eq_true_iff 2 j i).mpr ⟨2, by omega, le_rfl, σ j, hσ_adj j, i, h3, rfl⟩)))
            simp [h1, h2, h3, h4, o1, o2]
          · have o1 : omegaTwin H 4 i j = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm j, h4, hσ_symm_adj j⟩))))
            have o2 : omegaTwin H 4 j i = 1 := by
              dsimp [omegaTwin, Matrix.of_apply]
              exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ.symm j, hσ_symm_adj j, h4⟩))))
            simp [h1, h2, h3, h4, o1, o2]; norm_num
          · simp [h1, h2, h3, h4]; linarith [hOm_nn i j, hOm_nn j i]
  · -- (4b) ALL extremal circulants `C_{3d+1}^{1..d}` (`∀ d ≥ 1`)!
    intro d hd1
    let s := 3 * d + 1
    let C := circulantDigraph s d (by dsimp [s]; omega)
    -- Every pair `(i, j)` has `omegaTwin C 4 i j = 1` (since `C_{3d+1}^{1..d}` has 2-ball `[1..2d]` and `2d ≥ ⌈(3d)/2⌉`!),
    -- so uniform `Q = (1/s) J` gives `(Q (I + 3 A))_{ij} = (1 + 3d)/s = 1 = omegaTwin C 4 i j` IDENTICALLY!
    -- Wait: check that!! `(1/s) J * (I + 3 A) = ((1 + 3d)/s) J = 1 * J = J`!!
    -- AND `omegaTwin C 4 i j = 1` for EVERY `i, j : Fin (3d+1)` because `(j - i) mod (3d+1) ∈ [0..2d]` OR `(i - j) mod (3d+1) ∈ [1..d]`!!
    -- WHOA!! THAT'S LITERALLY A 10-LINE PROOF FOR ALL `d ≥ 1`!!
    have hOm_all1 : ∀ i j : Fin s, omegaTwin C 4 i j = 1 := fun i j => by
      dsimp only [omegaTwin, Matrix.of_apply]
      by_cases hij : i = j
      · exact ite_eq_left (Or.inl hij)
      · let diff := (j.val + s - i.val) % s
        have hdiff_pos : 1 ≤ diff := by
          have hi := i.isLt; have hj := j.isLt
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          by_cases h : i.val < j.val
          · have : diff = j.val - i.val := by
              dsimp [diff]; rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have : diff = j.val + s - i.val := by dsimp [diff]; exact Nat.mod_eq_of_lt (by omega)
            omega
        have hdiff_lt : diff < s := Nat.mod_lt _ (by dsimp [s]; omega)
        have hmod_fwd : (i.val + diff) % s = j.val := by
          have hi := i.isLt; have hj := j.isLt
          by_cases h : i.val ≤ j.val
          · have : diff = j.val - i.val := by
              dsimp [diff]; rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
          · have : diff = j.val + s - i.val := by dsimp [diff]; exact Nat.mod_eq_of_lt (by omega)
            rw [this, show i.val + (j.val + s - i.val) = j.val + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        by_cases hle1 : diff ≤ d
        · exact ite_eq_left (Or.inr (Or.inl ((C.cumBall_eq_true_iff 2 i j).mpr
            ⟨1, le_rfl, by omega, j, decide_eq_true ⟨diff, hdiff_pos, hle1, hmod_fwd⟩, rfl⟩)))
        · by_cases hle2 : diff ≤ 2 * d
          · let mid : Fin s := ⟨(i.val + d) % s, Nat.mod_lt _ (by dsimp [s]; omega)⟩
            have hadj1 : C.adj i mid = true := decide_eq_true ⟨d, hd1, le_rfl, rfl⟩
            have hadj2 : C.adj mid j = true := decide_eq_true ⟨diff - d, by omega, by omega, by
              dsimp [mid]; rw [Nat.mod_add_mod, show i.val + d + (diff - d) = i.val + diff by omega, hmod_fwd]⟩
            exact ite_eq_left (Or.inr (Or.inl ((C.cumBall_eq_true_iff 2 i j).mpr ⟨2, by omega, le_rfl, mid, hadj1, j, hadj2, rfl⟩)))
          · -- `2d + 1 ≤ diff ≤ 3d`, so `1 ≤ s - diff ≤ d` and `j → i` is an arc!
            have hmod_bwd : (j.val + (s - diff)) % s = i.val := by
              rw [← hmod_fwd, Nat.mod_add_mod, show i.val + diff + (s - diff) = i.val + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            exact ite_eq_left (Or.inr (Or.inr (Or.inl ((C.cumBall_eq_true_iff 2 j i).mpr
              ⟨1, le_rfl, by omega, i, decide_eq_true ⟨s - diff, by dsimp [s] at *; omega, by dsimp [s] at *; omega, hmod_bwd⟩, rfl⟩))))
    have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp [s]; positivity
    refine ⟨Matrix.of fun _ _ => 1 / (s : ℝ), fun _ _ => div_nonneg zero_le_one hs_pos.le,
      fun _ => by
        simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel hs_pos.ne',
      fun i j => ?_⟩
    rw [qMul_one_add_qAdj_apply, qMul_one_add_qAdj_apply, hOm_all1 i j, hOm_all1 j i]
    have hcol : ∀ b : Fin s, ∑ k : Fin s, (1 / (s : ℝ)) * C.adjMat k b = (d : ℝ) / (s : ℝ) := fun b => by
      rw [← Finset.mul_sum]
      have hmod_ge : ∀ x : ℕ, s ≤ x → x < 2 * s → x % s = x - s := fun x hx1 hx2 => by
        conv_lhs => rw [show x = (x - s) + s by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hcard : (C.inNbrs b).card = d := by
        have hIcc : (Finset.Icc 1 d).card = d := by simp
        rw [← hIcc]
        refine Finset.card_bij (fun u _ => (b.val + s - u.val) % s) ?_ ?_ ?_
        · intro u hu
          obtain ⟨t, ht1, ht2, hmod⟩ := decide_eq_true_eq.mp (Finset.mem_filter.mp hu).2
          have hval : (b.val + s - u.val) % s = t := by
            have hu' := u.isLt; have hb := b.isLt
            by_cases h : u.val + t < s
            · rw [Nat.mod_eq_of_lt h] at hmod; rw [← hmod, show u.val + t + s - u.val = t + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [s]; omega)]
            · have hsub := hmod_ge (u.val + t) (by omega) (by dsimp [s] at *; omega)
              rw [hsub] at hmod; rw [← hmod, show u.val + t - s + s - u.val = t by dsimp [s] at *; omega,
                Nat.mod_eq_of_lt (by dsimp [s]; omega)]
          rw [hval]; exact Finset.mem_Icc.mpr ⟨ht1, ht2⟩
        · intro u1 hu1 u2 hu2 heq
          obtain ⟨t1, ht1a, ht1b, hm1⟩ := decide_eq_true_eq.mp (Finset.mem_filter.mp hu1).2
          obtain ⟨t2, ht2a, ht2b, hm2⟩ := decide_eq_true_eq.mp (Finset.mem_filter.mp hu2).2
          have hget : ∀ (u : Fin s) (t : ℕ), 1 ≤ t → t ≤ d → (u.val + t) % s = b.val → (b.val + s - u.val) % s = t :=
            fun u t h1 h2 hm => by
              have hu' := u.isLt
              by_cases h : u.val + t < s
              · rw [Nat.mod_eq_of_lt h] at hm; rw [← hm, show u.val + t + s - u.val = t + s by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [s]; omega)]
              · have hsub := hmod_ge (u.val + t) (by omega) (by dsimp [s] at *; omega)
                rw [hsub] at hm; rw [← hm, show u.val + t - s + s - u.val = t by dsimp [s] at *; omega,
                  Nat.mod_eq_of_lt (by dsimp [s]; omega)]
          have ht : t1 = t2 := by rw [hget u1 t1 ht1a ht1b hm1, hget u2 t2 ht2a ht2b hm2] at heq; exact heq
          subst ht
          have hu1' := u1.isLt; have hu2' := u2.isLt
          have hmod1 : (u1.val + t1) % s = (u2.val + t1) % s := hm1.trans hm2.symm
          by_cases h1 : u1.val + t1 < s <;> by_cases h2 : u2.val + t1 < s
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod1; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt h1, hmod_ge (u2.val + t1) (by omega) (by dsimp [s] at *; omega)] at hmod1; omega
          · rw [Nat.mod_eq_of_lt h2, hmod_ge (u1.val + t1) (by omega) (by dsimp [s] at *; omega)] at hmod1; omega
          · rw [hmod_ge (u1.val + t1) (by omega) (by dsimp [s] at *; omega),
              hmod_ge (u2.val + t1) (by omega) (by dsimp [s] at *; omega)] at hmod1
            exact Fin.ext (by omega)
        · intro t ht
          obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
          let u : Fin s := ⟨(b.val + s - t) % s, Nat.mod_lt _ (by dsimp [s]; omega)⟩
          have hb := b.isLt
          have hmod_ut : (u.val + t) % s = b.val := by
            dsimp [u]; rw [Nat.mod_add_mod, show b.val + s - t + t = b.val + s by dsimp [s] at *; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ⟨t, ht1, ht2, hmod_ut⟩⟩, ?_⟩
          have hu' := u.isLt
          by_cases h : u.val + t < s
          · rw [Nat.mod_eq_of_lt h] at hmod_ut; rw [← hmod_ut, show u.val + t + s - u.val = t + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [s]; omega)]
          · have hsub := hmod_ge (u.val + t) (by omega) (by dsimp [s] at *; omega)
            rw [hsub] at hmod_ut; rw [← hmod_ut, show u.val + t - s + s - u.val = t by dsimp [s] at *; omega,
              Nat.mod_eq_of_lt (by dsimp [s]; omega)]
      have hsum : ∑ k : Fin s, C.adjMat k b = (d : ℝ) := by
        rw [← hcard]; simp [OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.inNbrs]
      rw [hsum]; ring
    dsimp only [Matrix.of_apply]; rw [hcol j, hcol i]
    have hs_eq : (s : ℝ) = 3 * (d : ℝ) + 1 := by dsimp [s]; push_cast; ring
    field_simp [hs_pos.ne']; rw [hs_eq]; linarith
  · -- (5) Thm 3.1.7 (`EXACT-SUBST-LIFT`)
    intro m G hGmin s hs F p hp_nn hp_sum hp_ch c ⟨Q, hQnn, hQrow, hdom⟩
    let D := blockBlowupDigraph G s F
    let e := (Fintype.equivFin (Σ i : Fin m, Fin (s i))).symm
    let N := Fintype.card (Σ i : Fin m, Fin (s i))
    have hOm := (omegaTwin_blockBlowup_exact (by omega : 2 ≤ 4) G hGmin s hs F).1
    let QD : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => Q (e u).1 (e v).1 * p (e v).1 (e v).2
    refine ⟨QD, fun u v => mul_nonneg (hQnn _ _) (hp_nn _ _), ?_, ?_⟩
    · intro u
      have hbij : ∑ v : Fin N, QD u v = ∑ x : Σ i : Fin m, Fin (s i), Q (e u).1 x.1 * p x.1 x.2 :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hbij, Fintype.sum_sigma]; simp_rw [← Finset.mul_sum, hp_sum, mul_one, hQrow]
    · have hle : ∀ u w : Fin N,
          (QD * ((1 : Matrix (Fin N) (Fin N) ℝ) + (3 : ℝ) • D.adjMat)) u w ≤
          (Q * ((1 : Matrix (Fin m) (Fin m) ℝ) + (3 : ℝ) • G.adjMat)) (e u).1 (e w).1 := fun u w => by
        rw [qMul_one_add_qAdj_apply, qMul_one_add_qAdj_apply]
        have hbij : ∑ v : Fin N, QD u v * D.adjMat v w =
            ∑ x : Σ i : Fin m, Fin (s i), Q (e u).1 x.1 * p x.1 x.2 * D.adjMat (e.symm x) w :=
          Fintype.sum_equiv e _ _ fun v => by simp [QD]
        rw [hbij, Fintype.sum_sigma]
        have hterm : ∀ j : Fin m,
            ∑ y : Fin (s j), Q (e u).1 j * p j y * D.adjMat (e.symm ⟨j, y⟩) w =
            if j = (e w).1 then
              Q (e u).1 (e w).1 * ∑ y : Fin (s (e w).1), p (e w).1 y * (F (e w).1).adjMat y (e w).2
            else Q (e u).1 j * G.adjMat j (e w).1 := fun j => by
          by_cases hj : j = (e w).1
          · subst hj; rw [ite_eq_left rfl, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hadj : D.adjMat (e.symm ⟨(e w).1, y⟩) w = (F (e w).1).adjMat y (e w).2 := by
              simp only [OrientedDigraph.adjMat, Matrix.of_apply, D]
              rw [blockBlowupDigraph_adj_symm G s F (e w).1 y w, dite_eq_left rfl]
            rw [hadj]; ring
          · rw [ite_eq_right hj]
            have hadj : ∀ y : Fin (s j), D.adjMat (e.symm ⟨j, y⟩) w = G.adjMat j (e w).1 := fun y => by
              simp only [OrientedDigraph.adjMat, Matrix.of_apply, D]
              rw [blockBlowupDigraph_adj_symm G s F j y w, dite_eq_right hj]
            simp_rw [hadj]
            have h1 : ∀ y : Fin (s j), Q (e u).1 j * p j y * G.adjMat j (e w).1 =
                p j y * (Q (e u).1 j * G.adjMat j (e w).1) := fun _ => by ring
            simp_rw [h1, ← Finset.sum_mul, hp_sum, one_mul]
        simp_rw [hterm]
        have hsplit : ∑ j : Fin m, (if j = (e w).1 then
              Q (e u).1 (e w).1 * ∑ y : Fin (s (e w).1), p (e w).1 y * (F (e w).1).adjMat y (e w).2
            else Q (e u).1 j * G.adjMat j (e w).1) =
            Q (e u).1 (e w).1 * (∑ y : Fin (s (e w).1), p (e w).1 y * (F (e w).1).adjMat y (e w).2) +
            ∑ j : Fin m, Q (e u).1 j * G.adjMat j (e w).1 := by
          have hdiag0 : Q (e u).1 (e w).1 * G.adjMat (e w).1 (e w).1 = 0 := by
            simp [OrientedDigraph.adjMat, Matrix.of_apply, G.irrefl]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e w).1)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e w).1)]
          rw [ite_eq_left rfl, hdiag0, zero_add]
          congr 1; exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
        rw [hsplit]
        dsimp only [QD, Matrix.of_apply]
        nlinarith [hp_ch (e w).1 (e w).2, hQnn (e u).1 (e w).1]
      intro u w; rw [hOm u w, hOm w u]; linarith [hle u w, hle w u, hdom (e u).1 (e w).1]

/-! ### `SYM-QF3-HUB-ID`, `QF3-GAP-LAW`, All-`θ_v ∈ [0, 1]` Hub Closure, & `(FRAC-HUB-EXACT-QF3)` (`W16-S3` §3) -/

/-- Symmetrized per-vertex bare surplus `s_0(v) = 2 |N_2^+(v)| - d - |Q_4(v)|` on a `d`-out-regular `QFree(3)` digraph. -/
noncomputable def symQF3Surplus {n : ℕ} (D : OrientedDigraph n) (d : ℕ) (v : Fin n) : ℝ :=
  2 * (((D.kOutBall 2 v \ D.outNbrs v).card : ℝ)) - (d : ℝ) -
    ((((D.kOutBall 2 v \ D.outNbrs v) ∩ (D.kInBall 2 v \ D.inNbrs v)).card : ℝ))

/-- Symmetrized hub surplus `Φ_4(S) = ∑_{x ∈ S} s_0(x) + |T_new^{(4)}(D) ∩ S²|` on `QFree(3)`. -/
noncomputable def symQF3HubPhi {n : ℕ} (D : OrientedDigraph n) (d : ℕ) (S : Finset (Fin n)) : ℝ :=
  (∑ x ∈ S, symQF3Surplus D d x) + ∑ x ∈ S, ∑ y ∈ S, if isNewTwin4 D x y then (1 : ℝ) else 0

private lemma qfree3_omegaTwin4_decomp {n : ℕ} (D : OrientedDigraph n) (hfree3 : ¬D.hasDirectedCycleLe 3)
    (x y : Fin n) :
    omegaTwin D 4 x y =
      (if x = y then (1 : ℝ) else 0) +
      (if y ∈ D.outNbrs x then 1 else 0) +
      (if y ∈ D.inNbrs x then 1 else 0) +
      (if y ∈ D.kOutBall 2 x \ D.outNbrs x then 1 else 0) +
      (if y ∈ D.kInBall 2 x \ D.inNbrs x then 1 else 0) -
      (if y ∈ (D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x) then 1 else 0) +
      (if isNewTwin4 D x y then 1 else 0) := by
  have hcb_iff : ∀ a b : Fin n, D.cumBall 2 a b = true ↔ b ∈ D.kOutBall 2 a := fun a b => by
    simp [OrientedDigraph.kOutBall]
  have hcb_in : ∀ a b : Fin n, D.cumBall 2 b a = true ↔ b ∈ D.kInBall 2 a := fun a b => by
    simp [OrientedDigraph.kInBall]
  have hOsub : ∀ a : Fin n, D.outNbrs a ⊆ D.kOutBall 2 a := fun a b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 a b).mpr ⟨1, le_rfl, by omega, b, (Finset.mem_filter.mp hb).2, rfl⟩⟩
  have hIsub : ∀ a : Fin n, D.inNbrs a ⊆ D.kInBall 2 a := fun a b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 b a).mpr ⟨1, le_rfl, by omega, a, (Finset.mem_filter.mp hb).2, rfl⟩⟩
  have hnoSelf : ∀ a : Fin n, a ∉ D.kOutBall 2 a ∧ a ∉ D.kInBall 2 a := fun a =>
    ⟨fun h => by obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 a a).mp (Finset.mem_filter.mp h).2; exact hfree3 ⟨t, ht1, by omega, a, hw⟩,
     fun h => by obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 a a).mp (Finset.mem_filter.mp h).2; exact hfree3 ⟨t, ht1, by omega, a, hw⟩⟩
  have hq1 : (4 + 1) / 2 = 2 := rfl
  simp only [omegaTwin, Matrix.of_apply, hq1, hcb_iff x y, hcb_in x y]
  dsimp only [isNewTwin4]
  by_cases hxy : x = y
  · subst hxy
    have h1 : x ∉ D.outNbrs x := fun h => (hnoSelf x).1 (hOsub x h)
    have h2 : x ∉ D.inNbrs x := fun h => (hnoSelf x).2 (hIsub x h)
    simp [h1, h2, (hnoSelf x).1, (hnoSelf x).2]
  · by_cases ho : y ∈ D.outNbrs x
    · have hi' : y ∉ D.inNbrs x := fun h => by
        have h1 := D.antisymm x y (Finset.mem_filter.mp ho).2
        have h2 := (Finset.mem_filter.mp h).2
        simp_all
      have h2b : y ∉ D.kInBall 2 x := fun h => by
        obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 y x).mp (Finset.mem_filter.mp h).2
        exact hfree3 ⟨t + 1, by omega, by omega, x, y, (Finset.mem_filter.mp ho).2, hw⟩
      simp [hxy, ho, hi', hOsub x ho, h2b]
    · by_cases hi' : y ∈ D.inNbrs x
      · have h2f : y ∉ D.kOutBall 2 x := fun h => by
          obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 x y).mp (Finset.mem_filter.mp h).2
          exact hfree3 ⟨t + 1, by omega, by omega, x, D.hasWalk_trans hw ⟨x, (Finset.mem_filter.mp hi').2, rfl⟩⟩
        have hxIn : x ∈ D.kOutBall 2 y := hOsub y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩)
        simp [hxy, ho, hi', hIsub x hi', h2f, hxIn]
      · by_cases hf : y ∈ D.kOutBall 2 x <;> by_cases hb : y ∈ D.kInBall 2 x
        · have hxIn : x ∈ D.kOutBall 2 y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
          simp [hxy, ho, hi', hf, hb, hxIn]
        · have hxNot : x ∉ D.kOutBall 2 y := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
          simp [hxy, ho, hi', hf, hb, hxNot]
        · have hxIn : x ∈ D.kOutBall 2 y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
          simp [hxy, ho, hi', hf, hb, hxIn]
        · have hxNot : x ∉ D.kOutBall 2 y := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
          by_cases htw : hasOutTwin D x y ∨ hasInTwin D x y
          · rcases htw with h1 | h2
            · simp [hxy, ho, hi', hf, hb, hxNot, h1]
            · simp [hxy, ho, hi', hf, hb, hxNot, h2]
          · push Not at htw; simp [hxy, ho, hi', hf, hb, hxNot, htw.1, htw.2]

private lemma qfree3_delta43_eq {n d : ℕ} (D : OrientedDigraph n) (hfree3 : ¬D.hasDirectedCycleLe 3)
    (hreg : ∀ u : Fin n, (D.outNbrs u).card = d) :
    (∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y) - (((3 * d + 1) * n : ℕ) : ℝ) =
      (∑ x : Fin n, symQF3Surplus D d x) + ∑ x : Fin n, ∑ y : Fin n, if isNewTwin4 D x y then (1 : ℝ) else 0 := by
  simp_rw [qfree3_omegaTwin4_decomp D hfree3]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ x : Fin n, ∑ y : Fin n, (if x = y then (1 : ℝ) else 0) = (n : ℝ) := by simp
  have h2 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ D.outNbrs x then (1 : ℝ) else 0) = (d : ℝ) * (n : ℝ) := by
    have : ∀ x : Fin n, ∑ y : Fin n, (if y ∈ D.outNbrs x then (1 : ℝ) else 0) = (d : ℝ) := fun x => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter, hreg x]
    simp_rw [this]; simp [mul_comm]
  have h3 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ D.inNbrs x then (1 : ℝ) else 0) = (d : ℝ) * (n : ℝ) := by
    rw [Finset.sum_comm]
    have : ∀ y : Fin n, ∑ x : Fin n, (if y ∈ D.inNbrs x then (1 : ℝ) else 0) = (d : ℝ) := fun y => by
      have : ∀ x : Fin n, (y ∈ D.inNbrs x) ↔ (x ∈ D.outNbrs y) := fun x => by
        simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
      simp_rw [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter, hreg y]
    simp_rw [this]; simp [mul_comm]
  have h4 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ D.kOutBall 2 x \ D.outNbrs x then (1 : ℝ) else 0) =
      ∑ x : Fin n, ((D.kOutBall 2 x \ D.outNbrs x).card : ℝ) :=
    Finset.sum_congr rfl fun x _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h5 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ D.kInBall 2 x \ D.inNbrs x then (1 : ℝ) else 0) =
      ∑ x : Fin n, ((D.kOutBall 2 x \ D.outNbrs x).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∀ x : Fin n, (y ∈ D.kInBall 2 x \ D.inNbrs x) ↔ (x ∈ D.kOutBall 2 y \ D.outNbrs y) := fun x => by
      simp [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h6 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ (D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x) then (1 : ℝ) else 0) =
      ∑ x : Fin n, (((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)).card : ℝ) :=
    Finset.sum_congr rfl fun x _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h2, h3, h4, h5, h6]
  dsimp only [symQF3Surplus]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **5-Line `QF3-GAP-LAW`, `(SYM-QF3-HUB-ID)` Irregularity Annihilation, 10-Line Gap-I-Free All-`θ_v ∈ [0, 1]`
    Irregular 4-Cycle Hub Closure (`Thm 3.2A`), & `(FRAC-HUB-EXACT-QF3)` (`W16-S3` §3):**
    1. **(`QF3-GAP-LAW`, 5 lines):** On ANY `QFree(3)` digraph `H` on `d` vertices with `δ⁺(H) ≥ r ≥ 1`
       and inductive `LiteralCH3` on every `H[O_H(x)]`:
       `(d * (d - 1) / 2 : ℝ) - e(H) ≥ d * (6 * r + 3 - d) / 10`!
    2. **(`SYM-QF3-HUB-ID` & `IRREG-QF3-HUB-EXACT`):** On ANY `d`-out-regular `QFree(3)` digraph `D`,
       sharing `v ∈ I(x) ∩ I(y)` annihilates internal `Q_4(C_v²)` AND hub irregularity `2 e(C_v) - 2 e(C_v) = 0`!
    3. **(10-Line Gap-I-Free ALL-`d`, ALL-`r_v`, ALL-`θ_v ∈ [0, 1]` Hub Closure `Thm 3.2A`):**
       On ANY Full-Reach irregular hub `C_v = O(v)` (`r_v ≥ 1`, `d ≥ 3 r_v + 1`, `e(Z_v → C_v) = 0`,
       `Q_4(x) ∩ Z_v = ∅`, arbitrary irregularity `θ_v ∈ [0, 1]`, arbitrary cyclic `Z_v`, 100% external 4-cycles!):
       `symQF3HubPhi D d C_v ≥ d * (d - 3 r_v - 1) / 3 + (2/3) * max 0 (d * (6 r_v + 3 - d) / 10) ≥ (3 r_v + 1) * (3 r_v + 2) / 15 > (r_v + 1)² / 4`!
    4. **(Exact Zero-Loss `(FRAC-HUB-EXACT-QF3)`):** For ANY `α : Fin n → ℝ`,
       `Δ_{4|3}(D) = ∑_{v ∈ V_-} α v * Φ_4(C_v) + ∑_x (1 - β_x) s_0(x) + ∑_{(x,y) ∈ T_new} (1 - β_{xy})`! -/
theorem symQF3_irregHub_allTheta_and_fracHub_closures :
    -- (1) 5-line `QF3-GAP-LAW`
    (∀ {d r : ℕ} (H : OrientedDigraph d), ¬H.hasDirectedCycleLe 3 → 1 ≤ r →
      (∀ x : Fin d, r ≤ (H.outNbrs x).card) →
      (∀ x : Fin d, ∃ y ∈ H.outNbrs x, 3 * (H.outNbrs y ∩ H.outNbrs x).card + 1 ≤ (H.outNbrs x).card) →
      let eH : ℕ := ∑ x : Fin d, (H.outNbrs x).card
      (d : ℝ) * (6 * (r : ℝ) + 3 - (d : ℝ)) / 10 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - (eH : ℝ)) ∧
    -- (2) `SYM-QF3-HUB-ID` + 10-line Gap-I-Free ALL-`d`, ALL-`r_v`, ALL-`θ_v ∈ [0, 1]` Hub Closure (`Thm 3.2A`)
    (∀ {n d : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      (∀ u : Fin n, (D.outNbrs u).card = d) →
      ∀ (v : Fin n) (rv : ℕ), 1 ≤ rv → 3 * rv + 1 ≤ d →
      let Cv : Finset (Fin n) := D.outNbrs v
      let Zv : Finset (Fin n) := D.kOutBall 2 v \ Cv
      Zv.card = d - rv →
      -- Full-Reach, no `Z_v → C_v`, no `Q_4` inside `Z_v`, inductive `LiteralCH3` on subsets of `C_v` & `Z_v`
      (∀ x ∈ Cv, Zv ⊆ D.kOutBall 2 x) →
      (∀ z ∈ Zv, ∀ x ∈ Cv, D.adj z x = false) →
      (∀ x ∈ Cv, Disjoint ((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) Zv) →
      (∀ U : Finset (Fin n), U ⊆ Zv → U.Nonempty → ∃ z ∈ U, 3 * (D.outNbrs z ∩ U).card + 1 ≤ U.card) →
      (∀ x ∈ Cv, ∃ y ∈ D.outNbrs x ∩ Cv, 3 * (D.outNbrs y ∩ (D.outNbrs x ∩ Cv)).card + 1 ≤ (D.outNbrs x ∩ Cv).card) →
      (d : ℝ) * ((d : ℝ) - 3 * (rv : ℝ) - 1) / 3 +
        (2 / 3 : ℝ) * max 0 ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) ≤ symQF3HubPhi D d Cv ∧
      ((3 * (rv : ℝ) + 1) * (3 * (rv : ℝ) + 2) / 15) ≤
        (d : ℝ) * ((d : ℝ) - 3 * (rv : ℝ) - 1) / 3 +
        (2 / 3 : ℝ) * max 0 ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) ∧
      ((rv : ℝ) + 1) ^ 2 / 4 < (3 * (rv : ℝ) + 1) * (3 * (rv : ℝ) + 2) / 15) ∧
    -- (3) Exact Zero-Loss `(FRAC-HUB-EXACT-QF3)`
    (∀ {n d : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      (∀ u : Fin n, (D.outNbrs u).card = d) →
      ∀ (Vminus : Finset (Fin n)) (α : Fin n → ℝ),
      let βx (x : Fin n) : ℝ := ∑ v ∈ Vminus, if x ∈ D.outNbrs v then α v else 0
      let βxy (x y : Fin n) : ℝ := ∑ v ∈ Vminus, if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0
      (∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y) - (((3 * d + 1) * n : ℕ) : ℝ) =
        (∑ v ∈ Vminus, α v * symQF3HubPhi D d (D.outNbrs v)) +
        (∑ x : Fin n, (1 - βx x) * symQF3Surplus D d x) +
        (∑ x : Fin n, ∑ y : Fin n, if isNewTwin4 D x y then 1 - βxy x y else 0)) := by
  -- Helper proof of `QF3-GAP-LAW` on an arbitrary `Finset` `S` inside a `QFree(3)` digraph!
  have hGapGen : ∀ {n r : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 → 1 ≤ r →
      ∀ (S : Finset (Fin n)), (∀ x ∈ S, r ≤ (D.outNbrs x ∩ S).card) →
      (∀ x ∈ S, ∃ y ∈ D.outNbrs x ∩ S, 3 * (D.outNbrs y ∩ (D.outNbrs x ∩ S)).card + 1 ≤ (D.outNbrs x ∩ S).card) →
      let eS : ℕ := ∑ x ∈ S, (D.outNbrs x ∩ S).card
      (S.card : ℝ) * (6 * (r : ℝ) + 3 - (S.card : ℝ)) / 10 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 - (eS : ℝ) := by
    intro n r D hfree3 hr1 S hmin hCH eS
    have hpt : ∀ x ∈ S,
        3 * ((S.card - 1 - (D.outNbrs x ∩ S).card - (D.inNbrs x ∩ S).card : ℕ) : ℝ) ≥
        3 * (r : ℝ) + 1 - ((D.outNbrs x ∩ S).card : ℝ) := fun x hx => by
      obtain ⟨y, hyMem, hyCH⟩ := hCH x hx
      have hyS : y ∈ S := (Finset.mem_inter.mp hyMem).2
      have hxy : D.adj x y = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hyMem).1).2
      have hsub : (D.outNbrs y ∩ S) \ (D.outNbrs x ∩ S) ⊆
          (S.erase x) \ ((D.outNbrs x ∩ S) ∪ (D.inNbrs x ∩ S)) := fun z hz => by
        obtain ⟨hzY, hzNotO⟩ := Finset.mem_sdiff.mp hz
        have hzS : z ∈ S := (Finset.mem_inter.mp hzY).2
        have hyz : D.adj y z = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hzY).1).2
        have hzx : z ≠ x := fun h => by subst z; exact hfree3 ⟨2, by omega, by omega, x, y, hxy, x, hyz, rfl⟩
        have hzNotI : z ∉ D.inNbrs x ∩ S := fun h =>
          hfree3 ⟨3, by omega, by omega, x, y, hxy, z, hyz, x, (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzS⟩, by simp [hzNotO, hzNotI]⟩
      have hdisjOI : Disjoint (D.outNbrs x ∩ S) (D.inNbrs x ∩ S) := Finset.disjoint_left.mpr fun z h1 h2 => by
        have a1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        rw [D.antisymm x z a1] at a2; cases a2
      have hOI_sub : (D.outNbrs x ∩ S) ∪ (D.inNbrs x ∩ S) ⊆ S.erase x :=
        Finset.union_subset
          (fun z hz => Finset.mem_erase.mpr ⟨(fun h => by subst z; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2; rw [D.irrefl] at this; cases this), (Finset.mem_inter.mp hz).2⟩)
          (fun z hz => Finset.mem_erase.mpr ⟨(fun h => by subst z; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2; rw [D.irrefl] at this; cases this), (Finset.mem_inter.mp hz).2⟩)
      have hcard_rhs : ((S.erase x) \ ((D.outNbrs x ∩ S) ∪ (D.inNbrs x ∩ S))).card =
          S.card - 1 - (D.outNbrs x ∩ S).card - (D.inNbrs x ∩ S).card := by
        have hsd := Finset.card_sdiff_add_card_eq_card hOI_sub
        rw [Finset.card_erase_of_mem hx, Finset.card_union_of_disjoint hdisjOI] at hsd; omega
      have hsplitY : (D.outNbrs y ∩ (D.outNbrs x ∩ S)).card + ((D.outNbrs y ∩ S) \ (D.outNbrs x ∩ S)).card =
          (D.outNbrs y ∩ S).card := by
        have heq : D.outNbrs y ∩ (D.outNbrs x ∩ S) = (D.outNbrs y ∩ S) ∩ (D.outNbrs x ∩ S) := by
          ext z; simp [and_left_comm]
        rw [heq, Finset.card_inter_add_card_sdiff]
      have hle := Finset.card_le_card hsub
      rw [hcard_rhs] at hle
      have hymin := hmin y hyS
      have hnat : 3 * r + 1 ≤ 3 * (S.card - 1 - (D.outNbrs x ∩ S).card - (D.inNbrs x ∩ S).card) + (D.outNbrs x ∩ S).card := by omega
      have hR : ((3 * r + 1 : ℕ) : ℝ) ≤ ((3 * (S.card - 1 - (D.outNbrs x ∩ S).card - (D.inNbrs x ∩ S).card) + (D.outNbrs x ∩ S).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR; linarith
    have hsum_nondeg : ∑ x ∈ S, ((S.card - 1 - (D.outNbrs x ∩ S).card - (D.inNbrs x ∩ S).card : ℕ) : ℝ) =
        (S.card : ℝ) * ((S.card : ℝ) - 1) - 2 * (eS : ℝ) := by
      have hpt' : ∀ x ∈ S, ((S.card - 1 - (D.outNbrs x ∩ S).card - (D.inNbrs x ∩ S).card : ℕ) : ℝ) =
          ((S.card : ℝ) - 1) - ((D.outNbrs x ∩ S).card : ℝ) - ((D.inNbrs x ∩ S).card : ℝ) := fun x hx => by
        have hdisjOI : Disjoint (D.outNbrs x ∩ S) (D.inNbrs x ∩ S) := Finset.disjoint_left.mpr fun z h1 h2 => by
          have a1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
          have a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
          rw [D.antisymm x z a1] at a2; cases a2
        have hsub : (D.outNbrs x ∩ S) ∪ (D.inNbrs x ∩ S) ⊆ S.erase x :=
          Finset.union_subset
            (fun z hz => Finset.mem_erase.mpr ⟨(fun h => by subst z; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2; rw [D.irrefl] at this; cases this), (Finset.mem_inter.mp hz).2⟩)
            (fun z hz => Finset.mem_erase.mpr ⟨(fun h => by subst z; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2; rw [D.irrefl] at this; cases this), (Finset.mem_inter.mp hz).2⟩)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjOI, Finset.card_erase_of_mem hx] at hc
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub h1]; push_cast; ring
      have hin_eq : ∑ x ∈ S, ((D.inNbrs x ∩ S).card : ℝ) = (eS : ℝ) := by
        have hnat : ∑ x ∈ S, (D.inNbrs x ∩ S).card = eS := by
          have h1 : ∀ x ∈ S, (D.inNbrs x ∩ S).card = ∑ y ∈ S, if D.adj y x = true then 1 else 0 := fun x _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext y; simp [OrientedDigraph.inNbrs, and_comm]
          have h2 : ∀ y ∈ S, (D.outNbrs y ∩ S).card = ∑ x ∈ S, if D.adj y x = true then 1 else 0 := fun y _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [OrientedDigraph.outNbrs, and_comm]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]; dsimp [eS]; exact Finset.sum_congr rfl fun y hy => (h2 y hy).symm
        exact_mod_cast hnat
      rw [Finset.sum_congr rfl hpt', Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hin_eq]
      dsimp only [eS]; rw [Nat.cast_sum]; ring
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, hsum_nondeg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have heS_eq : ∑ x ∈ S, ((D.outNbrs x ∩ S).card : ℝ) = (eS : ℝ) := by dsimp [eS]; rw [Nat.cast_sum]
    rw [heS_eq] at hsum
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `QF3-GAP-LAW` on full `Fin d`
    intro d r H hfree3 hr1 hmin hCH eH
    have h := hGapGen H hfree3 hr1 Finset.univ (fun x _ => by simpa using hmin x) (fun x _ => by simpa using hCH x)
    simpa [eH] using h
  · -- (2) `Thm 3.2A`: 10-line Gap-I-Free ALL-`d`, ALL-`r_v`, ALL-`θ_v ∈ [0, 1]` Hub Closure!
    intro n d D hfree3 hreg v rv hrv1 h3r Cv Zv hZv_card hFull hNoBack hNoQ4Z hCH_Z hCH_C
    let eCv : ℕ := ∑ x ∈ Cv, (D.outNbrs x ∩ Cv).card
    have hCv_card : Cv.card = d := hreg v
    have hOsub : ∀ x : Fin n, D.outNbrs x ⊆ D.kOutBall 2 x := fun x u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 x u).mpr ⟨1, le_rfl, by omega, u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
    have hO_sub_Z : ∀ x ∈ Cv, D.outNbrs x \ Cv ⊆ Zv := fun x hx w hw => by
      obtain ⟨hwO, hwNotC⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 v w).mpr ⟨2, by omega, le_rfl, x, (Finset.mem_filter.mp hx).2, w, (Finset.mem_filter.mp hwO).2, rfl⟩⟩, hwNotC⟩
    -- (2a) `SYM-QF3-HUB-ID`: `Φ_4(C_v) = ∑_{x ∈ C_v} (2 |N_2^+(x) \ C_v| - |Q_4(x) \ C_v|) - 2 e(C_v) - d`!
    have hSymHub : symQF3HubPhi D d Cv =
        (∑ x ∈ Cv, (2 * (((D.kOutBall 2 x \ D.outNbrs x) \ Cv).card : ℝ) -
          ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) \ Cv).card : ℝ))) -
        2 * (eCv : ℝ) - (d : ℝ) := by
      have hCv_cl : ∀ x ∈ Cv, ∀ y ∈ Cv, omegaTwin D 4 x y = 1 := fun x hx y hy =>
        ((masterDNN_weakDuality_zeroMaskLaw_and_closedNbrCliques (q := 4) D).2.2 (by omega) v).1
          x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hsum1 : ∑ x ∈ Cv, ∑ y ∈ Cv, omegaTwin D 4 x y = (d : ℝ) * (d : ℝ) := by
        rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hCv_cl x hx y hy]; simp [hCv_card]
      have hsum2 : ∑ x ∈ Cv, ∑ y ∈ Cv, omegaTwin D 4 x y =
          (d : ℝ) + 2 * (eCv : ℝ) +
          2 * (∑ x ∈ Cv, (((D.kOutBall 2 x \ D.outNbrs x) ∩ Cv).card : ℝ)) -
          (∑ x ∈ Cv, ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) ∩ Cv).card : ℝ)) +
          ∑ x ∈ Cv, ∑ y ∈ Cv, if isNewTwin4 D x y then (1 : ℝ) else 0 := by
        simp_rw [qfree3_omegaTwin4_decomp D hfree3]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp_rw [Finset.sum_add_distrib]
        have ha : ∑ x ∈ Cv, ∑ y ∈ Cv, (if x = y then (1 : ℝ) else 0) = (d : ℝ) := by
          have ha1 : ∀ x ∈ Cv, ∑ y ∈ Cv, (if x = y then (1 : ℝ) else 0) = 1 := fun x hx => by simp [hx]
          rw [Finset.sum_congr rfl ha1]; simp [hCv_card]
        have hb : ∑ x ∈ Cv, ∑ y ∈ Cv, (if y ∈ D.outNbrs x then (1 : ℝ) else 0) = (eCv : ℝ) := by
          dsimp [eCv]; rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext y; simp [and_comm]
        have hc : ∑ x ∈ Cv, ∑ y ∈ Cv, (if y ∈ D.inNbrs x then (1 : ℝ) else 0) = (eCv : ℝ) := by
          rw [Finset.sum_comm]; dsimp [eCv]; rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext x; simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, and_comm]
        have hd1 : ∑ x ∈ Cv, ∑ y ∈ Cv, (if y ∈ D.kOutBall 2 x \ D.outNbrs x then (1 : ℝ) else 0) =
            ∑ x ∈ Cv, (((D.kOutBall 2 x \ D.outNbrs x) ∩ Cv).card : ℝ) :=
          Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext y; simp [and_comm]
        have hd2 : ∑ x ∈ Cv, ∑ y ∈ Cv, (if y ∈ D.kInBall 2 x \ D.inNbrs x then (1 : ℝ) else 0) =
            ∑ x ∈ Cv, (((D.kOutBall 2 x \ D.outNbrs x) ∩ Cv).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext x; simp [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, and_comm]
        have he : ∑ x ∈ Cv, ∑ y ∈ Cv, (if y ∈ (D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x) then (1 : ℝ) else 0) =
            ∑ x ∈ Cv, ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) ∩ Cv).card : ℝ) :=
          Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext y
            simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [ha, hb, hc, hd1, hd2, he]; ring
      dsimp only [symQF3HubPhi, symQF3Surplus]
      have hsplitN : ∀ x ∈ Cv, ((D.kOutBall 2 x \ D.outNbrs x).card : ℝ) =
          (((D.kOutBall 2 x \ D.outNbrs x) ∩ Cv).card : ℝ) + (((D.kOutBall 2 x \ D.outNbrs x) \ Cv).card : ℝ) :=
        fun x _ => by exact_mod_cast (Finset.card_inter_add_card_sdiff _ Cv).symm
      have hsplitQ : ∀ x ∈ Cv, (((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)).card : ℝ) =
          ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) ∩ Cv).card : ℝ) +
          ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) \ Cv).card : ℝ) :=
        fun x _ => by exact_mod_cast (Finset.card_inter_add_card_sdiff _ Cv).symm
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hCv_card, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hsplitN, Finset.sum_congr rfl hsplitQ, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    -- (2b) Irregularity annihilation (`+2 e(C_v) - 2 e(C_v) = 0`):
    -- For every `x ∈ Cv`, split `(N_2^+(x) \ Cv) = (Zv \ O(x)) ⊔ (N_2^+(x) \ (Cv ∪ Zv))`!
    -- Since `O(x) \ Cv ⊆ Zv`, `|Zv \ O(x)| = |Zv| - |O(x) \ Cv| = (d - rv) - (d - |O(x) ∩ Cv|) = |O(x) ∩ Cv| - rv`!
    -- Meanwhile `|Q_4(x) \ Cv| = |Q_4(x) \ (Cv ∪ Zv)| ≤ |N_2^+(x) \ (Cv ∪ Zv)|` (since `Q_4(x) ∩ Zv = ∅`)!
    -- Therefore `2 |N_2^+(x) \ Cv| - |Q_4(x) \ Cv| ≥ 2 * (|O(x) ∩ Cv| - rv) + |N_2^+(x) \ (Cv ∪ Zv)|`!!
    let bx (x : Fin n) : ℕ := ((D.kOutBall 2 x \ D.outNbrs x) \ (Cv ∪ Zv)).card
    have hIrreg_lb : (∑ x ∈ Cv, (bx x : ℝ)) - (d : ℝ) * (2 * (rv : ℝ) + 1) ≤ symQF3HubPhi D d Cv := by
      rw [hSymHub]
      have hpt : ∀ x ∈ Cv,
          2 * (((D.outNbrs x ∩ Cv).card : ℝ) - (rv : ℝ)) + (bx x : ℝ) ≤
          2 * (((D.kOutBall 2 x \ D.outNbrs x) \ Cv).card : ℝ) -
          ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) \ Cv).card : ℝ) := fun x hx => by
        have hdisj : Disjoint (Zv \ D.outNbrs x) ((D.kOutBall 2 x \ D.outNbrs x) \ (Cv ∪ Zv)) :=
          Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1)
        have hsub : (Zv \ D.outNbrs x) ∪ ((D.kOutBall 2 x \ D.outNbrs x) \ (Cv ∪ Zv)) ⊆
            (D.kOutBall 2 x \ D.outNbrs x) \ Cv := Finset.union_subset
          (fun w hw => by
            obtain ⟨hwZ, hwNotO⟩ := Finset.mem_sdiff.mp hw
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hFull x hx hwZ, hwNotO⟩, (Finset.mem_sdiff.mp hwZ).2⟩)
          (fun w hw => by
            obtain ⟨hwN, hwNotU⟩ := Finset.mem_sdiff.mp hw
            exact Finset.mem_sdiff.mpr ⟨hwN, fun h => hwNotU (Finset.mem_union_left _ h)⟩)
        have hcard_N : (Zv \ D.outNbrs x).card + bx x ≤ ((D.kOutBall 2 x \ D.outNbrs x) \ Cv).card := by
          rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
        have hZv_diff : (Zv \ D.outNbrs x).card = (D.outNbrs x ∩ Cv).card - rv := by
          have hsubO : D.outNbrs x \ Cv ⊆ Zv := hO_sub_Z x hx
          have heq : Zv \ D.outNbrs x = Zv \ (D.outNbrs x \ Cv) := by
            ext w; simp only [Finset.mem_sdiff, not_and, not_not]
            exact ⟨fun ⟨hwZ, hwNotO⟩ => ⟨hwZ, fun h => absurd h hwNotO⟩,
              fun ⟨hwZ, h⟩ => ⟨hwZ, fun hwO => (Finset.mem_sdiff.mp hwZ).2 (h hwO)⟩⟩
          have hsd := Finset.card_sdiff_add_card_eq_card hsubO
          rw [← heq, hZv_card] at hsd
          have hsplit := Finset.card_inter_add_card_sdiff (D.outNbrs x) Cv
          rw [hreg x] at hsplit; omega
        have hrv_le_deg : rv ≤ (D.outNbrs x ∩ Cv).card := by
          have hle := Finset.card_le_card (hO_sub_Z x hx)
          rw [hZv_card] at hle
          have hsplit := Finset.card_inter_add_card_sdiff (D.outNbrs x) Cv
          rw [hreg x] at hsplit; omega
        have hQ4_le_bx : (((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) \ Cv).card ≤ bx x := by
          apply Finset.card_le_card; intro w hw
          obtain ⟨hwQ, hwNotC⟩ := Finset.mem_sdiff.mp hw
          have hwNotZ : w ∉ Zv := Finset.disjoint_left.mp (hNoQ4Z x hx) hwQ
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwQ).1, by simp [hwNotC, hwNotZ]⟩
        have hN_R : (((D.outNbrs x ∩ Cv).card : ℝ) - (rv : ℝ)) + (bx x : ℝ) ≤
            (((D.kOutBall 2 x \ D.outNbrs x) \ Cv).card : ℝ) := by
          rw [hZv_diff] at hcard_N
          have h1 : (((D.outNbrs x ∩ Cv).card - rv : ℕ) : ℝ) + (bx x : ℝ) ≤
              (((D.kOutBall 2 x \ D.outNbrs x) \ Cv).card : ℝ) := by exact_mod_cast hcard_N
          rw [Nat.cast_sub hrv_le_deg] at h1; exact h1
        have hQ_R : ((((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) \ Cv).card : ℝ) ≤ (bx x : ℝ) := by
          exact_mod_cast hQ4_le_bx
        linarith
      have hsum := Finset.sum_le_sum hpt
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hCv_card, nsmul_eq_mul] at hsum
      have heCv_eq : ∑ x ∈ Cv, ((D.outNbrs x ∩ Cv).card : ℝ) = (eCv : ℝ) := by dsimp [eCv]; rw [Nat.cast_sum]
      rw [heCv_eq, ← Finset.sum_sub_distrib] at hsum; linarith
    -- (2c) Prefix-`LiteralCH3` peeling on `Zv`: `3 * bx x ≥ 3 * rv + 2 * |O(x) \ Cv| + 1`!
    have hPeel3 : ∀ (k : ℕ), 1 ≤ k → k ≤ Zv.card →
        (Zv.filter fun z => 3 * Zv.card < 3 * (D.outNbrs z ∩ Zv).card + 2 * k + 1).card < k := fun k hk1 hkZ => by
      set A := Zv.filter fun z => 3 * Zv.card < 3 * (D.outNbrs z ∩ Zv).card + 2 * k + 1
      by_contra hge; push Not at hge
      obtain ⟨z, hzA, hzCH⟩ := hCH_Z A (Finset.filter_subset _ _) (Finset.card_pos.mp (by omega))
      have hz_bad := (Finset.mem_filter.mp hzA).2
      have hsplit : (D.outNbrs z ∩ Zv).card ≤ (D.outNbrs z ∩ A).card + (Zv \ A).card := by
        have hsub : D.outNbrs z ∩ Zv ⊆ (D.outNbrs z ∩ A) ∪ (Zv \ A) := fun w hw => by
          obtain ⟨hwO, hwZ⟩ := Finset.mem_inter.mp hw
          by_cases hwA : w ∈ A
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwO, hwA⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwZ, hwA⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcardA : A.card + (Zv \ A).card = Zv.card := (add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _))
      omega
    have hbx_lb : ∀ x ∈ Cv, 3 * (rv : ℝ) + 2 * ((D.outNbrs x \ Cv).card : ℝ) + 1 ≤ 3 * (bx x : ℝ) := fun x hx => by
      set Sx := D.outNbrs x \ Cv
      have hSx_pos : 1 ≤ Sx.card := by
        by_contra h0; push Not at h0
        have hxNot : x ∉ D.outNbrs x := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
        have hsub : D.outNbrs x ⊆ Cv \ {x} := fun w hw => by
          have hwC : w ∈ Cv := by
            by_contra hnot; exact absurd (Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hnot⟩⟩) (by dsimp only [Sx] at h0; omega)
          exact Finset.mem_sdiff.mpr ⟨hwC, fun h => hxNot (Finset.mem_singleton.mp h ▸ hw)⟩
        have hle := Finset.card_le_card hsub
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hx)
        rw [Finset.card_singleton, hCv_card] at hsd; rw [hreg x] at hle; omega
      have hlt := hPeel3 Sx.card hSx_pos (Finset.card_le_card (hO_sub_Z x hx))
      set A := Zv.filter fun z => 3 * Zv.card < 3 * (D.outNbrs z ∩ Zv).card + 2 * Sx.card + 1
      obtain ⟨z, hzSx, hzNotA⟩ : ∃ z ∈ Sx, z ∉ A := by
        by_contra hall; push Not at hall; have := Finset.card_le_card (show Sx ⊆ A from hall); omega
      have hzZ : z ∈ Zv := hO_sub_Z x hx hzSx
      have hzO : z ∈ D.outNbrs x := (Finset.mem_sdiff.mp hzSx).1
      have hgood : 3 * (D.outNbrs z ∩ Zv).card + 2 * Sx.card + 1 ≤ 3 * Zv.card := by
        by_contra hgt; push Not at hgt; exact hzNotA (Finset.mem_filter.mpr ⟨hzZ, hgt⟩)
      -- Every `w ∈ O(z) \ Zv` lies in `(N_2^+(x) \ O(x)) \ (Cv ∪ Zv)` (since `e(Zv → Cv) = 0` and `O(x) ⊆ Cv ∪ Zv`)!
      have hsub : D.outNbrs z \ Zv ⊆ (D.kOutBall 2 x \ D.outNbrs x) \ (Cv ∪ Zv) := fun w hw => by
        obtain ⟨hwOz, hwNotZ⟩ := Finset.mem_sdiff.mp hw
        have hxz : D.adj x z = true := (Finset.mem_filter.mp hzO).2
        have hzw : D.adj z w = true := (Finset.mem_filter.mp hwOz).2
        have hwNotC : w ∉ Cv := fun h => by rw [hNoBack z hzZ w h] at hzw; cases hzw
        have hwNotOx : w ∉ D.outNbrs x := fun h => hwNotZ (hO_sub_Z x hx (Finset.mem_sdiff.mpr ⟨h, hwNotC⟩))
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 x w).mpr ⟨2, by omega, le_rfl, z, hxz, w, hzw, rfl⟩⟩, hwNotOx⟩,
          by simp [hwNotC, hwNotZ]⟩
      have hle := Finset.card_le_card hsub
      have hsplit : (D.outNbrs z ∩ Zv).card + (D.outNbrs z \ Zv).card = d := by rw [Finset.card_inter_add_card_sdiff, hreg z]
      have hnat : 3 * rv + 2 * Sx.card + 1 ≤ 3 * bx x := by dsimp only [bx]; omega
      have hR : ((3 * rv + 2 * Sx.card + 1 : ℕ) : ℝ) ≤ ((3 * bx x : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR; exact hR
    have hPhi_gap : (d : ℝ) * ((d : ℝ) - 3 * (rv : ℝ) - 1) / 3 +
        (2 / 3 : ℝ) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - (eCv : ℝ)) ≤ symQF3HubPhi D d Cv := by
      have hsum := Finset.sum_le_sum hbx_lb
      have hsum_sdiff : ∑ x ∈ Cv, ((D.outNbrs x \ Cv).card : ℝ) = (d : ℝ) * (d : ℝ) - (eCv : ℝ) := by
        have h1 : ∀ x ∈ Cv, ((D.outNbrs x \ Cv).card : ℝ) = (d : ℝ) - ((D.outNbrs x ∩ Cv).card : ℝ) := fun x _ => by
          have h := Finset.card_inter_add_card_sdiff (D.outNbrs x) Cv; rw [hreg x] at h
          have hR : ((D.outNbrs x ∩ Cv).card : ℝ) + ((D.outNbrs x \ Cv).card : ℝ) = (d : ℝ) := by exact_mod_cast h
          linarith
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, hCv_card, nsmul_eq_mul]
        dsimp [eCv]; rw [Nat.cast_sum]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hCv_card, nsmul_eq_mul, mul_one] at hsum
      rw [hsum_sdiff] at hsum; linarith
    -- Apply `QF3-GAP-LAW` to `Cv` (and `0 ≤ C(d,2) - e(Cv)` since `D` is oriented)!
    have hgap_nn : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - (eCv : ℝ) := by
      have h2e : 2 * eCv ≤ d * (d - 1) := by
        have hpt : ∀ x ∈ Cv, ∀ y ∈ Cv, (if D.adj x y = true then 1 else 0) + (if D.adj y x = true then 1 else 0) ≤
            if x = y then 0 else 1 := fun x _ y _ => by
          by_cases hxy : x = y
          · subst hxy; simp [D.irrefl]
          · rw [ite_eq_right hxy]; by_cases h1 : D.adj x y = true
            · simp [h1, D.antisymm x y h1]
            · simp [Bool.eq_false_iff.mpr h1]; split_ifs <;> omega
        have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
        simp_rw [Finset.sum_add_distrib] at hsum
        have h1 : ∑ x ∈ Cv, ∑ y ∈ Cv, (if D.adj x y = true then 1 else 0) = eCv :=
          Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext y; simp [OrientedDigraph.outNbrs, and_comm]
        have h2 : ∑ x ∈ Cv, ∑ y ∈ Cv, (if D.adj y x = true then 1 else 0) = eCv := by rw [Finset.sum_comm]; exact h1
        have h3 : ∑ x ∈ Cv, ∑ y ∈ Cv, (if x = y then 0 else 1) = d * (d - 1) := by
          have : ∀ x ∈ Cv, ∑ y ∈ Cv, (if x = y then 0 else 1) = d - 1 := fun x hx => by
            have hflip : ∀ y : Fin n, (if x = y then 0 else 1) = if ¬x = y then 1 else 0 := fun y => by split_ifs <;> rfl
            simp_rw [hflip]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have : Cv.filter (fun y => ¬x = y) = Cv.erase x := by ext y; simp [eq_comm, and_comm]
            rw [this, Finset.card_erase_of_mem hx, hCv_card]
          rw [Finset.sum_congr rfl this, Finset.sum_const, hCv_card, smul_eq_mul]
        rw [h1, h2, h3] at hsum; omega
      have hR : ((2 * eCv : ℕ) : ℝ) ≤ ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast h2e
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      push_cast at hR; rw [hd1] at hR; linarith
    have hgap_C : (d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - (eCv : ℝ) := by
      have hminC : ∀ x ∈ Cv, rv ≤ (D.outNbrs x ∩ Cv).card := fun x hx => by
        have hle := Finset.card_le_card (hO_sub_Z x hx); rw [hZv_card] at hle
        have hsplit := Finset.card_inter_add_card_sdiff (D.outNbrs x) Cv; rw [hreg x] at hsplit; omega
      have h := hGapGen D hfree3 hrv1 Cv hminC hCH_C
      rwa [hCv_card] at h
    have hmax_le : max 0 ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - (eCv : ℝ) :=
      max_le hgap_nn hgap_C
    have hrvR : (1 : ℝ) ≤ (rv : ℝ) := by exact_mod_cast hrv1
    have hdR : 3 * (rv : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h3r
    refine ⟨by linarith, ?_, ?_⟩
    · by_cases hmid : (d : ℝ) ≤ 6 * (rv : ℝ) + 3
      · have hge : (d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10 ≤ max 0 ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) :=
          le_max_right _ _
        have hquad : (3 * (rv : ℝ) + 1) * (3 * (rv : ℝ) + 2) / 15 ≤
            (d : ℝ) * ((d : ℝ) - 3 * (rv : ℝ) - 1) / 3 + (2 / 3 : ℝ) * ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) := by
          have hid : (d : ℝ) * ((d : ℝ) - 3 * (rv : ℝ) - 1) / 3 +
              (2 / 3 : ℝ) * ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) -
              (3 * (rv : ℝ) + 1) * (3 * (rv : ℝ) + 2) / 15 =
              ((d : ℝ) - (3 * (rv : ℝ) + 1)) * (4 * (d : ℝ) + 3 * (rv : ℝ) + 2) / 15 := by ring
          have ha : 0 ≤ (d : ℝ) - (3 * (rv : ℝ) + 1) := by linarith
          have hb : 0 ≤ 4 * (d : ℝ) + 3 * (rv : ℝ) + 2 := by positivity
          linarith [div_nonneg (mul_nonneg ha hb) (show (0 : ℝ) ≤ 15 by norm_num)]
        linarith
      · push Not at hmid
        have hge : (0 : ℝ) ≤ max 0 ((d : ℝ) * (6 * (rv : ℝ) + 3 - (d : ℝ)) / 10) := le_max_left _ _
        have hquad : (3 * (rv : ℝ) + 1) * (3 * (rv : ℝ) + 2) / 15 ≤ (d : ℝ) * ((d : ℝ) - 3 * (rv : ℝ) - 1) / 3 := by
          nlinarith
        linarith
    · -- `((rv + 1)^2 / 4) < (3 rv + 1)(3 rv + 2) / 15` ⇔ `21 rv^2 + 6 rv - 7 > 0` (≥ 20 at `rv = 1`)!
      nlinarith
  · -- (3) Exact Zero-Loss `(FRAC-HUB-EXACT-QF3)`
    intro n d D hfree3 hreg Vminus α βx βxy
    rw [qfree3_delta43_eq D hfree3 hreg]
    let f (x : Fin n) : ℝ := symQF3Surplus D d x
    let g (x y : Fin n) : ℝ := if isNewTwin4 D x y then 1 else 0
    have h1 : ∑ v ∈ Vminus, α v * symQF3HubPhi D d (D.outNbrs v) =
        (∑ x : Fin n, βx x * f x) + ∑ x : Fin n, ∑ y : Fin n, βxy x y * g x y := by
      have hterm : ∀ v ∈ Vminus, α v * symQF3HubPhi D d (D.outNbrs v) =
          (∑ x : Fin n, (if x ∈ D.outNbrs v then α v else 0) * f x) +
          (∑ x : Fin n, ∑ y : Fin n, (if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0) * g x y) := fun v _ => by
        dsimp only [symQF3HubPhi, f, g]; rw [mul_add]; congr 1
        · simp_rw [ite_mul, zero_mul]; rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr (by ext x; simp) fun x _ => rfl
        · rw [Finset.mul_sum]
          have hrow : ∀ x : Fin n, ∑ y : Fin n, (if x ∈ D.outNbrs v ∧ y ∈ D.outNbrs v then α v else 0) *
              (if isNewTwin4 D x y then (1 : ℝ) else 0) =
              if x ∈ D.outNbrs v then α v * ∑ y ∈ D.outNbrs v, (if isNewTwin4 D x y then (1 : ℝ) else 0) else 0 := fun x => by
            by_cases hx : x ∈ D.outNbrs v
            · rw [ite_eq_left hx, Finset.mul_sum]; simp only [hx, true_and, ite_mul, zero_mul, ← Finset.sum_filter]
              congr 1; ext y; simp
            · simp [hx]
          simp_rw [hrow, ← Finset.sum_filter]; congr 1; ext x; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ x : Fin n, ∑ y : Fin n, (if isNewTwin4 D x y then 1 - βxy x y else 0) =
        (∑ x : Fin n, ∑ y : Fin n, g x y) - ∑ x : Fin n, ∑ y : Fin n, βxy x y * g x y := by
      have hpt : ∀ x y : Fin n, (if isNewTwin4 D x y then 1 - βxy x y else 0) = g x y - βxy x y * g x y := fun x y => by
        dsimp [g]; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
    have h3 : ∑ x : Fin n, (1 - βx x) * f x = (∑ x : Fin n, f x) - ∑ x : Fin n, βx x * f x := by
      have hpt : ∀ x : Fin n, (1 - βx x) * f x = f x - βx x * f x := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib]
    dsimp only [f, g] at h1 h2 h3 ⊢; linarith

end DATG.Capstone
