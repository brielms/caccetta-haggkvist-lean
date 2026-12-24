/-
  LeanCH/DATG/BHallAndDetuning.lean
  Stage `§5.19` (Cycle 2) Pure-`CH`-Closure Modular Leaf Module #1:
  - **Part 1 — Pure Combinatorial `($\mathcal{B}$-HALL)` & `($\mathcal{B}^{(m)}$-HALL)` (`Thm 3A-3`) — Zero Determinants:**
    `twoBallSet`, `arcSet`, `bHallFP`, `bHallFQ`, `BHallHolds`, `BMHallHolds`,
    `bMHallHolds_iff_bHallHolds_of_isEulerian`,
    `bHall_implies_unweighted_eulerian_eqc2`,
    `bHall_qfree4_implies_weightedEulerianCH4`,
    `bMHall_implies_meqc2`,
    `ttFree_bMHall_unconditional`, `ttFree_meqc2_unconditional`,
    `eulerian_twoStep_ge_arcs`, and `eulerian_rectangle_bHall`.
  - **Part 2 — All-Rank Strict Two-Sided Transcendence (`Carbon Lemma D2`):**
    `carbon_lemma_D2`, `carbon_lemma_D2_poly`, and `carbon_lemma_D2_left_poly`.
  - **Part 3 — Single-Scalar Detuning TT-Free All-Rank Closure (`Thm 3A-2`):**
    `single_scalar_detuning_identity`, `ttFree_detuning_reduces_to_scaled_commutant`,
    `genericArcMat`, `HasArcMatchingRank`, `genericArcMat_det_ne_zero_iff_matching`,
    `genericArcMat_hasArcMatchingRank`, `eulerian_degree_monotonicity_lemma`,
    `scaled_commutant_rank_eq_forces_zero_mul`,
    `single_scalar_detuning_rank_eq_closure`,
    `ttFree_rankEq_sylvester_injective`, and
    `ttFree_cycleCoverable_sylvester_injective`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.SylvesterKonigHall
import LeanCH.DATG.MEQC2AndLinialShoshani

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.19A. Pure Combinatorial `($\mathcal{B}$-HALL)`, AM–GM `M-EQC2`,
            `Carbon Lemma D2`, & Single-Scalar Detuning All-Rank Closure
    ========================================================================== -/

/-! ### Part 1 — Pure Combinatorial `($\mathcal{B}$-HALL)` & `($\mathcal{B}^{(m)}$-HALL)` (`Thm 3A-3`) -/

/-- Canonical set of ordered pairs in `H_2(D) = A ∪ (A^2 \ Δ)`. -/
def twoBallSet {n : ℕ} (D : OrientedDigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => D.cumBall 2 p.1 p.2 = true

/-- Canonical set of directed arcs `A(D)`. -/
def arcSet {n : ℕ} (D : OrientedDigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => D.adj p.1 p.2 = true

/-- Canonical set of 2-step directed pairs `A^2(D)`. -/
noncomputable def twoStepSet {n : ℕ} (D : OrientedDigraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => D.hasWalk 2 p.1 p.2

lemma twoBallSet_card_eq {n : ℕ} (D : OrientedDigraph n) :
    (twoBallSet D).card = D.twoBallCount := by
  unfold twoBallSet OrientedDigraph.twoBallCount
  rw [Finset.card_filter, Fintype.sum_prod_type]

lemma arcSet_card_eq {n : ℕ} (D : OrientedDigraph n) :
    (arcSet D).card = arcCount D := by
  unfold arcSet
  rw [arcCount_eq_sum_ite, Finset.card_filter, Fintype.sum_prod_type]

lemma arcSet_subset_twoBallSet {n : ℕ} (D : OrientedDigraph n) :
    arcSet D ⊆ twoBallSet D := fun p hp => by
  have hadj : D.adj p.1 p.2 = true := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff p.1 p.2).mpr (Or.inl hadj)⟩

lemma twoStepSet_subset_twoBallSet {n : ℕ} (D : OrientedDigraph n) :
    twoStepSet D ⊆ twoBallSet D := fun p hp => by
  have hw : D.hasWalk 2 p.1 p.2 := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff p.1 p.2).mpr (Or.inr hw)⟩

/-- Row-closed `P`-arcs inside `W`: `F_P(W) = {(u, v) ∈ A : ∀ w ∈ {v} ∪ O_v, (u, w) ∈ W}`. -/
def bHallFP {n : ℕ} (D : OrientedDigraph n) (W : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    D.adj p.1 p.2 = true ∧ p ∈ W ∧ ∀ w ∈ D.outNbrs p.2, (p.1, w) ∈ W

/-- Column-closed `Q`-arcs inside `W`: `F_Q(W) = {(v, w) ∈ A : ∀ u ∈ {v} ∪ I_v, (u, w) ∈ W}`. -/
def bHallFQ {n : ℕ} (D : OrientedDigraph n) (W : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    D.adj p.1 p.2 = true ∧ p ∈ W ∧ ∀ u ∈ D.inNbrs p.1, (u, p.2) ∈ W

/-- Pure combinatorial Eulerian bivariate Hall predicate `($\mathcal{B}$-HALL)`:
    `∀ W ⊆ H_2(D), |F_P(W)| + |F_Q(W)| ≤ |W|`. Zero determinants! -/
def BHallHolds {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ W : Finset (Fin n × Fin n), W ⊆ twoBallSet D →
    (bHallFP D W).card + (bHallFQ D W).card ≤ W.card

/-- Pure combinatorial non-Eulerian capacity-truncated Hall predicate `($\mathcal{B}^{(m)}$-HALL)`:
    `∀ W ⊆ H_2(D), ∑_u (|F_P(W)_u^+| - t_u^+)_+ + ∑_w (|F_Q(W)_w^-| - t_w^-)_+ ≤ |W|`. -/
def BMHallHolds {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ W : Finset (Fin n × Fin n), W ⊆ twoBallSet D →
    (∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
        ((D.outNbrs u).card - (D.inNbrs u).card))) +
    (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
        ((D.inNbrs w).card - (D.outNbrs w).card))) ≤ W.card

lemma bMHallHolds_iff_bHallHolds_of_isEulerian {n : ℕ} {D : OrientedDigraph n}
    (hEul : D.IsEulerian) : BMHallHolds D ↔ BHallHolds D := by
  have hsumP : ∀ W : Finset (Fin n × Fin n),
      ∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
        ((D.outNbrs u).card - (D.inNbrs u).card)) = (bHallFP D W).card := fun W => by
    have ht : ∀ u, (D.outNbrs u).card - (D.inNbrs u).card = 0 := fun u => by rw [hEul u]; omega
    simp_rw [ht, Nat.sub_zero, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ p ∈ bHallFP D W, ∑ u : Fin n, (if p.1 = u then 1 else 0)
        = ∑ _p ∈ bHallFP D W, 1 := Finset.sum_congr rfl fun p _ => by simp
      _ = (bHallFP D W).card := by simp
  have hsumQ : ∀ W : Finset (Fin n × Fin n),
      ∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
        ((D.inNbrs w).card - (D.outNbrs w).card)) = (bHallFQ D W).card := fun W => by
    have ht : ∀ w, (D.inNbrs w).card - (D.outNbrs w).card = 0 := fun w => by rw [hEul w]; omega
    simp_rw [ht, Nat.sub_zero, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ p ∈ bHallFQ D W, ∑ w : Fin n, (if p.2 = w then 1 else 0)
        = ∑ _p ∈ bHallFQ D W, 1 := Finset.sum_congr rfl fun p _ => by simp
      _ = (bHallFQ D W).card := by simp
  unfold BMHallHolds BHallHolds
  constructor <;> intro h W hW
  · have h' := h W hW; rw [hsumP W, hsumQ W] at h'; exact h'
  · rw [hsumP W, hsumQ W]; exact h W hW

lemma bHallFP_twoBallSet {n : ℕ} (D : OrientedDigraph n) :
    bHallFP D (twoBallSet D) = arcSet D := by
  ext ⟨u, v⟩
  simp only [bHallFP, arcSet, twoBallSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro huv
    refine ⟨huv, (D.cumBall_two_eq_true_iff u v).mpr (Or.inl huv), fun w hw => ?_⟩
    have hvw : D.adj v w = true := (Finset.mem_filter.mp hw).2
    exact (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, huv, w, hvw, rfl⟩)

lemma bHallFQ_twoBallSet {n : ℕ} (D : OrientedDigraph n) :
    bHallFQ D (twoBallSet D) = arcSet D := by
  ext ⟨v, w⟩
  simp only [bHallFQ, arcSet, twoBallSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro hvw
    refine ⟨hvw, (D.cumBall_two_eq_true_iff v w).mpr (Or.inl hvw), fun u hu => ?_⟩
    have huv : D.adj u v = true := (Finset.mem_filter.mp hu).2
    exact (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, huv, w, hvw, rfl⟩)

/-- **Pure Combinatorial `EQC(2)` Bridge (`Thm 3A-3(1)`):**
    `($\mathcal{B}$-HALL)` at `W = H_2(D)` immediately yields `2 |A(D)| ≤ |H_2(D)|` (zero linear algebra!). -/
theorem bHall_implies_unweighted_eulerian_eqc2 {n : ℕ} (D : OrientedDigraph n)
    (hBH : BHallHolds D) : 2 * arcCount D ≤ D.twoBallCount := by
  have h := hBH (twoBallSet D) Subset.rfl
  rw [bHallFP_twoBallSet, bHallFQ_twoBallSet, arcSet_card_eq, twoBallSet_card_eq] at h
  omega

/-- **Pure Combinatorial Weighted-Eulerian & Regular `CH(4)` Closure (`Thm 3A-3(1)`):**
    If every finite Eulerian `QFree(4)` digraph satisfies `($\mathcal{B}$-HALL)`, then
    Weighted-Eulerian (and Regular) `CH(4)` holds for all `n` — with ZERO matrix determinants! -/
theorem bHall_qfree4_implies_weightedEulerianCH4
    (hBH : ∀ (m : ℕ) (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 → E.IsEulerian → BHallHolds E)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) :=
  unweighted_eulerian_eqc2_implies_weightedEulerianCH4
    (fun m E hEfree hEeul => bHall_implies_unweighted_eulerian_eqc2 E (hBH m E hEfree hEeul))
    hn D hfree x hx_nn hx_sum heul

/-- `($\mathcal{B}^{(m)}$-HALL)` at `W = H_2(D)` immediately gives `M-EQC2`:
    `2 ∑ min(d⁺(v), d⁻(v)) ≤ |H_2(D)|`. -/
theorem bMHall_implies_meqc2 {n : ℕ} (D : OrientedDigraph n)
    (hBM : BMHallHolds D) :
    2 * ∑ v : Fin n, min (D.outNbrs v).card (D.inNbrs v).card ≤ D.twoBallCount := by
  have h := hBM (twoBallSet D) Subset.rfl
  rw [bHallFP_twoBallSet, bHallFQ_twoBallSet, twoBallSet_card_eq] at h
  have hP : ∀ u : Fin n, ((arcSet D).filter fun p => p.1 = u).card = (D.outNbrs u).card := fun u => by
    refine Finset.card_bij (fun p _ => p.2)
      (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        have hadj := (Finset.mem_filter.mp h1).2
        rw [h2] at hadj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      (fun p1 hp1 p2 hp2 heq => Prod.ext
        ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq)
      (fun v hv => ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩)
  have hQ : ∀ w : Fin n, ((arcSet D).filter fun p => p.2 = w).card = (D.inNbrs w).card := fun w => by
    refine Finset.card_bij (fun p _ => p.1)
      (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        have hadj := (Finset.mem_filter.mp h1).2
        rw [h2] at hadj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      (fun p1 hp1 p2 hp2 heq => Prod.ext heq
        ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm))
      (fun u hu => ⟨(u, w), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
  have hminP : ∀ u : Fin n, (D.outNbrs u).card - ((D.outNbrs u).card - (D.inNbrs u).card) =
      min (D.outNbrs u).card (D.inNbrs u).card := fun u => by omega
  have hminQ : ∀ w : Fin n, (D.inNbrs w).card - ((D.inNbrs w).card - (D.outNbrs w).card) =
      min (D.outNbrs w).card (D.inNbrs w).card := fun w => by omega
  simp_rw [hP, hQ, hminP, hminQ] at h
  omega

/-- **Theorem `3A-3(2)` (5-Line AM–GM Fractional Matching — Unconditional `($\mathcal{B}^{(m)}$-HALL)`
    on ALL Finite TT-Free Digraphs, Arbitrary Non-Eulerian!):** -/
theorem ttFree_bMHall_unconditional {n : ℕ} (D : OrientedDigraph n) (htt : D.IsTTFree) :
    BMHallHolds D := by
  intro W hW
  let mv : Fin n → ℝ := fun u => (min (D.outNbrs u).card (D.inNbrs u).card : ℝ)
  let dp : Fin n → ℝ := fun u => ((D.outNbrs u).card : ℝ)
  let dm : Fin n → ℝ := fun u => ((D.inNbrs u).card : ℝ)
  have hmv_nn : ∀ u, 0 ≤ mv u := fun u => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmv_le_dp : ∀ u, mv u ≤ dp u := fun u => min_le_left _ _
  have hmv_le_dm : ∀ u, mv u ≤ dm u := fun u => min_le_right _ _
  let α : Fin n → Fin n → ℝ := fun u v =>
    if mv u ^ 2 + mv v ^ 2 = 0 then 0 else mv u ^ 2 / (mv u ^ 2 + mv v ^ 2)
  let β : Fin n → Fin n → ℝ := fun u v =>
    if mv u ^ 2 + mv v ^ 2 = 0 then 0 else mv v ^ 2 / (mv u ^ 2 + mv v ^ 2)
  have hα_nn : ∀ u v, 0 ≤ α u v := fun u v => by
    dsimp only [α]; split_ifs <;> positivity
  have hβ_nn : ∀ u v, 0 ≤ β u v := fun u v => by
    dsimp only [β]; split_ifs <;> positivity
  have hαβ_le : ∀ u v, α u v + β u v ≤ 1 := fun u v => by
    dsimp only [α, β]
    by_cases h0 : mv u ^ 2 + mv v ^ 2 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; rw [← add_div, div_self h0]
  have hαβ_eq : ∀ u v, 0 < mv u → α u v + β u v = 1 := fun u v hmu => by
    dsimp only [α, β]
    have hpos : 0 < mv u ^ 2 + mv v ^ 2 := by positivity
    simp only [hpos.ne', ↓reduceIte]; rw [← add_div, div_self hpos.ne']
  -- Define flow from P-side `(u, v)` and Q-side `(v, w)` into `p : Fin n × Fin n`.
  let flowP : Fin n × Fin n → Fin n × Fin n → ℝ := fun e p =>
    if p = e then α e.1 e.2 * (mv e.1 / dp e.1)
    else if p.1 = e.1 ∧ D.adj e.2 p.2 = true then β e.1 e.2 * (mv e.1 / (dp e.1 * dp e.2))
    else 0
  let flowQ : Fin n × Fin n → Fin n × Fin n → ℝ := fun e p =>
    if p = e then β e.1 e.2 * (mv e.2 / dm e.2)
    else if p.2 = e.2 ∧ D.adj p.1 e.1 = true then α e.1 e.2 * (mv e.2 / (dm e.2 * dm e.1))
    else 0
  have hflowP_nn : ∀ e p, 0 ≤ flowP e p := fun e p => by
    dsimp only [flowP]; split_ifs
    · exact mul_nonneg (hα_nn _ _) (div_nonneg (hmv_nn _) (Nat.cast_nonneg _))
    · exact mul_nonneg (hβ_nn _ _) (div_nonneg (hmv_nn _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    · exact le_rfl
  have hflowQ_nn : ∀ e p, 0 ≤ flowQ e p := fun e p => by
    dsimp only [flowQ]; split_ifs
    · exact mul_nonneg (hβ_nn _ _) (div_nonneg (hmv_nn _) (Nat.cast_nonneg _))
    · exact mul_nonneg (hα_nn _ _) (div_nonneg (hmv_nn _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    · exact le_rfl
  -- Outgoing mass from any `e ∈ bHallFP D W` lands 100% in `W` and equals `mv e.1 / dp e.1`.
  have hP_out : ∀ e ∈ bHallFP D W,
      ∑ p ∈ W, flowP e p = mv e.1 / dp e.1 := fun ⟨u, v⟩ he => by
    obtain ⟨huv, heW, hO_in⟩ := (Finset.mem_filter.mp he).2
    by_cases hmu0 : mv u = 0
    · simp [flowP, hmu0]
    · have hmu_pos : 0 < mv u := lt_of_le_of_ne (hmv_nn u) (Ne.symm hmu0)
      have hdp_pos : 0 < dp u := lt_of_lt_of_le hmu_pos (hmv_le_dp u)
      have h1_mem : (u, v) ∈ W := heW
      have hsub_O : (D.outNbrs v).image (fun w => (u, w)) ⊆ W.erase (u, v) := fun p hp => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
        have hvw : D.adj v w = true := (Finset.mem_filter.mp hw).2
        have hne : w ≠ v := fun heq => by subst heq; rw [D.irrefl] at hvw; cases hvw
        exact Finset.mem_erase.mpr ⟨fun hpair => hne (congrArg Prod.snd hpair), hO_in w hw⟩
      rw [← Finset.add_sum_erase W _ h1_mem]
      have hfirst : flowP (u, v) (u, v) = α u v * (mv u / dp u) := by simp [flowP]
      have hrest : ∑ p ∈ W.erase (u, v), flowP (u, v) p = β u v * (mv u / dp u) := by
        rw [← Finset.sum_subset hsub_O (fun p hp hnot => by
          have hpne : p ≠ (u, v) := (Finset.mem_erase.mp hp).1
          dsimp only [flowP]; rw [ite_eq_right hpne]
          split_ifs with hc
          · exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩,
              Prod.ext hc.1.symm rfl⟩
          · rfl)]
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
        have hpt : ∀ w ∈ D.outNbrs v, flowP (u, v) (u, w) = β u v * (mv u / (dp u * dp v)) :=
          fun w hw => by
            have hvw : D.adj v w = true := (Finset.mem_filter.mp hw).2
            have hne : (u, w) ≠ (u, v) := fun hp => by
              have : w = v := congrArg Prod.snd hp; subst this; rw [D.irrefl] at hvw; cases hvw
            simp [flowP, hne, hvw]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        by_cases hmv0 : mv v = 0
        · simp [β, hmv0]
        · have hmv_pos : 0 < mv v := lt_of_le_of_ne (hmv_nn v) (Ne.symm hmv0)
          have hdv_pos : 0 < dp v := lt_of_lt_of_le hmv_pos (hmv_le_dp v)
          change dp v * (β u v * (mv u / (dp u * dp v))) = β u v * (mv u / dp u)
          field_simp [hdp_pos.ne', hdv_pos.ne']
      rw [hfirst, hrest, ← add_mul, hαβ_eq u v hmu_pos, one_mul]
  -- Symmetrically, outgoing mass from any `e ∈ bHallFQ D W` lands 100% in `W` and equals `mv e.2 / dm e.2`.
  have hQ_out : ∀ e ∈ bHallFQ D W,
      ∑ p ∈ W, flowQ e p = mv e.2 / dm e.2 := fun ⟨v, w⟩ he => by
    obtain ⟨hvw, heW, hI_in⟩ := (Finset.mem_filter.mp he).2
    by_cases hmw0 : mv w = 0
    · simp [flowQ, hmw0]
    · have hmw_pos : 0 < mv w := lt_of_le_of_ne (hmv_nn w) (Ne.symm hmw0)
      have hdm_pos : 0 < dm w := lt_of_lt_of_le hmw_pos (hmv_le_dm w)
      have hsub_I : (D.inNbrs v).image (fun u => (u, w)) ⊆ W.erase (v, w) := fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have huv : D.adj u v = true := (Finset.mem_filter.mp hu).2
        have hne : u ≠ v := fun heq => by subst heq; rw [D.irrefl] at huv; cases huv
        exact Finset.mem_erase.mpr ⟨fun hpair => hne (congrArg Prod.fst hpair), hI_in u hu⟩
      rw [← Finset.add_sum_erase W _ heW]
      have hfirst : flowQ (v, w) (v, w) = β v w * (mv w / dm w) := by simp [flowQ]
      have hrest : ∑ p ∈ W.erase (v, w), flowQ (v, w) p = α v w * (mv w / dm w) := by
        rw [← Finset.sum_subset hsub_I (fun p hp hnot => by
          have hpne : p ≠ (v, w) := (Finset.mem_erase.mp hp).1
          dsimp only [flowQ]; rw [ite_eq_right hpne]
          split_ifs with hc
          · exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩,
              Prod.ext rfl hc.1.symm⟩
          · rfl)]
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
        have hpt : ∀ u ∈ D.inNbrs v, flowQ (v, w) (u, w) = α v w * (mv w / (dm w * dm v)) :=
          fun u hu => by
            have huv : D.adj u v = true := (Finset.mem_filter.mp hu).2
            have hne : (u, w) ≠ (v, w) := fun hp => by
              have : u = v := congrArg Prod.fst hp; subst this; rw [D.irrefl] at huv; cases huv
            simp [flowQ, hne, huv]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        by_cases hmv0 : mv v = 0
        · simp [α, hmv0]
        · have hmv_pos : 0 < mv v := lt_of_le_of_ne (hmv_nn v) (Ne.symm hmv0)
          have hdv_pos : 0 < dm v := lt_of_lt_of_le hmv_pos (hmv_le_dm v)
          change dm v * (α v w * (mv w / (dm w * dm v))) = α v w * (mv w / dm w)
          field_simp [hdm_pos.ne', hdv_pos.ne']
      have hsum1 : α v w + β v w = 1 := by
        dsimp only [α, β]
        have hpos : 0 < mv v ^ 2 + mv w ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hmw_pos)
        simp only [hpos.ne', ↓reduceIte]; rw [← add_div, div_self hpos.ne']
      rw [hfirst, hrest, ← add_mul, add_comm, hsum1, one_mul]
  -- Every vertex `p ∈ W` receives total load `≤ 1` by TT-freeness and AM–GM!
  have hload_le1 : ∀ p ∈ W,
      (∑ e ∈ bHallFP D W, flowP e p) + (∑ e ∈ bHallFQ D W, flowQ e p) ≤ 1 := fun ⟨u, w⟩ hpW => by
    have hFP_sub : bHallFP D W ⊆ arcSet D := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
    have hFQ_sub : bHallFQ D W ⊆ arcSet D := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
    have hsum_le : (∑ e ∈ bHallFP D W, flowP e (u, w)) + (∑ e ∈ bHallFQ D W, flowQ e (u, w)) ≤
        (∑ e ∈ arcSet D, flowP e (u, w)) + (∑ e ∈ arcSet D, flowQ e (u, w)) :=
      add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hFP_sub fun e _ _ => hflowP_nn e _)
        (Finset.sum_le_sum_of_subset_of_nonneg hFQ_sub fun e _ _ => hflowQ_nn e _)
    refine hsum_le.trans ?_
    by_cases huw : D.adj u w = true
    · -- Arc case: TT-free forbids all 2-paths `u → v → w`.
      have hP_arc : ∑ e ∈ arcSet D, flowP e (u, w) = α u w * (mv u / dp u) := by
        have hmem_uw : (u, w) ∈ arcSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
        rw [Finset.sum_eq_single_of_mem (u, w) hmem_uw]
        · simp [flowP]
        · intro ⟨u', v'⟩ he hne
          have huv' : D.adj u' v' = true := (Finset.mem_filter.mp he).2
          dsimp only [flowP]; rw [ite_eq_right (Ne.symm hne)]
          split_ifs with hc
          · obtain ⟨rfl, hvw⟩ := hc
            have hfalse := htt u v' w huv' hvw
            rw [huw] at hfalse; cases hfalse
          · rfl
      have hQ_arc : ∑ e ∈ arcSet D, flowQ e (u, w) = β u w * (mv w / dm w) := by
        have hmem_uw : (u, w) ∈ arcSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
        rw [Finset.sum_eq_single_of_mem (u, w) hmem_uw]
        · simp [flowQ]
        · intro ⟨v', w'⟩ he hne
          have hvw' : D.adj v' w' = true := (Finset.mem_filter.mp he).2
          dsimp only [flowQ]; rw [ite_eq_right (Ne.symm hne)]
          split_ifs with hc
          · obtain ⟨rfl, huv⟩ := hc
            have hfalse := htt u v' w huv hvw'
            rw [huw] at hfalse; cases hfalse
          · rfl
      rw [hP_arc, hQ_arc]
      have h1 : mv u / dp u ≤ 1 := by
        by_cases hd0 : dp u = 0
        · simp [hd0]
        · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd0))]; exact hmv_le_dp u
      have h2 : mv w / dm w ≤ 1 := by
        by_cases hd0 : dm w = 0
        · simp [hd0]
        · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd0))]; exact hmv_le_dm w
      nlinarith [hα_nn u w, hβ_nn u w, hαβ_le u w]
    · -- Non-arc case: only 2-paths `u → v → w` contribute, bounded by AM–GM!
      let mid : Finset (Fin n) := D.outNbrs u ∩ D.inNbrs w
      have hP_2 : ∑ e ∈ arcSet D, flowP e (u, w) =
          ∑ v ∈ mid, β u v * (mv u / (dp u * dp v)) := by
        have hsub : mid.image (fun v => (u, v)) ⊆ arcSet D := fun e he => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2⟩
        rw [← Finset.sum_subset hsub (fun ⟨u', v'⟩ he hnot => by
          have huv' : D.adj u' v' = true := (Finset.mem_filter.mp he).2
          have hne : (u, w) ≠ (u', v') := fun hp => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact huw huv'
          dsimp only [flowP]; rw [ite_eq_right hne]
          split_ifs with hc
          · exfalso; apply hnot
            obtain ⟨rfl, hvw⟩ := hc
            exact Finset.mem_image.mpr ⟨v', Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩, rfl⟩
          · rfl)]
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
        exact Finset.sum_congr rfl fun v hv => by
          have hvw : D.adj v w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
          have hne : (u, w) ≠ (u, v) := fun hp => by
            have heq : w = v := congrArg Prod.snd hp
            rw [heq] at hvw; rw [D.irrefl] at hvw; cases hvw
          simp [flowP, hne, hvw]
      have hQ_2 : ∑ e ∈ arcSet D, flowQ e (u, w) =
          ∑ v ∈ mid, α v w * (mv w / (dm w * dm v)) := by
        have hsub : mid.image (fun v => (v, w)) ⊆ arcSet D := fun e he => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
        rw [← Finset.sum_subset hsub (fun ⟨v', w'⟩ he hnot => by
          have hvw' : D.adj v' w' = true := (Finset.mem_filter.mp he).2
          have hne : (u, w) ≠ (v', w') := fun hp => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact huw hvw'
          dsimp only [flowQ]; rw [ite_eq_right hne]
          split_ifs with hc
          · exfalso; apply hnot
            obtain ⟨rfl, huv⟩ := hc
            exact Finset.mem_image.mpr ⟨v', Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw'⟩⟩, rfl⟩
          · rfl)]
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
        exact Finset.sum_congr rfl fun v hv => by
          have huv : D.adj u v = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
          have hne : (u, w) ≠ (v, w) := fun hp => by
            have heq : u = v := congrArg Prod.fst hp
            rw [heq] at huv; rw [D.irrefl] at huv; cases huv
          simp [flowQ, hne, huv]
      rw [hP_2, hQ_2]
      by_cases hmid0 : mid.card = 0
      · rw [Finset.card_eq_zero.mp hmid0]; simp
      · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmid0)
        have hdp_pos : 0 < dp u := by
          dsimp only [dp]
          exact_mod_cast Finset.card_pos.mpr ⟨v0, (Finset.mem_inter.mp hv0).1⟩
        have hdm_pos : 0 < dm w := by
          dsimp only [dm]
          exact_mod_cast Finset.card_pos.mpr ⟨v0, (Finset.mem_inter.mp hv0).2⟩
        have htermP : ∀ v ∈ mid, β u v * (mv u / (dp u * dp v)) ≤ 1 / (2 * dp u) := fun v _ => by
          by_cases hmv0 : mv v = 0
          · simp only [β, hmv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
              ite_self, zero_mul]
            exact div_nonneg (by norm_num) (by linarith)
          · have hmv_pos : 0 < mv v := lt_of_le_of_ne (hmv_nn v) (Ne.symm hmv0)
            have hdv_pos : 0 < dp v := lt_of_lt_of_le hmv_pos (hmv_le_dp v)
            have hden_pos : 0 < mv u ^ 2 + mv v ^ 2 := by positivity
            have ham : 2 * (mv u * mv v) ≤ mv u ^ 2 + mv v ^ 2 := by nlinarith [sq_nonneg (mv u - mv v)]
            dsimp only [β]; rw [ite_eq_right hden_pos.ne']
            rw [show mv v ^ 2 / (mv u ^ 2 + mv v ^ 2) * (mv u / (dp u * dp v)) =
                (mv u * mv v) / (mv u ^ 2 + mv v ^ 2) * (mv v / dp v) * (1 / dp u) by
                field_simp [hden_pos.ne', hdp_pos.ne', hdv_pos.ne']]
            have h1 : (mv u * mv v) / (mv u ^ 2 + mv v ^ 2) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; linarith
            have h2 : mv v / dp v ≤ 1 := by rw [div_le_one hdv_pos]; exact hmv_le_dp v
            have h3 : (mv u * mv v) / (mv u ^ 2 + mv v ^ 2) * (mv v / dp v) ≤ 1 / 2 := by
              nlinarith [div_nonneg (hmv_nn v) hdv_pos.le,
                div_nonneg (mul_nonneg (hmv_nn u) (hmv_nn v)) hden_pos.le]
            calc (mv u * mv v) / (mv u ^ 2 + mv v ^ 2) * (mv v / dp v) * (1 / dp u)
                ≤ (1 / 2) * (1 / dp u) := mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = 1 / (2 * dp u) := by ring
        have htermQ : ∀ v ∈ mid, α v w * (mv w / (dm w * dm v)) ≤ 1 / (2 * dm w) := fun v _ => by
          by_cases hmv0 : mv v = 0
          · simp only [α, hmv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
              ite_self, zero_mul]
            exact div_nonneg (by norm_num) (by linarith)
          · have hmv_pos : 0 < mv v := lt_of_le_of_ne (hmv_nn v) (Ne.symm hmv0)
            have hdv_pos : 0 < dm v := lt_of_lt_of_le hmv_pos (hmv_le_dm v)
            have hden_pos : 0 < mv v ^ 2 + mv w ^ 2 := by positivity
            have ham : 2 * (mv v * mv w) ≤ mv v ^ 2 + mv w ^ 2 := by nlinarith [sq_nonneg (mv v - mv w)]
            dsimp only [α]; rw [ite_eq_right hden_pos.ne']
            rw [show mv v ^ 2 / (mv v ^ 2 + mv w ^ 2) * (mv w / (dm w * dm v)) =
                (mv v * mv w) / (mv v ^ 2 + mv w ^ 2) * (mv v / dm v) * (1 / dm w) by
                field_simp [hden_pos.ne', hdm_pos.ne', hdv_pos.ne']]
            have h1 : (mv v * mv w) / (mv v ^ 2 + mv w ^ 2) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; linarith
            have h2 : mv v / dm v ≤ 1 := by rw [div_le_one hdv_pos]; exact hmv_le_dm v
            have h3 : (mv v * mv w) / (mv v ^ 2 + mv w ^ 2) * (mv v / dm v) ≤ 1 / 2 := by
              nlinarith [div_nonneg (hmv_nn v) hdv_pos.le,
                div_nonneg (mul_nonneg (hmv_nn v) (hmv_nn w)) hden_pos.le]
            calc (mv v * mv w) / (mv v ^ 2 + mv w ^ 2) * (mv v / dm v) * (1 / dm w)
                ≤ (1 / 2) * (1 / dm w) := mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = 1 / (2 * dm w) := by ring
        have hmid_dp : (mid.card : ℝ) ≤ dp u := by
          dsimp only [dp]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        have hmid_dm : (mid.card : ℝ) ≤ dm w := by
          dsimp only [dm]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have hSP : ∑ v ∈ mid, β u v * (mv u / (dp u * dp v)) ≤ 1 / 2 := by
          calc _ ≤ ∑ _v ∈ mid, (1 / (2 * dp u)) := Finset.sum_le_sum htermP
            _ = (mid.card : ℝ) / (2 * dp u) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
        have hSQ : ∑ v ∈ mid, α v w * (mv w / (dm w * dm v)) ≤ 1 / 2 := by
          calc _ ≤ ∑ _v ∈ mid, (1 / (2 * dm w)) := Finset.sum_le_sum htermQ
            _ = (mid.card : ℝ) / (2 * dm w) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith
  -- Compare each row/col deficit term against `∑_{e ∈ F_P/Q} mv/d`.
  have hP_lb : ∀ u : Fin n,
      ((((bHallFP D W).filter fun p => p.1 = u).card - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) ≤
        ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1) := fun u => by
    let f : ℕ := ((bHallFP D W).filter fun p => p.1 = u).card
    have hf_le : f ≤ (D.outNbrs u).card :=
      Finset.card_le_card_of_injOn Prod.snd
        (fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          have hadj := (Finset.mem_filter.mp h1).2.1
          rw [h2] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        (fun p1 hp1 p2 hp2 heq => Prod.ext
          ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq)
    have hsum_eq : ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1) =
        (f : ℝ) * (mv u / dp u) := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    change ((f - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) ≤ (f : ℝ) * (mv u / dp u)
    by_cases hd0 : (D.outNbrs u).card = 0
    · have hf0 : f = 0 := by omega
      simp [hf0]
    · have hdp_pos : 0 < dp u := by dsimp only [dp]; exact_mod_cast Nat.pos_of_ne_zero hd0
      have hrhs_nn : 0 ≤ (f : ℝ) * (mv u / dp u) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hmv_nn _) hdp_pos.le)
      by_cases hsub : f ≤ (D.outNbrs u).card - (D.inNbrs u).card
      · rw [Nat.sub_eq_zero_of_le hsub, Nat.cast_zero]; exact hrhs_nn
      · push Not at hsub
        have hnat_eq : ((f - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) =
            (f : ℝ) - (dp u - mv u) := by
          have ht : (D.outNbrs u).card - (D.inNbrs u).card =
              (D.outNbrs u).card - min (D.outNbrs u).card (D.inNbrs u).card := by omega
          rw [Nat.cast_sub hsub.le, ht, Nat.cast_sub (Nat.min_le_left _ _)]
          simp only [dp, mv, Nat.cast_min]
        have hmul : ((f : ℝ) - (dp u - mv u)) * dp u ≤ (f : ℝ) * mv u := by
          have hfR : (f : ℝ) ≤ dp u := by dsimp only [dp]; exact_mod_cast hf_le
          nlinarith [hmv_le_dp u]
        rw [hnat_eq, show (f : ℝ) * (mv u / dp u) = (f : ℝ) * mv u / dp u by ring, le_div_iff₀ hdp_pos]
        exact hmul
  have hQ_lb : ∀ w : Fin n,
      ((((bHallFQ D W).filter fun p => p.2 = w).card - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) ≤
        ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2) := fun w => by
    let f : ℕ := ((bHallFQ D W).filter fun p => p.2 = w).card
    have hf_le : f ≤ (D.inNbrs w).card :=
      Finset.card_le_card_of_injOn Prod.fst
        (fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          have hadj := (Finset.mem_filter.mp h1).2.1
          rw [h2] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        (fun p1 hp1 p2 hp2 heq => Prod.ext heq
          ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm))
    have hsum_eq : ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2) =
        (f : ℝ) * (mv w / dm w) := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    change ((f - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) ≤ (f : ℝ) * (mv w / dm w)
    by_cases hd0 : (D.inNbrs w).card = 0
    · have hf0 : f = 0 := by omega
      simp [hf0]
    · have hdm_pos : 0 < dm w := by dsimp only [dm]; exact_mod_cast Nat.pos_of_ne_zero hd0
      have hrhs_nn : 0 ≤ (f : ℝ) * (mv w / dm w) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hmv_nn _) hdm_pos.le)
      by_cases hsub : f ≤ (D.inNbrs w).card - (D.outNbrs w).card
      · rw [Nat.sub_eq_zero_of_le hsub, Nat.cast_zero]; exact hrhs_nn
      · push Not at hsub
        have hnat_eq : ((f - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) =
            (f : ℝ) - (dm w - mv w) := by
          have ht : (D.inNbrs w).card - (D.outNbrs w).card =
              (D.inNbrs w).card - min (D.outNbrs w).card (D.inNbrs w).card := by omega
          rw [Nat.cast_sub hsub.le, ht, Nat.cast_sub (Nat.min_le_right _ _)]
          simp only [dm, mv, Nat.cast_min]
        have hmul : ((f : ℝ) - (dm w - mv w)) * dm w ≤ (f : ℝ) * mv w := by
          have hfR : (f : ℝ) ≤ dm w := by dsimp only [dm]; exact_mod_cast hf_le
          nlinarith [hmv_le_dm w]
        rw [hnat_eq, show (f : ℝ) * (mv w / dm w) = (f : ℝ) * mv w / dm w by ring, le_div_iff₀ hdm_pos]
        exact hmul
  -- Assemble the double sum over `W` and cast back to `ℕ`!
  have hpartP : ∑ u : Fin n, ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1) =
      ∑ e ∈ bHallFP D W, (mv e.1 / dp e.1) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by simp
  have hpartQ : ∑ w : Fin n, ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2) =
      ∑ e ∈ bHallFQ D W, (mv e.2 / dm e.2) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by simp
  have hR : ((((∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
          ((D.outNbrs u).card - (D.inNbrs u).card))) +
        (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
          ((D.inNbrs w).card - (D.outNbrs w).card)))) : ℕ) : ℝ) ≤ (W.card : ℝ) := by
    push_cast
    calc _ ≤ (∑ u : Fin n, ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1)) +
             (∑ w : Fin n, ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2)) :=
            add_le_add (Finset.sum_le_sum fun u _ => hP_lb u) (Finset.sum_le_sum fun w _ => hQ_lb w)
      _ = (∑ e ∈ bHallFP D W, ∑ p ∈ W, flowP e p) + (∑ e ∈ bHallFQ D W, ∑ p ∈ W, flowQ e p) := by
            rw [hpartP, hpartQ, Finset.sum_congr rfl hP_out, Finset.sum_congr rfl hQ_out]
      _ = ∑ p ∈ W, ((∑ e ∈ bHallFP D W, flowP e p) + (∑ e ∈ bHallFQ D W, flowQ e p)) := by
            rw [Finset.sum_comm (s := bHallFP D W), Finset.sum_comm (s := bHallFQ D W),
              ← Finset.sum_add_distrib]
      _ ≤ ∑ _p ∈ W, (1 : ℝ) := Finset.sum_le_sum hload_le1
      _ = (W.card : ℝ) := by simp
  exact_mod_cast hR

/-- **Theorem `3A-3(2)` Corollary (Unconditional `M-EQC2` on ALL Finite TT-Free Digraphs):** -/
theorem ttFree_meqc2_unconditional {n : ℕ} (D : OrientedDigraph n) (htt : D.IsTTFree) :
    2 * ∑ v : Fin n, min (D.outNbrs v).card (D.inNbrs v).card ≤ D.twoBallCount :=
  bMHall_implies_meqc2 D (ttFree_bMHall_unconditional D htt)

/-- **Theorem `3A-3(2)` (`|A^2| ≥ |A|` Universally on ALL Finite Eulerian Digraphs):**
    5-line AM–GM fractional matching (no `TTFree` and no `QFree(3)` needed!). -/
theorem eulerian_twoStep_ge_arcs {n : ℕ} (D : OrientedDigraph n) (hEul : D.IsEulerian) :
    arcCount D ≤ (twoStepSet D).card := by
  let d : Fin n → ℝ := fun u => ((D.outNbrs u).card : ℝ)
  have hd_in : ∀ u : Fin n, ((D.inNbrs u).card : ℝ) = d u := fun u => by
    dsimp only [d]; exact_mod_cast (hEul u).symm
  let fP : Fin n × Fin n → Fin n × Fin n → ℝ := fun e p =>
    if p.1 = e.1 ∧ D.adj e.2 p.2 = true then d e.2 / (d e.1 ^ 2 + d e.2 ^ 2) else 0
  let fQ : Fin n × Fin n → Fin n × Fin n → ℝ := fun e p =>
    if p.2 = e.2 ∧ D.adj p.1 e.1 = true then d e.1 / (d e.1 ^ 2 + d e.2 ^ 2) else 0
  have hf_sum : ∀ e ∈ arcSet D, ∑ p ∈ twoStepSet D, (fP e p + fQ e p) = 1 := fun ⟨u, v⟩ he => by
    have huv : D.adj u v = true := (Finset.mem_filter.mp he).2
    have hdu_pos : 0 < d u := by
      dsimp only [d]; exact_mod_cast Finset.card_pos.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    have hdv_pos : 0 < d v := by
      rw [← hd_in v]; exact_mod_cast Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    have hden_pos : 0 < d u ^ 2 + d v ^ 2 := by positivity
    have hsubP : (D.outNbrs v).image (fun w => (u, w)) ⊆ twoStepSet D := fun p hp => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, huv, w, (Finset.mem_filter.mp hw).2, rfl⟩⟩
    have hsubQ : (D.inNbrs u).image (fun x => (x, v)) ⊆ twoStepSet D := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, (Finset.mem_filter.mp hx).2, v, huv, rfl⟩⟩
    rw [Finset.sum_add_distrib]
    have hP : ∑ p ∈ twoStepSet D, fP (u, v) p = d v ^ 2 / (d u ^ 2 + d v ^ 2) := by
      rw [← Finset.sum_subset hsubP (fun p _ hnot => by
        dsimp only [fP]; split_ifs with hc
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩,
            Prod.ext hc.1.symm rfl⟩)
        · rfl)]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      calc ∑ w ∈ D.outNbrs v, fP (u, v) (u, w)
          = ∑ _w ∈ D.outNbrs v, d v / (d u ^ 2 + d v ^ 2) :=
              Finset.sum_congr rfl fun w hw => by simp [fP, (Finset.mem_filter.mp hw).2]
        _ = d v * (d v / (d u ^ 2 + d v ^ 2)) := by simp [d]
        _ = d v ^ 2 / (d u ^ 2 + d v ^ 2) := by ring
    have hQ : ∑ p ∈ twoStepSet D, fQ (u, v) p = d u ^ 2 / (d u ^ 2 + d v ^ 2) := by
      rw [← Finset.sum_subset hsubQ (fun p _ hnot => by
        dsimp only [fQ]; split_ifs with hc
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩,
            Prod.ext rfl hc.1.symm⟩)
        · rfl)]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      calc ∑ x ∈ D.inNbrs u, fQ (u, v) (x, v)
          = ∑ _x ∈ D.inNbrs u, d u / (d u ^ 2 + d v ^ 2) :=
              Finset.sum_congr rfl fun x hx => by simp [fQ, (Finset.mem_filter.mp hx).2]
        _ = d u * (d u / (d u ^ 2 + d v ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hd_in u]
        _ = d u ^ 2 / (d u ^ 2 + d v ^ 2) := by ring
    rw [hP, hQ, ← add_div, add_comm, div_self hden_pos.ne']
  have hload : ∀ p ∈ twoStepSet D, ∑ e ∈ arcSet D, (fP e p + fQ e p) ≤ 1 := fun ⟨u, w⟩ hp => by
    obtain ⟨v0, huv0, y0, hv0y0, hy0w⟩ := (Finset.mem_filter.mp hp).2
    change y0 = w at hy0w; subst y0
    let mid : Finset (Fin n) := D.outNbrs u ∩ D.inNbrs w
    have hv0_mem : v0 ∈ mid := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv0⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0y0⟩⟩
    have hdu_pos : 0 < d u := by
      dsimp only [d]; exact_mod_cast Finset.card_pos.mpr ⟨v0, (Finset.mem_inter.mp hv0_mem).1⟩
    have hdw_pos : 0 < d w := by
      rw [← hd_in w]; exact_mod_cast Finset.card_pos.mpr ⟨v0, (Finset.mem_inter.mp hv0_mem).2⟩
    have hsubP : mid.image (fun v => (u, v)) ⊆ arcSet D := fun e he => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2⟩
    have hsubQ : mid.image (fun v => (v, w)) ⊆ arcSet D := fun e he => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
    rw [Finset.sum_add_distrib]
    have hP : ∑ e ∈ arcSet D, fP e (u, w) = ∑ v ∈ mid, d v / (d u ^ 2 + d v ^ 2) := by
      rw [← Finset.sum_subset hsubP (fun ⟨u', v'⟩ he hnot => by
        have huv' : D.adj u' v' = true := (Finset.mem_filter.mp he).2
        dsimp only [fP]; split_ifs with hc
        · exfalso; obtain ⟨rfl, hvw⟩ := hc
          exact hnot (Finset.mem_image.mpr ⟨v', Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩, rfl⟩)
        · rfl)]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      exact Finset.sum_congr rfl fun v hv => by simp [fP, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2]
    have hQ : ∑ e ∈ arcSet D, fQ e (u, w) = ∑ v ∈ mid, d v / (d v ^ 2 + d w ^ 2) := by
      rw [← Finset.sum_subset hsubQ (fun ⟨v', w'⟩ he hnot => by
        have hvw' : D.adj v' w' = true := (Finset.mem_filter.mp he).2
        dsimp only [fQ]; split_ifs with hc
        · exfalso; obtain ⟨rfl, huv⟩ := hc
          exact hnot (Finset.mem_image.mpr ⟨v', Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw'⟩⟩, rfl⟩)
        · rfl)]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      exact Finset.sum_congr rfl fun v hv => by simp [fQ, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2]
    have hmid_du : (mid.card : ℝ) ≤ d u := by
      dsimp only [d]; exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : mid ⊆ D.outNbrs u)
    have hmid_dw : (mid.card : ℝ) ≤ d w := by
      rw [← hd_in w]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hSP : ∑ v ∈ mid, d v / (d u ^ 2 + d v ^ 2) ≤ 1 / 2 := by
      calc _ ≤ ∑ _v ∈ mid, (1 / (2 * d u)) := Finset.sum_le_sum fun v _ => by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (d u - d v)]
        _ = (mid.card : ℝ) / (2 * d u) := by simp [div_eq_mul_inv]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
    have hSQ : ∑ v ∈ mid, d v / (d v ^ 2 + d w ^ 2) ≤ 1 / 2 := by
      calc _ ≤ ∑ _v ∈ mid, (1 / (2 * d w)) := Finset.sum_le_sum fun v _ => by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (d v - d w)]
        _ = (mid.card : ℝ) / (2 * d w) := by simp [div_eq_mul_inv]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
    rw [hP, hQ]; linarith
  have hR : (arcCount D : ℝ) ≤ ((twoStepSet D).card : ℝ) := by
    calc (arcCount D : ℝ) = ((arcSet D).card : ℝ) := by rw [arcSet_card_eq]
      _ = ∑ e ∈ arcSet D, (1 : ℝ) := by simp
      _ = ∑ e ∈ arcSet D, ∑ p ∈ twoStepSet D, (fP e p + fQ e p) := Finset.sum_congr rfl fun e he => (hf_sum e he).symm
      _ = ∑ p ∈ twoStepSet D, ∑ e ∈ arcSet D, (fP e p + fQ e p) := Finset.sum_comm
      _ ≤ ∑ _p ∈ twoStepSet D, (1 : ℝ) := Finset.sum_le_sum hload
      _ = ((twoStepSet D).card : ℝ) := by simp
  exact_mod_cast hR

/-- **Helper:** Eulerian cut equality `e(T, Tᶜ) = e(Tᶜ, T)` and oriented pair bound `2 e(S, S) ≤ |S|(|S|-1)`. -/
private lemma bHall_eulerian_cut_eq {n : ℕ} (D : OrientedDigraph n) (hEul : D.IsEulerian)
    (T : Finset (Fin n)) :
    ∑ a ∈ T, ∑ b ∈ Tᶜ, (if D.adj a b = true then 1 else 0) =
      ∑ b ∈ Tᶜ, ∑ a ∈ T, (if D.adj b a = true then 1 else 0) := by
  have hdeg : ∑ a ∈ T, (D.outNbrs a).card = ∑ a ∈ T, (D.inNbrs a).card :=
    Finset.sum_congr rfl fun a _ => hEul a
  have ho : ∑ a ∈ T, (D.outNbrs a).card =
      (∑ a ∈ T, ∑ b ∈ T, if D.adj a b = true then 1 else 0) +
      ∑ a ∈ T, ∑ b ∈ Tᶜ, if D.adj a b = true then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [OrientedDigraph.outNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl T]
  have hi : ∑ a ∈ T, (D.inNbrs a).card =
      (∑ a ∈ T, ∑ b ∈ T, if D.adj b a = true then 1 else 0) +
      ∑ a ∈ T, ∑ b ∈ Tᶜ, if D.adj b a = true then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [OrientedDigraph.inNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl T]
  have hTT : ∑ a ∈ T, ∑ b ∈ T, (if D.adj a b = true then 1 else 0) =
      ∑ a ∈ T, ∑ b ∈ T, (if D.adj b a = true then 1 else 0) := Finset.sum_comm
  have hTC : ∑ a ∈ T, ∑ b ∈ Tᶜ, (if D.adj b a = true then 1 else 0) =
      ∑ b ∈ Tᶜ, ∑ a ∈ T, (if D.adj b a = true then 1 else 0) := Finset.sum_comm
  omega

private lemma bHall_oriented_internal_bound {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    2 * (∑ a ∈ S, ∑ b ∈ S, if D.adj a b = true then 1 else 0) ≤ S.card * (S.card - 1) := by
  have hswap : ∑ a ∈ S, ∑ b ∈ S, (if D.adj a b = true then 1 else 0) =
      ∑ a ∈ S, ∑ b ∈ S, (if D.adj b a = true then 1 else 0) := Finset.sum_comm
  have hle : (∑ a ∈ S, ∑ b ∈ S, if D.adj a b = true then 1 else 0) +
      (∑ a ∈ S, ∑ b ∈ S, if D.adj b a = true then 1 else 0) ≤
      ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hab : a = b
    · subst hab; simp [D.irrefl]
    · by_cases h1 : D.adj a b = true
      · simp [hab, h1, D.antisymm a b h1]
      · by_cases h2 : D.adj b a = true <;> simp [hab, h1, h2]
  have hRHS : ∑ a ∈ S, ∑ b ∈ S, (if a ≠ b then 1 else 0) = S.card * (S.card - 1) := by
    have hpt : ∀ a ∈ S, ∑ b ∈ S, (if a ≠ b then 1 else 0) = S.card - 1 := fun a ha => by
      rw [← Finset.card_filter]
      have heq : S.filter (fun b => a ≠ b) = S.erase a := by ext b; simp [ne_comm, and_comm]
      rw [heq, Finset.card_erase_of_mem ha]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  omega

/-- **Theorem `3A-3(3)` (10-Line Universal Rectangle `($\mathcal{B}$-HALL)` Theorem):**
    For every finite Eulerian oriented digraph `D` and every rectangle `W = (S × T) \ Δ`,
    `|F_P(W)| + |F_Q(W)| ≤ |W|`. -/
theorem eulerian_rectangle_bHall {n : ℕ} (D : OrientedDigraph n) (hEul : D.IsEulerian)
    (S T : Finset (Fin n)) :
    let W := (S ×ˢ T).filter fun p => p.1 ≠ p.2
    (bHallFP D W).card + (bHallFQ D W).card ≤ W.card := by
  have hmain : ∀ (G : OrientedDigraph n), G.IsEulerian → ∀ (A B : Finset (Fin n)), A.card ≤ B.card →
      let W := (A ×ˢ B).filter fun p => p.1 ≠ p.2
      (bHallFP G W).card + (bHallFQ G W).card ≤ W.card := by
    intro G hGE A B hAB W
    have hW_card : W.card + (A ∩ B).card = A.card * B.card := by
      have hdiag : ((A ×ˢ B).filter fun p => p.1 = p.2).card = (A ∩ B).card :=
        Finset.card_bij (fun p _ => p.1)
          (fun p hp => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp h1
            exact Finset.mem_inter.mpr ⟨hp1, h2 ▸ hp2⟩)
          (fun p1 hp1 p2 hp2 heq => Prod.ext heq
            (((Finset.mem_filter.mp hp1).2.symm.trans heq).trans (Finset.mem_filter.mp hp2).2))
          (fun x hx => ⟨(x, x), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr (Finset.mem_inter.mp hx), rfl⟩, rfl⟩)
      have htot := Finset.card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => p.1 ≠ p.2)
      simp only [not_not, Finset.card_product] at htot
      rw [hdiag] at htot
      exact htot
    let Sint : Finset (Fin n) := A.filter fun v => G.inNbrs v ⊆ A
    let Tint : Finset (Fin n) := B.filter fun v => G.outNbrs v ⊆ B
    let ed : Finset (Fin n) → Finset (Fin n) → ℕ :=
      fun X Y => ∑ x ∈ X, ∑ y ∈ Y, if G.adj x y = true then 1 else 0
    have hFP_le : (bHallFP G W).card ≤ ed A Tint := by
      have hsub : bHallFP G W ⊆ (A ×ˢ Tint).filter fun p => G.adj p.1 p.2 = true := fun ⟨u, v⟩ hp => by
        obtain ⟨huv, hpW, hO⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨huA, hvB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpW).1
        have hvT : v ∈ Tint := Finset.mem_filter.mpr ⟨hvB, fun w hw =>
          (Finset.mem_product.mp (Finset.mem_filter.mp (hO w hw)).1).2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvT⟩, huv⟩
      calc (bHallFP G W).card ≤ ((A ×ˢ Tint).filter fun p => G.adj p.1 p.2 = true).card := Finset.card_le_card hsub
        _ = ed A Tint := by rw [Finset.card_filter, Finset.sum_product]
    have hFQ_le : (bHallFQ G W).card ≤ ed Sint B := by
      have hsub : bHallFQ G W ⊆ (Sint ×ˢ B).filter fun p => G.adj p.1 p.2 = true := fun ⟨v, w⟩ hp => by
        obtain ⟨hvw, hpW, hI⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨hvA, hwB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpW).1
        have hvS : v ∈ Sint := Finset.mem_filter.mpr ⟨hvA, fun u hu =>
          (Finset.mem_product.mp (Finset.mem_filter.mp (hI u hu)).1).1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvS, hwB⟩, hvw⟩
      calc (bHallFQ G W).card ≤ ((Sint ×ˢ B).filter fun p => G.adj p.1 p.2 = true).card := Finset.card_le_card hsub
        _ = ed Sint B := by rw [Finset.card_filter, Finset.sum_product]
    have hQ_bound : 2 * ed Sint B ≤ A.card * (A.card - 1) := by
      have h1 : ed Sint B ≤ ed Sint Finset.univ :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset (Finset.subset_univ B)
      have h2 : ed Sint Finset.univ = ed Finset.univ Sint := by
        calc ed Sint Finset.univ = ∑ x ∈ Sint, (G.outNbrs x).card :=
                Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
          _ = ∑ x ∈ Sint, (G.inNbrs x).card := Finset.sum_congr rfl fun x _ => hGE x
          _ = ∑ x ∈ Sint, ∑ y : Fin n, if G.adj y x = true then 1 else 0 :=
                Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
          _ = ed Finset.univ Sint := Finset.sum_comm
      have h3 : ed Finset.univ Sint = ed A Sint := by
        rw [show ed Finset.univ Sint = ∑ y : Fin n, ∑ x ∈ Sint, if G.adj y x = true then 1 else 0 from rfl,
            show ed A Sint = ∑ y ∈ A, ∑ x ∈ Sint, if G.adj y x = true then 1 else 0 from rfl]
        symm; refine Finset.sum_subset (Finset.subset_univ A) fun y _ hyA =>
          Finset.sum_eq_zero fun x hx => by
            have hf : G.adj y x = false := Bool.eq_false_iff.mpr fun hyx =>
              hyA ((Finset.mem_filter.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩))
            simp [hf]
      have h4 : ed A Sint ≤ ed A A :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h5 : 2 * ed A A ≤ A.card * (A.card - 1) := bHall_oriented_internal_bound G A
      omega
    -- Decompose `ed A Tint = ed (A \ Tint) Tint + ed (C ∩ Tint) Tint`.
    let C : Finset (Fin n) := A ∩ B
    let CB : Finset (Fin n) := C ∩ Tint
    let YB : Finset (Fin n) := Tint \ C
    have hCB_eq : A ∩ Tint = CB := by
      ext x; simp only [CB, C, Finset.mem_inter]
      exact ⟨fun ⟨hA, hT⟩ => ⟨⟨hA, (Finset.mem_filter.mp hT).1⟩, hT⟩, fun ⟨⟨hA, _⟩, hT⟩ => ⟨hA, hT⟩⟩
    have hP_split : ed A Tint = ed (A \ Tint) Tint + ed CB Tint := by
      have hu : (A \ Tint) ∪ CB = A := by rw [← hCB_eq]; exact Finset.sdiff_union_inter A Tint
      have hd : Disjoint (A \ Tint) CB := by rw [← hCB_eq]; exact Finset.disjoint_sdiff_inter A Tint
      show ∑ x ∈ A, ∑ y ∈ Tint, (if G.adj x y = true then 1 else 0) =
        (∑ x ∈ A \ Tint, ∑ y ∈ Tint, if G.adj x y = true then 1 else 0) +
        ∑ x ∈ CB, ∑ y ∈ Tint, if G.adj x y = true then 1 else 0
      conv_lhs => rw [← hu]
      rw [Finset.sum_union hd]
    have hCB_split : ed CB Tint = ed CB CB + ed CB YB := by
      have hu : CB ∪ YB = Tint := by
        ext x; simp only [CB, YB, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hd : Disjoint CB YB := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      dsimp only [ed]; rw [← hu]
      exact (Finset.sum_congr rfl fun x _ => Finset.sum_union hd).trans Finset.sum_add_distrib
    have hed_le_mul : ∀ X Y : Finset (Fin n), ed X Y ≤ X.card * Y.card := fun X Y =>
      calc ed X Y ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum fun _ _ =>
              calc ∑ y ∈ Y, (if G.adj _ y = true then (1 : ℕ) else 0)
                  ≤ ∑ _y ∈ Y, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
                _ = Y.card := by simp
        _ = X.card * Y.card := by simp
    have hCB_card : CB.card + YB.card = Tint.card := by
      have hu : CB ∪ YB = Tint := by
        ext x; simp only [CB, YB, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hd : Disjoint CB YB := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hAT_card : (A \ Tint).card + CB.card = A.card := by
      rw [← hCB_eq]; exact Finset.card_sdiff_add_card_inter A Tint
    have hbr1 : ed (A \ Tint) Tint ≤ (A \ Tint).card * Tint.card := hed_le_mul _ _
    have hbr2 : ed (A \ Tint) Tint ≤ Tint.card * (B.card - Tint.card) := by
      have hsub : A \ Tint ⊆ Tintᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      have h1 : ed (A \ Tint) Tint ≤ ed Tintᶜ Tint := Finset.sum_le_sum_of_subset hsub
      have h2 : ed Tintᶜ Tint = ed Tint Tintᶜ := (bHall_eulerian_cut_eq G hGE Tint).symm
      have h3 : ed Tint Tintᶜ = ed Tint (B \ Tint) := by
        have hs : B \ Tint ⊆ Tintᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        symm; refine Finset.sum_congr rfl fun x hx =>
          Finset.sum_subset hs fun y hy hnot => by
            have hyB : y ∉ B := fun hB => hnot (Finset.mem_sdiff.mpr ⟨hB, Finset.mem_compl.mp hy⟩)
            have hf : G.adj x y = false := Bool.eq_false_iff.mpr fun hxy =>
              hyB ((Finset.mem_filter.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
            simp [hf]
      have h4 := hed_le_mul Tint (B \ Tint)
      have h5 : (B \ Tint).card = B.card - Tint.card := by
        have hsubT : Tint ⊆ B := Finset.filter_subset _ B
        exact Finset.card_sdiff_of_subset hsubT
      calc ed (A \ Tint) Tint ≤ ed Tintᶜ Tint := h1
        _ = ed Tint Tintᶜ := h2
        _ = ed Tint (B \ Tint) := h3
        _ ≤ Tint.card * (B \ Tint).card := h4
        _ = Tint.card * (B.card - Tint.card) := by rw [h5]
    -- Finish in `ℤ` by multiplying by `4`!
    let a : ℤ := (A.card : ℤ)
    let b : ℤ := (B.card : ℤ)
    let c : ℤ := (C.card : ℤ)
    let b0 : ℤ := (Tint.card : ℤ)
    let bc : ℤ := (CB.card : ℤ)
    have hc_le_a : c ≤ a := Int.ofNat_le.mpr (Finset.card_le_card (Finset.inter_subset_left : C ⊆ A))
    have hbc_le_c : bc ≤ c := Int.ofNat_le.mpr (Finset.card_le_card (Finset.inter_subset_left : CB ⊆ C))
    have hbc_le_b0 : bc ≤ b0 := Int.ofNat_le.mpr (Finset.card_le_card (Finset.inter_subset_right : CB ⊆ Tint))
    have hb0_le_b : b0 ≤ b := Int.ofNat_le.mpr (Finset.card_le_card (Finset.filter_subset _ B))
    have habZ : a ≤ b := Int.ofNat_le.mpr hAB
    have ha_nn : 0 ≤ a := Int.natCast_nonneg _
    have hbc_nn : 0 ≤ bc := Int.natCast_nonneg _
    have hb0_nn : 0 ≤ b0 := Int.natCast_nonneg _
    let u : ℤ := a - c
    let v : ℤ := c - bc
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have hv_nn0 : 0 ≤ v := by dsimp [v]; linarith
    have hQ_Z : 2 * (ed Sint B : ℤ) ≤ a * (a - 1) := by
      by_cases ha0 : A.card = 0
      · have hSe : Sint = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp
          ((Finset.card_le_card (Finset.filter_subset _ A)).trans_eq ha0))
        simp [ha0, hSe, ed, a]
      · have hsub1 : ((A.card - 1 : ℕ) : ℤ) = a - 1 := by
          dsimp [a]; rw [Nat.cast_sub (Nat.pos_of_ne_zero ha0)]; simp
        rw [← hsub1]; dsimp only [a]
        exact_mod_cast hQ_bound
    have hCB_Z : 2 * (ed CB Tint : ℤ) ≤ 2 * bc * b0 - bc * (bc + 1) := by
      have h1Z : 2 * (ed CB CB : ℤ) ≤ bc * (bc - 1) := by
        by_cases h0 : CB.card = 0
        · have hCBe : CB = ∅ := Finset.card_eq_zero.mp h0
          simp [hCBe, ed, bc]
        · have hsub1 : ((CB.card - 1 : ℕ) : ℤ) = bc - 1 := by
            dsimp [bc]; rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; simp
          rw [← hsub1]; dsimp only [bc]
          exact_mod_cast bHall_oriented_internal_bound G CB
      have h2Z : (ed CB YB : ℤ) ≤ bc * (b0 - bc) := by
        have hby : (YB.card : ℤ) = b0 - bc := by
          have : (CB.card : ℤ) + (YB.card : ℤ) = (Tint.card : ℤ) := by exact_mod_cast hCB_card
          dsimp [b0, bc]; linarith
        rw [← hby]; dsimp only [bc]; exact_mod_cast hed_le_mul CB YB
      have hspZ : (ed CB Tint : ℤ) = (ed CB CB : ℤ) + (ed CB YB : ℤ) := by exact_mod_cast hCB_split
      nlinarith only [h1Z, h2Z, hspZ]
    have hbr1_Z : (ed (A \ Tint) Tint : ℤ) ≤ (a - bc) * b0 := by
      have hsub : ((A \ Tint).card : ℤ) = a - bc := by
        have : ((A \ Tint).card : ℤ) + (CB.card : ℤ) = (A.card : ℤ) := by exact_mod_cast hAT_card
        dsimp [a, bc]; linarith
      rw [← hsub]; dsimp only [b0]; exact_mod_cast hbr1
    have hbr2_Z : (ed (A \ Tint) Tint : ℤ) ≤ b0 * (b - b0) := by
      have hsub : ((B.card - Tint.card : ℕ) : ℤ) = b - b0 := by
        dsimp [b, b0]; rw [Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ B))]
      rw [← hsub]; dsimp only [b0]; exact_mod_cast hbr2
    have hP_Z : (ed A Tint : ℤ) = (ed (A \ Tint) Tint : ℤ) + (ed CB Tint : ℤ) := by exact_mod_cast hP_split
    have hW_Z : (W.card : ℤ) = a * b - c := by
      have : (W.card : ℤ) + (C.card : ℤ) = (A.card : ℤ) * (B.card : ℤ) := by exact_mod_cast hW_card
      dsimp [a, b, c]; linarith
    have hLHS_Z : ((bHallFP G W).card : ℤ) + ((bHallFQ G W).card : ℤ) ≤ (ed A Tint : ℤ) + (ed Sint B : ℤ) := by
      exact_mod_cast add_le_add hFP_le hFQ_le
    have hv_nn : 0 ≤ v * (v - 1) := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hv1 : 1 ≤ v := by omega
        exact mul_nonneg hv_nn0 (by linarith)
    have hgoal_4 : 4 * ((ed A Tint : ℤ) + (ed Sint B : ℤ)) ≤ 4 * (a * b - c) + 1 := by
      by_cases hcase : b0 ≤ b - a + bc
      · have h1 : 4 * ((ed A Tint : ℤ) + (ed Sint B : ℤ)) ≤
            2 * a * (a - 1) + 4 * a * b0 - 2 * bc * (bc + 1) := by
          linarith only [hP_Z, hQ_Z, hCB_Z, hbr1_Z]
        have h2 : 4 * a * b0 ≤ 4 * a * (b - a + bc) := by
          nlinarith only [ha_nn, hcase]
        have hgap : 2 * a * (a - 1) + 4 * a * (b - a + bc) - 2 * bc * (bc + 1) ≤ 4 * (a * b - c) := by
          have huv_id : 4 * (a * b - c) - (2 * a * (a - 1) + 4 * a * (b - a + bc) - 2 * bc * (bc + 1)) =
              2 * u ^ 2 + 4 * u * v + 2 * v * (v - 1) + 2 * u := by
            dsimp [u, v]; ring
          nlinarith only [huv_id, sq_nonneg u, mul_nonneg hu_nn hv_nn0, hv_nn, hu_nn]
        linarith only [h1, h2, hgap]
      · push Not at hcase
        have h1 : 4 * ((ed A Tint : ℤ) + (ed Sint B : ℤ)) ≤
            2 * a * (a - 1) + 4 * b0 * (b + bc - b0) - 2 * bc * (bc + 1) := by
          linarith only [hP_Z, hQ_Z, hCB_Z, hbr2_Z]
        by_cases hsub : 2 * a ≤ b + bc
        · have h2 : b0 * (b + bc - b0) ≤ a * (b - a + bc) := by
            have hprod : 0 ≤ (b0 - a) * (b0 - (b - a + bc)) :=
              mul_nonneg (by linarith only [hcase, hsub]) (by linarith only [hcase])
            nlinarith only [hprod]
          have hgap : 2 * a * (a - 1) + 4 * a * (b - a + bc) - 2 * bc * (bc + 1) ≤ 4 * (a * b - c) := by
            have huv_id : 4 * (a * b - c) - (2 * a * (a - 1) + 4 * a * (b - a + bc) - 2 * bc * (bc + 1)) =
                2 * u ^ 2 + 4 * u * v + 2 * v * (v - 1) + 2 * u := by
              dsimp [u, v]; ring
            nlinarith only [huv_id, sq_nonneg u, mul_nonneg hu_nn hv_nn0, hv_nn, hu_nn]
          linarith only [h1, h2, hgap]
        · push Not at hsub
          have h2 : 4 * b0 * (b + bc - b0) ≤ (b + bc) ^ 2 := by
            nlinarith only [sq_nonneg (2 * b0 - b - bc)]
          have h3 : (2 * a - b - bc) ^ 2 ≤ (a - bc) ^ 2 := by
            nlinarith only [habZ, hsub]
          have hgap : 2 * a * (a - 1) + (b + bc) ^ 2 - 2 * bc * (bc + 1) ≤ 4 * (a * b - c) + 1 := by
            have huv_id : 4 * (a * b - c) + 1 - (2 * a * (a - 1) + (b + bc) ^ 2 - 2 * bc * (bc + 1)) =
                ((a - bc) ^ 2 - (2 * a - b - bc) ^ 2) + (u ^ 2 + 2 * u * v + 2 * u + (v - 1) ^ 2) := by
              dsimp [u, v]; ring
            nlinarith only [huv_id, h3, sq_nonneg u, mul_nonneg hu_nn hv_nn0, hu_nn, sq_nonneg (v - 1)]
          linarith only [h1, h2, hgap]
    have hgoal_Z : ((bHallFP G W).card : ℤ) + ((bHallFQ G W).card : ℤ) ≤ (W.card : ℤ) := by omega
    exact_mod_cast hgoal_Z
  by_cases hST : S.card ≤ T.card
  · exact hmain D hEul S T hST
  · have hTS : T.card ≤ S.card := by omega
    let W := (S ×ˢ T).filter fun p => p.1 ≠ p.2
    let Wrev : Finset (Fin n × Fin n) := (T ×ˢ S).filter fun p => p.1 ≠ p.2
    have h : (bHallFP D.rev Wrev).card + (bHallFQ D.rev Wrev).card ≤ Wrev.card :=
      hmain D.rev (D.rev_isEulerian hEul) T S hTS
    have hW_eq : Wrev.card = W.card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩)
        (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        (fun p hp => ⟨(p.2, p.1), by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩, rfl⟩)
    have hP_eq : (bHallFP D.rev Wrev).card = (bHallFQ D W).card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun ⟨u, v⟩ hp => by
          obtain ⟨huv, hpW, hO⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_, fun w hw => ?_⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hpW
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩
          · have hmem := hO w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩)
        (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        (fun ⟨v, w⟩ hp => ⟨(w, v), by
          obtain ⟨hvw, hpW, hI⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, ?_, fun u hu => ?_⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hpW
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩
          · have hmem := hI u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩, rfl⟩)
    have hQ_eq : (bHallFQ D.rev Wrev).card = (bHallFP D W).card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun ⟨v, w⟩ hp => by
          obtain ⟨hvw, hpW, hI⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, ?_, fun u hu => ?_⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hpW
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩
          · have hmem := hI u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩)
        (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        (fun ⟨u, v⟩ hp => ⟨(v, u), by
          obtain ⟨huv, hpW, hO⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_, fun w hw => ?_⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hpW
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩
          · have hmem := hO w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp h1).symm, h2.symm⟩, rfl⟩)
    dsimp only
    rw [hP_eq, hQ_eq, hW_eq] at h
    linarith

/-! ### Part 2 — All-Rank Strict Two-Sided Transcendence (`Carbon Lemma D2`) -/

/-- **`Carbon Lemma D2` (8-Line All-Rank Strict Two-Sided Transcendence Lemma):**
    On ANY finite Eulerian oriented (`QFree(2)`) digraph `G`, over ANY field `L` of ANY
    characteristic, if `X` has matching rank and `Z` satisfies `supp(X Z) ⊆ A(G)` together with
    the `Y`-constant double-domination consequence `B_i ⊆ O_i ∧ ∀ v ∈ B_i, O_v ⊆ O_i`, then `Z = 0`! -/
theorem carbon_lemma_D2 {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (X Z : Matrix (Fin n) (Fin n) L)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hX : HasMatchingRank G X)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hYconst : ∀ i j : Fin n, Z i j ≠ 0 →
      G.adj i j = true ∧ ∀ w : Fin n, G.adj j w = true → G.adj i w = true) :
    Z = 0 := by
  by_contra hZ
  obtain ⟨i0, j0, hZ0⟩ : ∃ i j : Fin n, Z i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (Matrix.ext hall)
  let z : Fin n → L := fun i => Z i j0
  let Aj : Finset (Fin n) := vecSupp z
  have hAj_ne : 0 < Aj.card := Finset.card_pos.mpr ⟨i0, mem_vecSupp.mpr hZ0⟩
  have hAj_sub_I : Aj ⊆ G.inNbrs j0 := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hYconst i j0 ((mem_vecSupp (v := z)).mp hi)).1⟩
  -- For every `i ∈ Aj`, `insert j0 (O_{j0}) ⊆ O_i \ Aj` (by looplessness & antisymmetry!).
  have hdisj_Aj : Disjoint (insert j0 (G.outNbrs j0)) Aj := Finset.disjoint_left.mpr fun w hw hAj => by
    have hwj0 : G.adj w j0 = true := (Finset.mem_filter.mp (hAj_sub_I hAj)).2
    rcases Finset.mem_insert.mp hw with rfl | hO
    · rw [G.irrefl] at hwj0; cases hwj0
    · have hj0w := (Finset.mem_filter.mp hO).2
      rw [G.antisymm w j0 hwj0] at hj0w; cases hj0w
  have hcut_lo : Aj.card * ((G.outNbrs j0).card + 1) ≤
      ∑ i ∈ Aj, ∑ w ∈ Ajᶜ, (if G.adj i w = true then 1 else 0) := by
    have hj0_not : j0 ∉ G.outNbrs j0 := fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [G.irrefl] at this; cases this
    calc Aj.card * ((G.outNbrs j0).card + 1)
        = ∑ _i ∈ Aj, (insert j0 (G.outNbrs j0)).card := by
            rw [Finset.card_insert_of_notMem hj0_not, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Aj, ∑ w ∈ Ajᶜ, (if G.adj i w = true then 1 else 0) :=
            Finset.sum_le_sum fun i hi => by
              rw [← Finset.card_filter]
              refine Finset.card_le_card fun w hw => ?_
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj_Aj hw), ?_⟩
              rcases Finset.mem_insert.mp hw with hw_eq | hO
              · rw [hw_eq]; exact (hYconst i j0 ((mem_vecSupp (v := z)).mp hi)).1
              · exact (hYconst i j0 ((mem_vecSupp (v := z)).mp hi)).2 w (Finset.mem_filter.mp hO).2
  have hcut_up : ∑ i ∈ Aj, ∑ w ∈ Ajᶜ, (if G.adj i w = true then 1 else 0) ≤
      Aj.card * (G.extInBdry Aj).card := by
    rw [bHall_eulerian_cut_eq G hEul Aj]
    calc ∑ w ∈ Ajᶜ, ∑ i ∈ Aj, (if G.adj w i = true then 1 else 0)
        = ∑ w ∈ G.extInBdry Aj, ∑ i ∈ Aj, (if G.adj w i = true then 1 else 0) := by
            symm; refine Finset.sum_subset (fun w hw => Finset.mem_compl.mpr (Finset.mem_filter.mp hw).2.1)
              fun w hw hnot => Finset.sum_eq_zero fun i hi => by
                have hf : G.adj w i = false := Bool.eq_false_iff.mpr fun hwi =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hw, i, hi, hwi⟩)
                simp [hf]
      _ ≤ ∑ _w ∈ G.extInBdry Aj, Aj.card :=
            Finset.sum_le_sum fun w _ =>
              calc ∑ i ∈ Aj, (if G.adj w i = true then (1 : ℕ) else 0)
                  ≤ ∑ _i ∈ Aj, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
                _ = Aj.card := by simp
      _ = Aj.card * (G.extInBdry Aj).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbdry_ge : (G.outNbrs j0).card + 1 ≤ (G.extInBdry Aj).card :=
    Nat.le_of_mul_le_mul_left (hcut_lo.trans hcut_up) hAj_ne
  have hz_ne : z ≠ 0 := fun h0 => hZ0 (congrFun h0 i0)
  have hkh : (G.extInBdry Aj).card + 1 ≤ (vecSupp (X.mulVec z)).card :=
    konig_hall_full_support_cut_lower_bound G X hXsupp hX z hz_ne
  have hR_sub : vecSupp (X.mulVec z) ⊆ G.inNbrs j0 := fun i hi => by
    have hmul : (X.mulVec z) i = (X * Z) i j0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, z]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    exact (mem_vecSupp.mp hi) (by rw [hmul]; exact hXZsupp i j0 (Bool.eq_false_iff.mpr hnot))
  have hR_le : (vecSupp (X.mulVec z)).card ≤ (G.inNbrs j0).card := Finset.card_le_card hR_sub
  have heul_j := hEul j0
  omega

/-- Helper: extract double-domination from `supp(Z * Y) ⊆ A` when `Z` has entries in `K`
    independent of the generic `Y = genericMat G K diagY` indeterminates! -/
private lemma double_dom_of_const_ZY {n : ℕ} {K : Type*} [Field K]
    (G : OrientedDigraph n) (diagY : Bool) (Z : Matrix (Fin n) (Fin n) K)
    (hZYsupp : ∀ i w : Fin n, G.adj i w = false →
      ((Z.map (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K)) * genericMat G K diagY) i w = 0) :
    ∀ i j : Fin n, Z i j ≠ 0 →
      G.adj i j = true ∧ ∀ w : Fin n, G.adj j w = true → G.adj i w = true := by
  intro i j hZij
  have hcoeff_eq : ∀ w : Fin n, G.adj i w = false →
      Z i w = 0 ∧ ∀ v : Fin n, G.adj v w = true → Z i v = 0 := fun w hnw => by
    have h0 := hZYsupp i w hnw
    rw [Matrix.mul_apply] at h0
    constructor
    · -- Coefficient of `0` (if `diagY = false`) or `single (w, w) 1` (if `diagY = true`).
      cases diagY
      · have hc := congrArg (fun p : MvPolynomial (Fin n × Fin n) K => p.coeff 0) h0
        rw [MvPolynomial.coeff_sum] at hc
        change ∑ v : Fin n, (MvPolynomial.C (Z i v) * genericMat G K false v w).coeff 0 = 0 at hc
        have hsum : ∑ v : Fin n, (MvPolynomial.C (Z i v) * genericMat G K false v w).coeff 0 = Z i w := by
          rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
          · simp [genericMat]
          · intro v _ hne
            dsimp only [genericMat, Matrix.of_apply]
            rw [ite_eq_right hne]
            split_ifs
            · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
              simp
            · simp
        rw [hsum] at hc; exact hc
      · have hc := congrArg (fun p : MvPolynomial (Fin n × Fin n) K => p.coeff (Finsupp.single (w, w) 1)) h0
        rw [MvPolynomial.coeff_sum] at hc
        change ∑ v : Fin n, (MvPolynomial.C (Z i v) * genericMat G K true v w).coeff
            (Finsupp.single (w, w) 1) = 0 at hc
        have hsum : ∑ v : Fin n, (MvPolynomial.C (Z i v) * genericMat G K true v w).coeff
            (Finsupp.single (w, w) 1) = Z i w := by
          rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
          · simp [genericMat, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
          · intro v _ hne
            dsimp only [genericMat, Matrix.of_apply]
            rw [ite_eq_right hne]
            split_ifs
            · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
              have hne_p : (v, w) ≠ (w, w) := fun h => hne (congrArg Prod.fst h)
              simp [Finsupp.single_eq_single_iff, hne_p]
            · simp
        rw [hsum] at hc; exact hc
    · intro v hvw
      have hne : v ≠ w := fun heq => by subst heq; rw [G.irrefl] at hvw; cases hvw
      have hc := congrArg (fun p : MvPolynomial (Fin n × Fin n) K => p.coeff (Finsupp.single (v, w) 1)) h0
      rw [MvPolynomial.coeff_sum] at hc
      change ∑ x : Fin n, (MvPolynomial.C (Z i x) * genericMat G K diagY x w).coeff
          (Finsupp.single (v, w) 1) = 0 at hc
      have hsum : ∑ x : Fin n, (MvPolynomial.C (Z i x) * genericMat G K diagY x w).coeff
          (Finsupp.single (v, w) 1) = Z i v := by
        rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
        · simp [genericMat, hne, hvw, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
        · intro x _ hxv
          dsimp only [genericMat, Matrix.of_apply]
          by_cases hxw : x = w
          · subst hxw; simp only [↓reduceIte]
            cases diagY
            · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, MvPolynomial.coeff_C]
              have hne0 : Finsupp.single (v, x) (1 : ℕ) ≠ 0 := by
                rw [Finsupp.single_ne_zero]; exact one_ne_zero
              rw [ite_eq_right hne0.symm]
            · simp only [↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
              have hne_p : (x, x) ≠ (v, x) := fun h => hxv (congrArg Prod.fst h)
              simp [Finsupp.single_eq_single_iff, hne_p]
          · rw [ite_eq_right hxw]
            split_ifs
            · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
              have hne_p : (x, w) ≠ (v, w) := fun h => hxv (congrArg Prod.fst h)
              simp [Finsupp.single_eq_single_iff, hne_p]
            · simp
      rw [hsum] at hc; exact hc
  constructor
  · by_contra hnot
    exact hZij (hcoeff_eq j (Bool.eq_false_iff.mpr hnot)).1
  · intro w hjw
    by_contra hnot
    exact hZij ((hcoeff_eq w (Bool.eq_false_iff.mpr hnot)).2 j hjw)

/-- **`Carbon Lemma D2` (Polynomial Form — No `Y`-Independent Sylvester Kernel):**
    If `Z` has entries in a field `K` (e.g. `K = Frac(𝕜[X])`) and `Y = genericMat G K diagY`
    has fresh arc indeterminates, then `supp(X Z) ⊆ A ∧ supp(Z Y) ⊆ A ⇒ Z = 0`! -/
theorem carbon_lemma_D2_poly {n : ℕ} {K : Type*} [Field K]
    (G : OrientedDigraph n) (hEul : G.IsEulerian) (diagY : Bool)
    (X Z : Matrix (Fin n) (Fin n) K)
    (hXsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → X i j = 0)
    (hX : HasMatchingRank G X)
    (hXZsupp : ∀ i j : Fin n, G.adj i j = false → (X * Z) i j = 0)
    (hZYsupp : ∀ i w : Fin n, G.adj i w = false →
      ((Z.map (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K)) * genericMat G K diagY) i w = 0) :
    Z = 0 :=
  carbon_lemma_D2 G hEul X Z hXsupp hX hXZsupp (double_dom_of_const_ZY G diagY Z hZYsupp)

/-- Symmetric left-hand version of `Carbon Lemma D2`: no `X`-independent Sylvester kernel. -/
theorem carbon_lemma_D2_left_poly {n : ℕ} {K : Type*} [Field K]
    (G : OrientedDigraph n) (hEul : G.IsEulerian) (diagX : Bool)
    (Y Z : Matrix (Fin n) (Fin n) K)
    (hYsupp : ∀ i j : Fin n, i ≠ j → G.adj i j = false → Y i j = 0)
    (hY : HasMatchingRank G.rev Y.transpose)
    (hZYsupp : ∀ i j : Fin n, G.adj i j = false → (Z * Y) i j = 0)
    (hXZsupp : ∀ u j : Fin n, G.adj u j = false →
      ((genericMat G.rev K diagX).transpose *
        (Z.map (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K))) u j = 0) :
    Z = 0 := by
  have hZt : Z.transpose = 0 := by
    refine carbon_lemma_D2_poly G.rev (G.rev_isEulerian hEul) diagX Y.transpose Z.transpose
      (fun i j hne hG => hYsupp j i hne.symm hG) hY
      (fun i j hG => by rw [← Matrix.transpose_mul]; exact hZYsupp j i hG)
      (fun i w hG => ?_)
    have h := hXZsupp w i hG
    rw [← Matrix.transpose_transpose (Z.map MvPolynomial.C), ← Matrix.transpose_mul] at h
    simpa [Matrix.transpose_map] using h
  exact Matrix.ext fun i j => congrFun (congrFun hZt j) i

/-! ### Part 3 — Single-Scalar Detuning TT-Free All-Rank Closure (`Thm 3A-2`) -/

/-- **Theorem `3A-2(1)` (Exact Single-Scalar Detuning Identity):**
    `P (I + t B) + (I + B) Q = 0 ↔ (I + B) (P + Q) = B P - t P B`. -/
theorem single_scalar_detuning_identity {n : ℕ} {L : Type*} [CommRing L]
    (B P Q : Matrix (Fin n) (Fin n) L) (t : L) :
    P * (1 + t • B) + (1 + B) * Q = 0 ↔ (1 + B) * (P + Q) = B * P - t • (P * B) := by
  have heq : P * (1 + t • B) + (1 + B) * Q = (1 + B) * (P + Q) - (B * P - t • (P * B)) := by
    rw [mul_add, mul_one, mul_smul_comm, mul_add, add_mul, one_mul, add_mul, one_mul]
    abel
  rw [heq, sub_eq_zero]

/-- **Theorem `3A-2(1)` (TT-Free Reduction to Scaled Commutant `B P = t P B`):**
    On any TT-free oriented digraph (`A ∩ A^2 = ∅`), `P (I + t B) + (I + B) Q = 0` for
    arc-supported `P, Q, B` is equivalent to `Q = -P ∧ B P = t P B`! -/
theorem ttFree_detuning_reduces_to_scaled_commutant {n : ℕ} {L : Type*} [CommRing L]
    (G : OrientedDigraph n) (htt : G.IsTTFree)
    (B P Q : Matrix (Fin n) (Fin n) L) (t : L)
    (hB : ∀ i j, G.adj i j = false → B i j = 0)
    (hP : ∀ i j, G.adj i j = false → P i j = 0)
    (hQ : ∀ i j, G.adj i j = false → Q i j = 0) :
    P * (1 + t • B) + (1 + B) * Q = 0 ↔ Q = -P ∧ B * P = t • (P * B) := by
  rw [single_scalar_detuning_identity]
  have hprod_zero_on_arc : ∀ (M N : Matrix (Fin n) (Fin n) L),
      (∀ i j, G.adj i j = false → M i j = 0) →
      (∀ i j, G.adj i j = false → N i j = 0) →
      ∀ i j, G.adj i j = true → (M * N) i j = 0 := fun M N hM hN i j hij => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : G.adj i k = true
    · have hkj : G.adj k j = false := by
        by_contra hnot
        have hkjt : G.adj k j = true := Bool.eq_true_of_not_eq_false hnot
        have hf := htt i k j hik hkjt
        rw [hij] at hf; cases hf
      rw [hN k j hkj, mul_zero]
    · rw [hM i k (Bool.eq_false_iff.mpr hik), zero_mul]
  constructor
  · intro heq
    have hW0 : P + Q = 0 := Matrix.ext fun i j => by
      by_cases hij : G.adj i j = true
      · have hij_eq := congrFun (congrFun heq i) j
        rw [add_mul, one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          hprod_zero_on_arc B (P + Q) hB (fun a b h => by simp [hP a b h, hQ a b h]) i j hij,
          hprod_zero_on_arc B P hB hP i j hij,
          hprod_zero_on_arc P B hP hB i j hij] at hij_eq
        simpa using hij_eq
      · have hf := Bool.eq_false_iff.mpr hij
        simp [hP i j hf, hQ i j hf]
    refine ⟨eq_neg_of_add_eq_zero_right hW0, ?_⟩
    rw [hW0, mul_zero] at heq
    exact eq_of_sub_eq_zero heq.symm
  · rintro ⟨rfl, hcomm⟩
    simp [hcomm]

/-- Zero-diagonal generic arc matrix supported strictly on `A(G)`. -/
noncomputable def genericArcMat {n : ℕ} (G : OrientedDigraph n) (𝕜 : Type*) [CommRing 𝕜] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) 𝕜) :=
  Matrix.of fun i j => if G.adj i j = true then MvPolynomial.X (i, j) else 0

/-- Strict arc-matching rank predicate (zero diagonal allowed!). -/
def HasArcMatchingRank {n : ℕ} {L : Type*} [Field L] (G : OrientedDigraph n)
    (B : Matrix (Fin n) (Fin n) L) : Prop :=
  ∀ (k : ℕ) (row col : Fin k → Fin n),
    Function.Injective row → Function.Injective col →
    (∃ σ : Equiv.Perm (Fin k), ∀ a : Fin k, G.adj (row (σ a)) (col a) = true) →
    (B.submatrix row col).det ≠ 0

lemma HasArcMatchingRank.rev_transpose {n : ℕ} {L : Type*} [Field L] {G : OrientedDigraph n}
    {B : Matrix (Fin n) (Fin n) L} (hB : HasArcMatchingRank G B) :
    HasArcMatchingRank G.rev B.transpose := by
  intro k row col hrow hcol ⟨σ, hσ⟩
  have heq : (B.transpose.submatrix row col).det = (B.submatrix col row).det := by
    rw [← Matrix.det_transpose]; congr 1
  rw [heq]
  refine hB k col row hcol hrow ⟨σ⁻¹, fun a => ?_⟩
  have h := hσ (σ⁻¹ a)
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h

/-- Unique-monomial Leibniz lemma for zero-diagonal `genericArcMat G 𝕜` (all characteristics!). -/
theorem genericArcMat_det_ne_zero_iff_matching {n : ℕ} (G : OrientedDigraph n)
    (𝕜 : Type*) [Field 𝕜] (k : ℕ) (row col : Fin k → Fin n)
    (hrow : Function.Injective row) (hcol : Function.Injective col) :
    ((genericArcMat G 𝕜).submatrix row col).det ≠ 0 ↔
      ∃ σ : Equiv.Perm (Fin k), ∀ a : Fin k, G.adj (row (σ a)) (col a) = true := by
  let M := (genericArcMat G 𝕜).submatrix row col
  constructor
  · intro hdet
    rw [Matrix.det_apply] at hdet
    by_contra hno; push Not at hno
    apply hdet
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨a, ha⟩ := hno σ
    have hz : M (σ a) a = 0 := by simp [M, genericArcMat, Bool.eq_false_iff.mpr ha]
    have hp : ∏ i : Fin k, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ a) hz
    change Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i = 0
    rw [hp, smul_zero]
  · rintro ⟨σ0, hσ0⟩
    let d : (Fin n × Fin n) →₀ ℕ := ∑ a : Fin k, Finsupp.single (row (σ0 a), col a) 1
    have hcoeff : ∀ σ : Equiv.Perm (Fin k),
        (∏ a : Fin k, M (σ a) a).coeff d = if σ = σ0 then 1 else 0 := fun σ => by
      by_cases hm : ∀ a : Fin k, G.adj (row (σ a)) (col a) = true
      · have hprod : ∏ a : Fin k, M (σ a) a =
            MvPolynomial.monomial (∑ a : Fin k, Finsupp.single (row (σ a), col a) 1) (1 : 𝕜) := by
          have h1 : ∀ a : Fin k, M (σ a) a =
              MvPolynomial.monomial (Finsupp.single (row (σ a), col a) 1) (1 : 𝕜) :=
            fun a => by simp [M, genericArcMat, hm a, MvPolynomial.X]
          calc _ = ∏ a : Fin k, MvPolynomial.monomial (Finsupp.single (row (σ a), col a) 1) (1 : 𝕜) :=
                  Finset.prod_congr rfl fun a _ => h1 a
            _ = MvPolynomial.monomial (∑ a : Fin k, Finsupp.single (row (σ a), col a) 1)
                  (∏ _a : Fin k, (1 : 𝕜)) := by
                  induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
                  | empty => simp [MvPolynomial.monomial_zero']
                  | cons a s _ ih =>
                      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, ih,
                        MvPolynomial.monomial_mul_monomial, one_mul]
            _ = _ := by simp
        rw [hprod, MvPolynomial.coeff_monomial]
        have hiff : (∑ a : Fin k, Finsupp.single (row (σ a), col a) 1) = d ↔ σ = σ0 := by
          constructor
          · intro heq; apply Equiv.ext; intro a
            let p := (row (σ a), col a)
            have hp1 : 1 ≤ (∑ x : Fin k, Finsupp.single (row (σ x), col x) 1) p := by
              rw [Finsupp.finsetSum_apply]
              exact le_trans (by simp [p]) (Finset.single_le_sum
                (f := fun x => Finsupp.single (row (σ x), col x) 1 p)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
            have hp2 : 0 < d p := by rw [← heq]; omega
            rw [Finsupp.finsetSum_apply] at hp2
            obtain ⟨b, _, hb⟩ : ∃ b ∈ Finset.univ, 0 < Finsupp.single (row (σ0 b), col b) 1 p := by
              by_contra hall; push Not at hall
              have : ∑ x : Fin k, Finsupp.single (row (σ0 x), col x) 1 p = 0 :=
                Finset.sum_eq_zero fun x hx => Nat.le_zero.mp (hall x hx)
              omega
            have hpair : (row (σ0 b), col b) = p := by
              by_contra hne; rw [Finsupp.single_apply, ite_eq_right hne] at hb; omega
            have hba : b = a := hcol (congrArg Prod.snd hpair)
            subst hba; exact hrow (congrArg Prod.fst hpair).symm
          · rintro rfl; rfl
        simp only [hiff]
      · push Not at hm; obtain ⟨a, ha⟩ := hm
        have hne : σ ≠ σ0 := fun h => by subst h; exact ha (hσ0 a)
        have hp : ∏ x : Fin k, M (σ x) x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by simp [M, genericArcMat, Bool.eq_false_iff.mpr ha])
        rw [hp, ite_eq_right hne, AddMonoidAlgebra.coeff_zero]; rfl
    intro hdet0
    have hc : M.det.coeff d = 0 := by rw [hdet0, AddMonoidAlgebra.coeff_zero]; rfl
    rw [Matrix.det_apply, MvPolynomial.coeff_sum] at hc
    have hsum_eq : ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ • ∏ a : Fin k, M (σ a) a).coeff d = ((Equiv.Perm.sign σ0 : ℤ) : 𝕜) := by
      rw [Finset.sum_eq_single_of_mem σ0 (Finset.mem_univ σ0)]
      · rw [Units.smul_def, MvPolynomial.coeff_smul, hcoeff σ0]; simp
      · intro σ _ hne; rw [Units.smul_def, MvPolynomial.coeff_smul, hcoeff σ]; simp [hne]
    rw [hsum_eq] at hc
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h1 | h1 <;> rw [h1] at hc <;> simp at hc

theorem genericArcMat_hasArcMatchingRank {n : ℕ} (G : OrientedDigraph n)
    (𝕜 L : Type*) [Field 𝕜] [Field L]
    (φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L) (hφ : Function.Injective φ) :
    HasArcMatchingRank G ((genericArcMat G 𝕜).map φ) := by
  intro k row col hrow hcol hmatch hdet0
  have hmap_det : φ ((genericArcMat G 𝕜).submatrix row col).det =
      (((genericArcMat G 𝕜).map φ).submatrix row col).det := by
    rw [RingHom.map_det]; congr 1
  exact ((genericArcMat_det_ne_zero_iff_matching G 𝕜 k row col hrow hcol).mpr hmatch)
    (hφ (by rw [hmap_det, hdet0, map_zero]))

/-- Helper: Hall's condition from `W` to `T` on strict arcs implies `B[W, T]` is surjective. -/
private lemma arcMulVec_surjective_of_hall {n : ℕ} {L : Type*} [Field L] {G : OrientedDigraph n}
    {B : Matrix (Fin n) (Fin n) L} (hB : HasArcMatchingRank G B)
    (W T : Finset (Fin n))
    (hhall : ∀ U ⊆ W, U.card ≤ (U.biUnion fun w => T.filter fun u => G.adj w u = true).card) :
    Function.Surjective (B.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec := by
  let nbr : ↥W → Finset (Fin n) := fun w => T.filter fun u => G.adj w.val u = true
  have hhall' : ∀ s : Finset ↥W, s.card ≤ (s.biUnion nbr).card := fun s => by
    have h := hhall (s.image Subtype.val) fun x hx => by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact w.property
    rw [Finset.card_image_of_injective s Subtype.val_injective] at h
    have hbi : (s.image Subtype.val).biUnion (fun w => T.filter fun u => G.adj w u = true) =
        s.biUnion nbr := by ext u; simp [nbr]
    rwa [hbi] at h
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall'
  let eW : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let row : Fin W.card → Fin n := fun a => (eW a).val
  let col : Fin W.card → Fin n := fun a => g (eW a)
  have hdet : (B.submatrix row col).det ≠ 0 :=
    hB W.card row col (Subtype.val_injective.comp eW.injective) (hg_inj.comp eW.injective)
      ⟨1, fun a => (Finset.mem_filter.mp (hg_mem (eW a))).2⟩
  have hunit : IsUnit (B.submatrix row col).det := isUnit_iff_ne_zero.mpr hdet
  intro y
  let z : Fin W.card → L := (B.submatrix row col)⁻¹.mulVec (fun a => y (eW a))
  let v : ↥T → L := fun u => if h : ∃ a : Fin W.card, col a = u.val then z h.choose else 0
  refine ⟨v, funext fun w => ?_⟩
  let a0 := eW.symm w
  have hsum : (B.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec v w =
      (B.submatrix row col).mulVec z a0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    let emb : Fin W.card → ↥T := fun a => ⟨col a, (Finset.mem_filter.mp (hg_mem (eW a))).1⟩
    have hemb_inj : Function.Injective emb := fun _ _ h =>
      hg_inj.comp eW.injective (congrArg Subtype.val h)
    calc ∑ u : ↥T, B w.val u.val * v u
        = ∑ u ∈ Finset.univ.image emb, B w.val u.val * v u := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
            have hno : ¬∃ a : Fin W.card, col a = u.val := fun ⟨a, ha⟩ =>
              hu (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Subtype.ext ha⟩)
            simp [v, hno]
      _ = ∑ a : Fin W.card, B w.val (col a) * z a := by
            rw [Finset.sum_image fun _ _ _ _ h => hemb_inj h]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hex : ∃ b : Fin W.card, col b = (emb a).val := ⟨a, rfl⟩
            have hch : hex.choose = a := hg_inj.comp eW.injective hex.choose_spec
            change B w.val (emb a).val * (if h : ∃ b : Fin W.card, col b = (emb a).val then z h.choose else 0) =
              B w.val (col a) * z a
            simp only [dite_eq_left hex, hch]; rfl
      _ = ∑ a : Fin W.card, B (row a0) (col a) * z a := by
            have hw_eq : w.val = row a0 := (congrArg Subtype.val (eW.apply_symm_apply w)).symm
            rw [hw_eq]
  rw [hsum]
  have hmul : (B.submatrix row col).mulVec z = fun a => y (eW a) := by
    dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hmul]; simp [a0]

/-- Helper: Hall's condition from `T` to `W` on strict arcs implies `B[W, T]` is injective. -/
private lemma arcMulVec_injective_of_hall {n : ℕ} {L : Type*} [Field L] {G : OrientedDigraph n}
    {B : Matrix (Fin n) (Fin n) L} (hB : HasArcMatchingRank G B)
    (W T : Finset (Fin n))
    (hhall : ∀ S ⊆ T, S.card ≤ (S.biUnion fun u => W.filter fun w => G.adj w u = true).card) :
    Function.Injective (B.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec := by
  let nbr : ↥T → Finset (Fin n) := fun u => W.filter fun w => G.adj w u.val = true
  have hhall' : ∀ s : Finset ↥T, s.card ≤ (s.biUnion nbr).card := fun s => by
    have h := hhall (s.image Subtype.val) fun x hx => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.property
    rw [Finset.card_image_of_injective s Subtype.val_injective] at h
    have hbi : (s.image Subtype.val).biUnion (fun u => W.filter fun w => G.adj w u = true) =
        s.biUnion nbr := by ext w; simp [nbr]
    rwa [hbi] at h
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall'
  let eT : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let row : Fin T.card → Fin n := fun a => f (eT a)
  let col : Fin T.card → Fin n := fun a => (eT a).val
  have hdet : (B.submatrix row col).det ≠ 0 :=
    hB T.card row col (hf_inj.comp eT.injective) (Subtype.val_injective.comp eT.injective)
      ⟨1, fun a => (Finset.mem_filter.mp (hf_mem (eT a))).2⟩
  intro v1 v2 heq
  have hsub0 : (B.submatrix (Subtype.val : ↥W → Fin n) (Subtype.val : ↥T → Fin n)).mulVec (v1 - v2) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  let wv : Fin T.card → L := fun a => (v1 - v2) (eT a)
  have hsq0 : (B.submatrix row col).mulVec wv = 0 := funext fun a => by
    have hrow0 := congrFun hsub0 ⟨f (eT a), (Finset.mem_filter.mp (hf_mem (eT a))).1⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hrow0 ⊢
    rw [← hrow0]; exact Equiv.sum_comp eT (fun u : ↥T => B (f (eT a)) u.val * (v1 - v2) u)
  have hwv0 : wv = 0 := by
    have h1 := congrArg (B.submatrix row col)⁻¹.mulVec hsq0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  ext u
  have hu := congrFun hwv0 (eT.symm u)
  simp only [wv, eT.apply_symm_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hu
  exact hu

/-- **Lemma (`Thm 3A-2(2)` helper): Arc-kernel degree drop `B z = 0 ⇒ |I(supp z)| < |supp z|`.** -/
private lemma arc_kernel_inNbrs_lt_supp {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (B : Matrix (Fin n) (Fin n) L)
    (hBsupp : ∀ i j, G.adj i j = false → B i j = 0)
    (hB : HasArcMatchingRank G B)
    (z : Fin n → L) (hz : z ≠ 0) (hBz : B.mulVec z = 0) :
    ((vecSupp z).biUnion G.inNbrs).card < (vecSupp z).card := by
  let A : Finset (Fin n) := vecSupp z
  let IA : Finset (Fin n) := A.biUnion G.inNbrs
  let NW : Finset (Fin n) → Finset (Fin n) := fun S =>
    S.biUnion fun u => IA.filter fun w => G.adj w u = true
  have hNW_A : NW A = IA := by
    ext w; constructor
    · intro hw; obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_filter.mp hw').1
    · intro hw; obtain ⟨u, huA, hwu⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_filter.mpr ⟨hw, (Finset.mem_filter.mp hwu).2⟩⟩
  let defic : Finset (Fin n) → ℤ := fun S => (S.card : ℤ) - ((NW S).card : ℤ)
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    A.powerset.exists_max_image defic ⟨∅, Finset.empty_mem_powerset A⟩
  have hSstar_sub : Sstar ⊆ A := Finset.mem_powerset.mp hSstar_mem
  have hSstar_eq_A : Sstar = A := by
    let T' := A \ Sstar
    let W' := IA \ NW Sstar
    have hhall' : ∀ K ⊆ T',
        K.card ≤ (K.biUnion fun u => W'.filter fun w => G.adj w u = true).card := fun K hKT => by
      have hKA : K ⊆ A := hKT.trans Finset.sdiff_subset
      have hdisj : Disjoint Sstar K := Finset.disjoint_sdiff.mono_right hKT
      have hmax := hSstar_max (Sstar ∪ K) (Finset.mem_powerset.mpr (Finset.union_subset hSstar_sub hKA))
      have hNW_sub : NW Sstar ⊆ NW (Sstar ∪ K) := fun w hw => by
        obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left K hu, hwu⟩
      have hdiff : NW (Sstar ∪ K) \ NW Sstar =
          K.biUnion fun u => W'.filter fun w => G.adj w u = true := by
        ext w; constructor
        · intro hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw1
          rcases Finset.mem_union.mp hu with hS | hK
          · exact absurd (Finset.mem_biUnion.mpr ⟨u, hS, hwu⟩) hw2
          · exact Finset.mem_biUnion.mpr ⟨u, hK,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hwu).1, hw2⟩,
                (Finset.mem_filter.mp hwu).2⟩⟩
        · intro hw
          obtain ⟨u, huK, hwu⟩ := Finset.mem_biUnion.mp hw
          obtain ⟨hwW', hwu'⟩ := Finset.mem_filter.mp hwu
          obtain ⟨hwI, hwNot⟩ := Finset.mem_sdiff.mp hwW'
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_right Sstar huK,
              Finset.mem_filter.mpr ⟨hwI, hwu'⟩⟩, hwNot⟩
      have hcu : (NW (Sstar ∪ K)).card =
          (NW Sstar).card + (K.biUnion fun u => W'.filter fun w => G.adj w u = true).card := by
        rw [← hdiff, add_comm, Finset.card_sdiff_add_card_eq_card hNW_sub]
      have hcSK := Finset.card_union_of_disjoint hdisj
      dsimp only [defic] at hmax; omega
    have hinj := arcMulVec_injective_of_hall hB W' T' hhall'
    let zT' : ↥T' → L := fun u => z u.val
    have hmul0 : (B.submatrix (Subtype.val : ↥W' → Fin n) (Subtype.val : ↥T' → Fin n)).mulVec zT' = 0 :=
      funext fun w => by
        have hwI := (Finset.mem_sdiff.mp w.property).1
        have hBz0 : (B.mulVec z) w.val = 0 := congrFun hBz w.val
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, zT', Pi.zero_apply] at hBz0 ⊢
        rw [← hBz0]
        calc ∑ u : ↥T', B w.val u.val * z u.val
            = ∑ u ∈ T', B w.val u * z u := Finset.sum_coe_sort T' (fun u => B w.val u * z u)
          _ = ∑ u ∈ A, B w.val u * z u :=
                Finset.sum_subset Finset.sdiff_subset fun u huA huT' => by
                  have huS : u ∈ Sstar := by by_contra hns; exact huT' (Finset.mem_sdiff.mpr ⟨huA, hns⟩)
                  have hf : G.adj w.val u = false := Bool.eq_false_iff.mpr fun hwu =>
                    (Finset.mem_sdiff.mp w.property).2
                      (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨hwI, hwu⟩⟩)
                  simp [hBsupp w.val u hf]
          _ = ∑ u : Fin n, B w.val u * z u :=
                Finset.sum_subset (Finset.subset_univ _) fun u _ huA => by
                  have hz0 : z u = 0 := by by_contra hne; exact huA (mem_vecSupp.mpr hne)
                  simp [hz0]
    have hzT'0 : zT' = 0 := hinj (by rw [hmul0, Matrix.mulVec_zero])
    by_contra hne
    obtain ⟨u, huT'⟩ : T'.Nonempty := Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hSstar_sub h)
    exact (mem_vecSupp.mp (Finset.mem_sdiff.mp huT').1) (congrFun hzT'0 ⟨u, huT'⟩)
  have hhall_rev : ∀ U ⊆ IA,
      U.card ≤ (U.biUnion fun w => A.filter fun u => G.adj w u = true).card := fun U hUI => by
    let NU := U.biUnion fun w => A.filter fun u => G.adj w u = true
    let S := A \ NU
    have hmax := hSstar_max S (Finset.mem_powerset.mpr Finset.sdiff_subset)
    rw [hSstar_eq_A] at hmax; dsimp only [defic] at hmax; rw [hNW_A] at hmax
    have hNW_sub : NW S ⊆ IA \ U := fun w hw => by
      obtain ⟨u, huS, hwu⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hwI, hwu'⟩ := Finset.mem_filter.mp hwu
      exact Finset.mem_sdiff.mpr ⟨hwI, fun hwU =>
        (Finset.mem_sdiff.mp huS).2 (Finset.mem_biUnion.mpr
          ⟨w, hwU, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huS).1, hwu'⟩⟩)⟩
    have h1 := Finset.card_le_card hNW_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hUI
    have h3 : S.card + NU.card = A.card := Finset.card_sdiff_add_card_eq_card fun u hu => by
      obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_filter.mp h).1
    have h4 := Finset.card_le_card hUI
    change U.card ≤ NU.card; omega
  let M := B.submatrix (Subtype.val : ↥IA → Fin n) (Subtype.val : ↥A → Fin n)
  have hsurj := arcMulVec_surjective_of_hall hB IA A hhall_rev
  have hrank : Module.finrank L (LinearMap.range M.mulVecLin) = IA.card := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hrank, Module.finrank_pi, Fintype.card_coe] at hnull
  have hker_pos : 1 ≤ Module.finrank L (LinearMap.ker M.mulVecLin) := by
    let zA : ↥A → L := fun u => z u.val
    have hzA_mem : zA ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]; ext w
      change (M.mulVec zA) w = 0
      simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, zA]
      rw [Finset.sum_coe_sort A (fun u => B w.val u * z u)]
      calc ∑ u ∈ A, B w.val u * z u
          = ∑ u : Fin n, B w.val u * z u :=
              Finset.sum_subset (Finset.subset_univ _) fun u _ huA => by
                have hz0 : z u = 0 := by by_contra hne; exact huA (mem_vecSupp.mpr hne)
                simp [hz0]
        _ = (B.mulVec z) w.val := rfl
        _ = 0 := congrFun hBz w.val
    have hzA_ne : zA ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra hall; push Not at hall; exact hz (funext hall)
      exact hi (congrFun h0 ⟨i, mem_vecSupp.mpr hi⟩)
    have : Nontrivial (LinearMap.ker M.mulVecLin) :=
      ⟨⟨⟨zA, hzA_mem⟩, 0, fun heq => hzA_ne (congrArg Subtype.val heq)⟩⟩
    exact Nat.pos_of_ne_zero Module.finrank_pos.ne'
  change IA.card < A.card
  omega

/-- **Theorem `3A-2(2)` (4-Line Degree-Monotonicity Lemma — ALL Finite Eulerian Digraphs):**
    If `P ∈ L^A` satisfies `B_X * P = 0` and `P * B_Y = 0` for zero-diagonal arc-matching-rank
    matrices `B_X, B_Y`, then `P = 0`! -/
theorem eulerian_degree_monotonicity_lemma {n : ℕ} {L : Type*} [Field L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian)
    (BX BY P : Matrix (Fin n) (Fin n) L)
    (hBXsupp : ∀ i j, G.adj i j = false → BX i j = 0)
    (hBYsupp : ∀ i j, G.adj i j = false → BY i j = 0)
    (hBX : HasArcMatchingRank G BX) (hBY : HasArcMatchingRank G.rev BY.transpose)
    (hPsupp : ∀ i j, G.adj i j = false → P i j = 0)
    (hBP : BX * P = 0) (hPB : P * BY = 0) : P = 0 := by
  by_contra hP
  obtain ⟨i, j, hPij⟩ : ∃ i j : Fin n, P i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hP (Matrix.ext hall)
  -- Primal: `d⁻(i) < d⁻(j)`.
  let z1 : Fin n → L := fun u => P u j
  have hz1 : z1 ≠ 0 := fun h0 => hPij (congrFun h0 i)
  have hBz1 : BX.mulVec z1 = 0 := funext fun u => by
    have h := congrFun (congrFun hBP u) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, z1] using h
  have hlt1 := arc_kernel_inNbrs_lt_supp G BX hBXsupp hBX z1 hz1 hBz1
  have hIi_sub : G.inNbrs i ⊆ (vecSupp z1).biUnion G.inNbrs := fun w hw =>
    Finset.mem_biUnion.mpr ⟨i, mem_vecSupp.mpr hPij, hw⟩
  have hAj_sub : vecSupp z1 ⊆ G.inNbrs j := fun u hu => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot; exact (mem_vecSupp.mp hu) (hPsupp u j (Bool.eq_false_iff.mpr hnot))
  have hd_lt1 : (G.inNbrs i).card < (G.inNbrs j).card :=
    lt_of_le_of_lt (Finset.card_le_card hIi_sub)
      (lt_of_lt_of_le hlt1 (Finset.card_le_card hAj_sub))
  -- Dual: `d⁺(j) < d⁺(i)`.
  let z2 : Fin n → L := fun v => P i v
  have hz2 : z2 ≠ 0 := fun h0 => hPij (congrFun h0 j)
  have hBz2 : BY.transpose.mulVec z2 = 0 := funext fun v => by
    have h := congrFun (congrFun hPB i) v
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, z2, mul_comm] using h
  have hlt2 := arc_kernel_inNbrs_lt_supp G.rev BY.transpose
    (fun a b h => hBYsupp b a h) hBY z2 hz2 hBz2
  have hOj_sub : G.outNbrs j ⊆ (vecSupp z2).biUnion G.rev.inNbrs := fun w hw =>
    Finset.mem_biUnion.mpr ⟨j, mem_vecSupp.mpr hPij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩
  have hBi_sub : vecSupp z2 ⊆ G.outNbrs i := fun v hv => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot; exact (mem_vecSupp.mp hv) (hPsupp i v (Bool.eq_false_iff.mpr hnot))
  have hd_lt2 : (G.outNbrs j).card < (G.outNbrs i).card :=
    lt_of_le_of_lt (Finset.card_le_card hOj_sub)
      (lt_of_lt_of_le hlt2 (Finset.card_le_card hBi_sub))
  have hi := hEul i
  have hj := hEul j
  omega

/-- **Core Spectral-Decoupling Lemma (`Thm 3A-2(3)`):**
    Over ANY field extension `L / K` (arbitrary characteristic!) and ANY element `t : L`
    transcendental over `K`, if `B : Matrix (Fin n) (Fin n) K` satisfies `rank(B^2) = rank(B)`
    and `P : Matrix (Fin n) (Fin n) L` satisfies `(B.map ι) * P = t • (P * (B.map ι))`,
    then `(B.map ι) * P = 0` AND `P * (B.map ι) = 0`! -/
theorem scaled_commutant_rank_eq_forces_zero_mul {n : ℕ} {K L : Type*}
    [Field K] [Field L] [Algebra K L]
    (B : Matrix (Fin n) (Fin n) K)
    (hrank : Module.finrank K (LinearMap.range ((B * B).mulVecLin)) =
      Module.finrank K (LinearMap.range B.mulVecLin))
    (t : L) (ht : Transcendental K t)
    (P : Matrix (Fin n) (Fin n) L)
    (hcomm : (B.map (algebraMap K L)) * P = t • (P * (B.map (algebraMap K L)))) :
    (B.map (algebraMap K L)) * P = 0 ∧ P * (B.map (algebraMap K L)) = 0 := by
  let BL : Matrix (Fin n) (Fin n) L := B.map (algebraMap K L)
  have ht_ne : t ≠ 0 := fun h0 =>
    ht ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  -- Show `range(B^2) = range(B)` and `K^n = range(B) ⊕ ker(B)`.
  have hle_rg : LinearMap.range (B * B).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩; exact ⟨B.mulVec v, by simp [Matrix.mulVec_mulVec]⟩
  have hrg_eq : LinearMap.range (B * B).mulVecLin = LinearMap.range B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle_rg hrank
  have hinf_bot : LinearMap.range B.mulVecLin ⊓ LinearMap.ker B.mulVecLin = ⊥ := by
    let f : ↥(LinearMap.range B.mulVecLin) →ₗ[K] ↥(LinearMap.range B.mulVecLin) :=
      { toFun := fun v => ⟨B.mulVec v.val, ⟨v.val, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (Matrix.mulVec_add B u.val v.val)
        map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul B c v.val) }
    have hsurj : Function.Surjective f := fun ⟨y, hy⟩ => by
      rw [← hrg_eq] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨⟨B.mulVec x, ⟨x, rfl⟩⟩, Subtype.ext (by simp [f, Matrix.mulVec_mulVec])⟩
    have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hsurj
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    have hfv : f ⟨v, hv1⟩ = f 0 := Subtype.ext (by simpa [f] using LinearMap.mem_ker.mp hv2)
    exact congrArg Subtype.val (hinj hfv)
  -- Build a `K`-linear endomorphism `C_K` on `M_n(K)` via a splitting `B = S⁻¹ diag(A, 0) S`?
  -- Even shorter: let `eB : range(B) ≃ₗ[K] range(B)` be `B|_{range(B)}`, and extend `p : K[X]` from `eB`!
  let S : Submodule K (Fin n → K) := LinearMap.range B.mulVecLin
  let K0 : Submodule K (Fin n → K) := LinearMap.ker B.mulVecLin
  have hsup_top : S ⊔ K0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S K0
    rw [hinf_bot, finrank_bot, add_zero] at hmod
    have hrn : Module.finrank K ↥S + Module.finrank K ↥K0 = Module.finrank K (Fin n → K) :=
      LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    omega
  let eSK : (↥S × ↥K0) ≃ₗ[K] (Fin n → K) :=
    Submodule.prodEquivOfIsCompl S K0 ⟨disjoint_iff.mpr hinf_bot, codisjoint_iff.mpr hsup_top⟩
  let bS := Module.finBasis K ↥S
  let bK := Module.finBasis K ↥K0
  let d := Module.finrank K ↥S
  let m := Module.finrank K ↥K0
  have hdm : d + m = n := by
    have h : Module.finrank K ↥S + Module.finrank K ↥K0 = Module.finrank K (Fin n → K) :=
      LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at h; exact h
  let bSum : Module.Basis (Fin d ⊕ Fin m) K (Fin n → K) :=
    (bS.prod bK).map eSK
  let eIdx : Fin d ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hdm)
  let bFull : Module.Basis (Fin n) K (Fin n → K) := bSum.reindex eIdx
  -- Express `B` in basis `bFull`: `B_blk = Uinv * B * U` is block-diagonal `diag(A, 0)`!
  let U : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => bFull j i
  let eStd : Module.Basis (Fin n) K (Fin n → K) := Pi.basisFun K (Fin n)
  let Uinv : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => bFull.repr (eStd j) i
  have hU_mul : U * Uinv = 1 := by
    ext i j
    have hv : ∑ k : Fin n, bFull.repr (eStd j) k • bFull k = eStd j := bFull.sum_repr (eStd j)
    have hvi := congrFun hv i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvi
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [U, Uinv, Matrix.of_apply]
    have hsum : ∑ k : Fin n, bFull k i * bFull.repr (eStd j) k = (eStd j) i := by
      calc ∑ k : Fin n, bFull k i * bFull.repr (eStd j) k
          = ∑ k : Fin n, bFull.repr (eStd j) k * bFull k i :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = (eStd j) i := hvi
    rw [hsum]
    simp only [eStd, Pi.basisFun_apply, Pi.single_apply]
  have hUinv_mul : Uinv * U = 1 := mul_eq_one_comm.mp hU_mul
  -- On `S`, `B` restricts to an automorphism `fS` with matrix `A : Matrix (Fin d) (Fin d) K`.
  let fS : ↥S →ₗ[K] ↥S :=
    { toFun := fun v => ⟨B.mulVec v.val, ⟨v.val, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add B u.val v.val)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul B c v.val) }
  have hfS_surj : Function.Surjective fS := fun ⟨y, hy⟩ => by
    change y ∈ B.mulVecLin.range at hy
    rw [← hrg_eq] at hy; obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨B.mulVec x, ⟨x, rfl⟩⟩, Subtype.ext (by simp [fS, Matrix.mulVec_mulVec])⟩
  let eB : ↥S ≃ₗ[K] ↥S := LinearEquiv.ofBijective fS ⟨LinearMap.injective_iff_surjective.mpr hfS_surj, hfS_surj⟩
  let A : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => bS.repr (eB (bS j)) i
  let Ainv : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => bS.repr (eB.symm (bS j)) i
  have hAAinv : A * Ainv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hv : ∑ k : Fin d, bS.repr (eB.symm (bS j)) k • eB (bS k) = eB (eB.symm (bS j)) := by
      calc ∑ k : Fin d, bS.repr (eB.symm (bS j)) k • eB (bS k)
          = ∑ k : Fin d, eB (bS.repr (eB.symm (bS j)) k • bS k) :=
              Finset.sum_congr rfl fun k _ => (eB.map_smul _ _).symm
        _ = eB (∑ k : Fin d, bS.repr (eB.symm (bS j)) k • bS k) := (map_sum eB _ _).symm
        _ = eB (eB.symm (bS j)) := by rw [bS.sum_repr]
    have hrep := congrArg (fun x : ↥S => bS.repr x i) hv
    rw [map_sum, LinearEquiv.apply_symm_apply, Finsupp.finsetSum_apply] at hrep
    simp only [A, Ainv, Matrix.of_apply]
    calc ∑ k : Fin d, bS.repr (eB (bS k)) i * bS.repr (eB.symm (bS j)) k
        = ∑ k : Fin d, (bS.repr (bS.repr (eB.symm (bS j)) k • eB (bS k))) i :=
            Finset.sum_congr rfl fun k _ => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      _ = (bS.repr (bS j)) i := hrep
      _ = if i = j then 1 else 0 := by rw [bS.repr_self, Finsupp.single_apply]; simp [eq_comm]
  have hAinvA : Ainv * A = 1 := mul_eq_one_comm.mp hAAinv
  -- Compute `B * U = U * Dblk` where `Dblk` is block-diagonal `diag(A, 0)`!
  let Dblk : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    match eIdx.symm i, eIdx.symm j with
    | Sum.inl a, Sum.inl b => A a b
    | _, _ => 0
  have hBU : B * U = U * Dblk := by
    ext i j
    rcases hj : eIdx.symm j with a | b
    · have hjeq : j = eIdx (Sum.inl a) := by rw [← hj, eIdx.apply_symm_apply]
      have hcol : bFull j = (bS a).val := by
        simp [bFull, hjeq, bSum, eSK]
      have hL : (B * U) i j = (eB (bS a)).val i := by
        change ∑ k, B i k * bFull j k = _
        rw [hcol]; rfl
      have hsum := congrFun (congrArg Subtype.val (bS.sum_repr (eB (bS a)))) i
      rw [AddSubmonoidClass.coe_finsetSum] at hsum
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hsum
      have hR : (U * Dblk) i j = ∑ r : Fin d, bS.repr (eB (bS a)) r * (bS r).val i := by
        rw [Matrix.mul_apply]
        calc ∑ k : Fin n, U i k * Dblk k j
            = ∑ s : Fin d ⊕ Fin m, U i (eIdx s) * Dblk (eIdx s) j := (Equiv.sum_comp eIdx _).symm
          _ = ∑ r : Fin d, U i (eIdx (Sum.inl r)) * Dblk (eIdx (Sum.inl r)) j := by
                rw [Fintype.sum_sum_type]
                have hz : ∑ q : Fin m, U i (eIdx (Sum.inr q)) * Dblk (eIdx (Sum.inr q)) j = 0 :=
                  Finset.sum_eq_zero fun q _ => by simp [Dblk, hj]
                rw [hz, add_zero]
          _ = _ := Finset.sum_congr rfl fun r _ => by
                simp [U, bFull, bSum, eSK, Dblk, hj, A, mul_comm]
      rw [hL, hR]; exact hsum.symm
    · have hjeq : j = eIdx (Sum.inr b) := by rw [← hj, eIdx.apply_symm_apply]
      have hcol : bFull j = (bK b).val := by
        simp [bFull, hjeq, bSum, eSK]
      have hL : (B * U) i j = 0 := by
        change ∑ k, B i k * bFull j k = 0
        rw [hcol]
        exact congrFun (LinearMap.mem_ker.mp (bK b).property) i
      have hR : (U * Dblk) i j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [Dblk, hj]
      rw [hL, hR]
  have hDblk_eq : Uinv * B * U = Dblk := by rw [Matrix.mul_assoc, hBU, ← Matrix.mul_assoc, hUinv_mul, one_mul]
  -- Map `U, Uinv, Dblk, A, Ainv` to `L` and conjugate `P` to `P' = UinvL * P * UL`.
  let ι := algebraMap K L
  let UL := U.map ι
  let UinvL := Uinv.map ι
  let DblkL := Dblk.map ι
  let AL := A.map ι
  let AinvL := Ainv.map ι
  let P' := UinvL * P * UL
  have hD_comm : DblkL * P' = t • (P' * DblkL) := by
    have h1 : DblkL = UinvL * BL * UL := by
      have := congrArg (Matrix.map · ι) hDblk_eq
      simpa [DblkL, UinvL, BL, UL, Matrix.map_mul] using this.symm
    have hU1 : UL * UinvL = 1 := by
      have := congrArg (Matrix.map · ι) hU_mul
      simpa [UL, UinvL, Matrix.map_mul, Matrix.map_one] using this
    rw [h1]
    calc (UinvL * BL * UL) * (UinvL * P * UL)
        = UinvL * BL * (UL * UinvL) * P * UL := by simp only [Matrix.mul_assoc]
      _ = UinvL * (BL * P) * UL := by rw [hU1, mul_one]; simp only [Matrix.mul_assoc]
      _ = UinvL * (t • (P * BL)) * UL := by rw [hcomm]
      _ = t • (UinvL * P * (BL * UL)) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = t • ((UinvL * P * UL) * (UinvL * BL * UL)) := by
            congr 1; calc UinvL * P * (BL * UL)
                = UinvL * P * (1 * BL * UL) := by simp
              _ = UinvL * P * ((UL * UinvL) * BL * UL) := by rw [hU1]
              _ = _ := by simp only [Matrix.mul_assoc]
  -- Extract the `(1, 1)` block `P11 : Matrix (Fin d) (Fin d) L` and show `AL * P11 = t • (P11 * AL)`!
  let P11 : Matrix (Fin d) (Fin d) L := Matrix.of fun a b => P' (eIdx (Sum.inl a)) (eIdx (Sum.inl b))
  let P12 : Matrix (Fin d) (Fin m) L := Matrix.of fun a b => P' (eIdx (Sum.inl a)) (eIdx (Sum.inr b))
  let P21 : Matrix (Fin m) (Fin d) L := Matrix.of fun a b => P' (eIdx (Sum.inr a)) (eIdx (Sum.inl b))
  have hD_mul_L : ∀ i j, (DblkL * P') i j =
      match eIdx.symm i with
      | Sum.inl a => ∑ r : Fin d, AL a r * P' (eIdx (Sum.inl r)) j
      | Sum.inr _ => 0 := fun i j => by
    rw [Matrix.mul_apply, ← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
    cases hi : eIdx.symm i with
    | inl a =>
        have hz : ∑ q : Fin m, DblkL i (eIdx (Sum.inr q)) * P' (eIdx (Sum.inr q)) j = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [DblkL, Dblk, hi]
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun r _ => by simp [DblkL, Dblk, AL, hi]
    | inr b =>
        have h1 : ∑ r : Fin d, DblkL i (eIdx (Sum.inl r)) * P' (eIdx (Sum.inl r)) j = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [DblkL, Dblk, hi]
        have h2 : ∑ q : Fin m, DblkL i (eIdx (Sum.inr q)) * P' (eIdx (Sum.inr q)) j = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [DblkL, Dblk, hi]
        rw [h1, h2, add_zero]
  have hmul_D_R : ∀ i j, (P' * DblkL) i j =
      match eIdx.symm j with
      | Sum.inl b => ∑ r : Fin d, P' i (eIdx (Sum.inl r)) * AL r b
      | Sum.inr _ => 0 := fun i j => by
    rw [Matrix.mul_apply, ← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
    cases hj : eIdx.symm j with
    | inl b =>
        have hz : ∑ q : Fin m, P' i (eIdx (Sum.inr q)) * DblkL (eIdx (Sum.inr q)) j = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [DblkL, Dblk, hj]
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun r _ => by simp [DblkL, Dblk, AL, hj]
    | inr b =>
        have h1 : ∑ r : Fin d, P' i (eIdx (Sum.inl r)) * DblkL (eIdx (Sum.inl r)) j = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [DblkL, Dblk, hj]
        have h2 : ∑ q : Fin m, P' i (eIdx (Sum.inr q)) * DblkL (eIdx (Sum.inr q)) j = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [DblkL, Dblk, hj]
        rw [h1, h2, add_zero]
  have hA_invL : AinvL * AL = 1 := by
    have := congrArg (Matrix.map · ι) hAinvA
    simpa [AinvL, AL, Matrix.map_mul, Matrix.map_one] using this
  have hA_invR : AL * AinvL = 1 := by
    have := congrArg (Matrix.map · ι) hAAinv
    simpa [AinvL, AL, Matrix.map_mul, Matrix.map_one] using this
  have hP12_zero : P12 = 0 := by
    have hmul : AL * P12 = 0 := Matrix.ext fun a b => by
      have h := congrFun (congrFun hD_comm (eIdx (Sum.inl a))) (eIdx (Sum.inr b))
      rw [hD_mul_L, Matrix.smul_apply, smul_eq_mul, hmul_D_R] at h
      simp only [Equiv.symm_apply_apply, mul_zero] at h
      simpa [P12, Matrix.mul_apply] using h
    have := congrArg (AinvL * ·) hmul
    rw [← Matrix.mul_assoc, hA_invL, Matrix.one_mul, Matrix.mul_zero] at this
    exact this
  have hP21_zero : P21 = 0 := by
    have hmul : P21 * AL = 0 := Matrix.ext fun a b => by
      have h := congrFun (congrFun hD_comm (eIdx (Sum.inr a))) (eIdx (Sum.inl b))
      rw [hD_mul_L, Matrix.smul_apply, smul_eq_mul, hmul_D_R] at h
      simp only [Equiv.symm_apply_apply] at h
      have hz : t * (P21 * AL) a b = 0 := by
        simpa [P21, Matrix.mul_apply] using h.symm
      exact (mul_eq_zero.mp hz).resolve_left ht_ne
    have := congrArg (· * AinvL) hmul
    rw [Matrix.mul_assoc, hA_invR, Matrix.mul_one, Matrix.zero_mul] at this
    exact this
  -- Kill `P11` via finite-dimensionality of `Matrix (Fin d) (Fin d) K` & `Transcendental K t`!
  have hP11_comm : AL * P11 = t • (P11 * AL) := Matrix.ext fun a b => by
    have h := congrFun (congrFun hD_comm (eIdx (Sum.inl a))) (eIdx (Sum.inl b))
    rw [hD_mul_L, Matrix.smul_apply, smul_eq_mul, hmul_D_R] at h
    simp only [Equiv.symm_apply_apply] at h
    simpa [P11, Matrix.mul_apply] using h
  have hP11_zero : P11 = 0 := by
    let conjK : Module.End K (Matrix (Fin d) (Fin d) K) :=
      { toFun := fun M => A * M * Ainv
        map_add' := fun M N => by rw [mul_add, add_mul]
        map_smul' := fun c M => by
          rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    let p : Polynomial K := conjK.charpoly
    have hp_ne : p ≠ 0 := (LinearMap.charpoly_monic conjK).ne_zero
    have hp_ann : Polynomial.aeval conjK p = 0 := LinearMap.aeval_self_charpoly conjK
    -- Map `p` to `L` and apply `∑ c_k AL^k * P11 * AinvL^k = (aeval t p) • P11 = 0`!
    have hpow : ∀ (k : ℕ), AL ^ k * P11 * AinvL ^ k = (t ^ k) • P11 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
          have h1 : AL * P11 * AinvL = t • P11 := by
            rw [hP11_comm, Matrix.smul_mul, Matrix.mul_assoc, hA_invR, mul_one]
          calc AL ^ (k + 1) * P11 * AinvL ^ (k + 1)
              = AL * (AL ^ k * P11 * AinvL ^ k) * AinvL := by
                  rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
            _ = (t ^ k) • (AL * P11 * AinvL) := by
                  rw [ih, Matrix.mul_smul, Matrix.smul_mul]
            _ = (t ^ (k + 1)) • P11 := by
                  rw [h1, smul_smul, pow_succ]
    have hpowK : ∀ (k : ℕ) (M : Matrix (Fin d) (Fin d) K),
        ((conjK ^ k) M) = A ^ k * M * Ainv ^ k := fun k => by
      induction k with
      | zero => intro M; simp
      | succ k ih =>
          intro M
          change (conjK ^ k) (A * M * Ainv) = _
          rw [ih, pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
    -- Expand `Polynomial.aeval conjK p` on basis matrices `Matrix.single r s 1`!
    have hconj_zero : ∀ r s : Fin d,
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (A ^ k * Matrix.single r s 1 * Ainv ^ k) = 0 := by
      intro r s
      have h0 : (Polynomial.aeval conjK p) (Matrix.single r s 1) = 0 := by rw [hp_ann]; rfl
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [LinearMap.smul_apply, hpowK]
    -- Linearly expand `P11 = ∑_{r, s} P11 r s • single r s 1`!
    have htot : (Polynomial.aeval t p) • P11 = 0 := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_smul]
      rw [show ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k • t ^ k) • P11 =
          ∑ k ∈ Finset.range (p.natDegree + 1), (algebraMap K L (p.coeff k) * t ^ k) • P11 from
        Finset.sum_congr rfl fun k _ => congrArg (· • P11) (Algebra.smul_def (p.coeff k) (t ^ k))]
      have h1 : ∑ k ∈ Finset.range (p.natDegree + 1), (algebraMap K L (p.coeff k) * t ^ k) • P11 =
          ∑ k ∈ Finset.range (p.natDegree + 1),
            algebraMap K L (p.coeff k) • (AL ^ k * P11 * AinvL ^ k) :=
        Finset.sum_congr rfl fun k _ => by rw [hpow k, smul_smul]
      rw [h1]
      have hP11_exp : P11 = ∑ r : Fin d, ∑ s : Fin d, P11 r s • (Matrix.single r s (1 : K)).map ι := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
          · simp
          · intro s _ hs; simp [hs]
        · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
      conv_lhs =>
        arg 2; ext k
        rw [hP11_exp, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hswap : ∑ k ∈ Finset.range (p.natDegree + 1),
          algebraMap K L (p.coeff k) • (AL ^ k * (∑ s : Fin d, P11 r s • (Matrix.single r s (1 : K)).map ι) * AinvL ^ k) =
          ∑ s : Fin d, P11 r s • ∑ k ∈ Finset.range (p.natDegree + 1),
            algebraMap K L (p.coeff k) • (AL ^ k * (Matrix.single r s (1 : K)).map ι * AinvL ^ k) := by
        have hstep : ∀ k, algebraMap K L (p.coeff k) •
            (AL ^ k * (∑ s : Fin d, P11 r s • (Matrix.single r s (1 : K)).map ι) * AinvL ^ k) =
            ∑ s : Fin d, P11 r s •
              (algebraMap K L (p.coeff k) • (AL ^ k * (Matrix.single r s (1 : K)).map ι * AinvL ^ k)) :=
          fun k => by
            rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
        rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => (Finset.smul_sum ..).symm
      rw [hswap]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hzK := congrArg (Matrix.map · ι) (hconj_zero r s)
      have hzL : ∑ k ∈ Finset.range (p.natDegree + 1),
          algebraMap K L (p.coeff k) • (AL ^ k * (Matrix.single r s (1 : K)).map ι * AinvL ^ k) = 0 := by
        rw [show (0 : Matrix (Fin d) (Fin d) L) = (0 : Matrix (Fin d) (Fin d) K).map ι by simp, ← hzK]
        have hpow_map : ∀ (M : Matrix (Fin d) (Fin d) K) (k : ℕ), (M.map ι) ^ k = (M ^ k).map ι :=
          fun M k => by
            induction k with
            | zero => simp [Matrix.map_one]
            | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
        ext i j
        simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul]
        exact Finset.sum_congr rfl fun k _ => by
          have h1' : AL ^ k * (Matrix.single r s (1 : K)).map ι * AinvL ^ k =
              (A ^ k * Matrix.single r s (1 : K) * Ainv ^ k).map ι := by
            rw [show AL = A.map ι from rfl, show AinvL = Ainv.map ι from rfl,
              hpow_map A k, hpow_map Ainv k, ← Matrix.map_mul, ← Matrix.map_mul]
          rw [h1', Matrix.map_apply]
      rw [hzL, smul_zero]
    have ht_ne' : Polynomial.aeval t p ≠ 0 := fun h0 => ht ⟨p, hp_ne, h0⟩
    exact (smul_eq_zero.mp htot).resolve_left ht_ne'
  -- Reconstruct `DblkL * P' = 0` and `P' * DblkL = 0`, then conjugate back!
  have hDP' : DblkL * P' = 0 := Matrix.ext fun i j => by
    rw [hD_mul_L]
    cases hi : eIdx.symm i with
    | inr _ => rfl
    | inl a =>
        cases hj : eIdx.symm j with
        | inl b =>
            have hjeq : j = eIdx (Sum.inl b) := by rw [← hj, eIdx.apply_symm_apply]
            rw [hjeq]; exact congrFun (congrFun (by rw [hP11_zero, mul_zero] : AL * P11 = 0) a) b
        | inr b =>
            have hjeq : j = eIdx (Sum.inr b) := by rw [← hj, eIdx.apply_symm_apply]
            rw [hjeq]; exact congrFun (congrFun (by rw [hP12_zero, Matrix.mul_zero] : AL * P12 = 0) a) b
  have hP'D : P' * DblkL = 0 := Matrix.ext fun i j => by
    rw [hmul_D_R]
    cases hj : eIdx.symm j with
    | inr _ => rfl
    | inl b =>
        cases hi : eIdx.symm i with
        | inl a =>
            have hieq : i = eIdx (Sum.inl a) := by rw [← hi, eIdx.apply_symm_apply]
            rw [hieq]; exact congrFun (congrFun (by rw [hP11_zero, Matrix.zero_mul] : P11 * AL = 0) a) b
        | inr a =>
            have hieq : i = eIdx (Sum.inr a) := by rw [← hi, eIdx.apply_symm_apply]
            rw [hieq]; exact congrFun (congrFun (by rw [hP21_zero, Matrix.zero_mul] : P21 * AL = 0) a) b
  have hU1 : UL * UinvL = 1 := by
    have := congrArg (Matrix.map · ι) hU_mul
    simpa [UL, UinvL, Matrix.map_mul, Matrix.map_one] using this
  have hU2 : UinvL * UL = 1 := by
    have := congrArg (Matrix.map · ι) hUinv_mul
    simpa [UL, UinvL, Matrix.map_mul, Matrix.map_one] using this
  have hB_eq : BL = UL * DblkL * UinvL := by
    have h1 : U * Dblk * Uinv = B := by
      rw [← hDblk_eq,
        show U * (Uinv * B * U) * Uinv = (U * Uinv) * B * (U * Uinv) by simp only [Matrix.mul_assoc],
        hU_mul, Matrix.one_mul, Matrix.mul_one]
    have := congrArg (Matrix.map · ι) h1
    simpa [UL, DblkL, UinvL, BL, Matrix.map_mul] using this.symm
  constructor
  · change BL * P = 0
    rw [hB_eq]
    calc (UL * DblkL * UinvL) * P = UL * (DblkL * (UinvL * P * UL)) * UinvL := by
            simp only [Matrix.mul_assoc, hU1, mul_one]
      _ = UL * (DblkL * P') * UinvL := rfl
      _ = 0 := by rw [hDP', Matrix.mul_zero, Matrix.zero_mul]
  · change P * BL = 0
    rw [hB_eq]
    calc P * (UL * DblkL * UinvL) = UL * ((UinvL * P * UL) * DblkL) * UinvL := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc UL UinvL, hU1, one_mul]
      _ = UL * (P' * DblkL) * UinvL := rfl
      _ = 0 := by rw [hP'D, Matrix.mul_zero, Matrix.zero_mul]

/-- **Theorem `3A-2(3)` (Single-Scalar Detuning TT-Free All-Rank Closure):**
    For ANY finite Eulerian TT-free digraph `G`, ANY arc-supported matrix `B` over a field `K`
    with `HasArcMatchingRank G B`, `HasArcMatchingRank G.rev B.transpose`, and
    `rank(B^2) = rank(B)`, and ANY transcendental scalar `t : L` over `K`, the detuned Sylvester
    map `(P, Q) ↦ P (I + t B) + (I + B) Q` is **injective on `L^A ⊕ L^A` at ALL ranks and ALL
    characteristics!** -/
theorem single_scalar_detuning_rank_eq_closure {n : ℕ} {K L : Type*}
    [Field K] [Field L] [Algebra K L]
    (G : OrientedDigraph n) (hEul : G.IsEulerian) (htt : G.IsTTFree)
    (B : Matrix (Fin n) (Fin n) K)
    (hBsupp : ∀ i j, G.adj i j = false → B i j = 0)
    (hB : HasArcMatchingRank G B) (hBt : HasArcMatchingRank G.rev B.transpose)
    (hrank : Module.finrank K (LinearMap.range ((B * B).mulVecLin)) =
      Module.finrank K (LinearMap.range B.mulVecLin))
    (t : L) (ht : Transcendental K t)
    (P Q : Matrix (Fin n) (Fin n) L)
    (hP : ∀ i j, G.adj i j = false → P i j = 0)
    (hQ : ∀ i j, G.adj i j = false → Q i j = 0)
    (hker : P * (1 + t • (B.map (algebraMap K L))) + (1 + (B.map (algebraMap K L))) * Q = 0) :
    P = 0 ∧ Q = 0 := by
  let BL : Matrix (Fin n) (Fin n) L := B.map (algebraMap K L)
  have hBLsupp : ∀ i j, G.adj i j = false → BL i j = 0 := fun i j h => by
    simp [BL, hBsupp i j h]
  obtain ⟨rfl, hcomm⟩ :=
    (ttFree_detuning_reduces_to_scaled_commutant G htt BL P Q t hBLsupp hP hQ).mp hker
  obtain ⟨hBP, hPB⟩ := scaled_commutant_rank_eq_forces_zero_mul B hrank t ht P hcomm
  have hBL_mr : HasArcMatchingRank G BL := fun k row col hrow hcol hm hdet0 => by
    have hmap : algebraMap K L (B.submatrix row col).det = (BL.submatrix row col).det := by
      rw [RingHom.map_det]; congr 1
    exact hB k row col hrow hcol hm ((RingHom.injective (algebraMap K L)) (by rw [hmap, hdet0, map_zero]))
  have hBLt_mr : HasArcMatchingRank G.rev BL.transpose := fun k row col hrow hcol hm hdet0 => by
    have hmap : algebraMap K L (B.transpose.submatrix row col).det =
        (BL.transpose.submatrix row col).det := by
      rw [RingHom.map_det]; congr 1
    exact hBt k row col hrow hcol hm ((RingHom.injective (algebraMap K L)) (by rw [hmap, hdet0, map_zero]))
  have hP0 : P = 0 := eulerian_degree_monotonicity_lemma G hEul BL BL P hBLsupp hBLsupp hBL_mr hBLt_mr hP hBP hPB
  exact ⟨hP0, by simp [hP0]⟩

/-- **Generic `RatFunc` Specialization (`Thm 3A-2(3)`):**
    Every Eulerian TT-free digraph whose generic arc matrix `B` satisfies `rank(B^2) = rank(B)`
    has injective single-scalar-detuned Sylvester map `(I + B, I + t B)` over `RatFunc K`! -/
theorem ttFree_rankEq_sylvester_injective {n : ℕ} (G : OrientedDigraph n)
    (hEul : G.IsEulerian) (htt : G.IsTTFree) (𝕜 : Type*) [Field 𝕜]
    (hrank :
      let K := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
      let B := (genericArcMat G 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)
      Module.finrank K (LinearMap.range ((B * B).mulVecLin)) =
        Module.finrank K (LinearMap.range B.mulVecLin)) :
    let K := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
    let L := RatFunc K
    let B : Matrix (Fin n) (Fin n) L :=
      ((genericArcMat G 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)).map (algebraMap K L)
    let t : L := RatFunc.X
    ∀ P Q : Matrix (Fin n) (Fin n) L,
      (∀ i j, G.adj i j = false → P i j = 0) →
      (∀ i j, G.adj i j = false → Q i j = 0) →
      P * (1 + t • B) + (1 + B) * Q = 0 → P = 0 ∧ Q = 0 := by
  intro K L B t P Q hP hQ hker
  let φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* K := algebraMap _ K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let BK : Matrix (Fin n) (Fin n) K := (genericArcMat G 𝕜).map φ
  have hBK_supp : ∀ i j, G.adj i j = false → BK i j = 0 := fun i j h => by
    simp [BK, genericArcMat, h]
  have hBK_mr : HasArcMatchingRank G BK := genericArcMat_hasArcMatchingRank G 𝕜 K φ hφ
  have hBKt_mr : HasArcMatchingRank G.rev BK.transpose := by
    have heq : BK.transpose = (genericArcMat G.rev 𝕜).map
        (φ.comp (MvPolynomial.rename Prod.swap).toRingHom) := by
      ext i j; simp only [BK, genericArcMat, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      by_cases hji : G.adj j i = true
      · have hr : G.rev.adj i j = true := hji
        simp [hji, hr, MvPolynomial.rename_X]
      · have hr : G.rev.adj i j ≠ true := hji
        simp [hji, hr]
    rw [heq]
    refine genericArcMat_hasArcMatchingRank G.rev 𝕜 K _ (hφ.comp ?_)
    exact MvPolynomial.rename_injective Prod.swap Prod.swap_bijective.injective
  have ht : Transcendental K t := fun ⟨p, hp, h0⟩ => by
    have h1 : Polynomial.aeval (RatFunc.X : RatFunc K) p = algebraMap (Polynomial K) (RatFunc K) p := by
      have hae := Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)) Polynomial.X p
      rw [IsScalarTower.coe_toAlgHom', RatFunc.algebraMap_X, Polynomial.aeval_X_left_apply] at hae
      exact hae
    rw [h1] at h0
    exact hp (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [h0, map_zero]))
  exact single_scalar_detuning_rank_eq_closure G hEul htt BK hBK_supp hBK_mr hBKt_mr hrank t ht P Q hP hQ hker

/-- **Corollary (`Thm 3A-2(3)` — All Cycle-Coverable / `Prop D1` Girth-6 / Regular TT-Free Digraphs):**
    If `G` is Eulerian, TT-free, and admits a directed cycle cover (`∃ σ : Perm (Fin n), ∀ i, G.adj (σ i) i`),
    then the detuned Sylvester map `(I + B, I + t B)` is **injective for ALL ranks and ALL characteristics**! -/
theorem ttFree_cycleCoverable_sylvester_injective {n : ℕ} (G : OrientedDigraph n)
    (hEul : G.IsEulerian) (htt : G.IsTTFree) (𝕜 : Type*) [Field 𝕜]
    (hcover : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, G.adj (σ i) i = true) :
    let K := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
    let L := RatFunc K
    let B : Matrix (Fin n) (Fin n) L :=
      ((genericArcMat G 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)).map (algebraMap K L)
    let t : L := RatFunc.X
    ∀ P Q : Matrix (Fin n) (Fin n) L,
      (∀ i j, G.adj i j = false → P i j = 0) →
      (∀ i j, G.adj i j = false → Q i j = 0) →
      P * (1 + t • B) + (1 + B) * Q = 0 → P = 0 ∧ Q = 0 := by
  refine ttFree_rankEq_sylvester_injective G hEul htt 𝕜 ?_
  intro K BK
  have hmr : HasArcMatchingRank G BK :=
    genericArcMat_hasArcMatchingRank G 𝕜 K _ (IsFractionRing.injective _ _)
  have hdet : BK.det ≠ 0 := by
    simpa [Matrix.submatrix_id_id] using hmr n id id Function.injective_id Function.injective_id hcover
  have hdet2 : (BK * BK).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdet hdet
  have hsurj1 : Function.Surjective BK.mulVecLin := fun y =>
    ⟨BK⁻¹.mulVec y, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]⟩
  have hsurj2 : Function.Surjective (BK * BK).mulVecLin := fun y =>
    ⟨(BK * BK)⁻¹.mulVec y, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet2), Matrix.one_mulVec]⟩
  rw [LinearMap.range_eq_top.mpr hsurj1, LinearMap.range_eq_top.mpr hsurj2]

end DATG.Capstone
