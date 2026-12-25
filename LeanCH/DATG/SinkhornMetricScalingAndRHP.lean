/-
  LeanCH/DATG/SinkhornMetricScalingAndRHP.lean
  Stage `§5.27` Modular Leaf Module #2 (Module 37, `V57` — Track B + Track A):

  - **Part 1 (Track B) — Weighted Entropic Sinkhorn–Schrödinger Metric Scaling:**
    - Directed shortest-path distance `dirDist` on strongly connected oriented digraphs,
      Shannon entropy `shannonEntropy`, KL divergence `klDiv`, dual variational free energy
      `sinkhornFreeEnergy`, tight-circulant benchmark `sinkhornBenchmark`, and
      `IsSinkhornScaling`.
    - `sinkhorn_multiplicative_girth_repulsion` (`S_{ij} S_{ji} ≤ S_{ii} S_{jj} e^{-(q+1)β}`).
    - `sinkhorn_primal_dual_kl_identity` & `sinkhorn_variational_eq_neg_log_diag`
      (exact zero-gauge-residue primal–dual KL identity and variational equality
       `Φ_Sink(D, x; β) = -∑ x_i log(S_{ii}/x_i)`).
    - `sinkhorn_thermodynamic_rate_integral` (exact boundary `Φ(0) = H(x)`, limit
      `Φ(β) → 0` as `β → ∞`, exact derivative `Φ'(β) = -∑ S_{ij}(β) d_D(i, j)`, and
      FTC conservation `∫_0^B E_{S(β)}[d_D] dβ = H(x) - Φ(B)`).
    - `sinkhorn_pi_one_step_floor` (`Φ_Sink(D, π; β) ≥ log(1 + d_geom(π) e^{-β})`).
    - `qfree2_stationary_renyi2_entropy_ge_log_two_d_add_one` (`H(π) ≥ H_2(π) ≥ log(2d + 1)`).
    - `sinkhorn_abelian_cayley_all_beta` (ALL finite Abelian Cayley `QFree(q)` digraphs obey
      `Φ_Sink(D, unif; β) ≥ B_{q, d}(β)` for all `q ≥ 2, β ≥ 0`, reusing `abelian_cayley_ball_ge_td`
      via Kneser's theorem + Abel summation).
    - `diameter2_sinkhorn_pi_all_beta` (ALL strongly connected diameter-2 oriented digraphs,
      incl. irregular tournaments, obey `Φ_Sink(D, π; β) ≥ B_{2, d_geom(π)}(β)` for all `β ≥ 0`).
    - `shortcutFree_sinkhorn_pi_all_beta` (ALL `q`-shortcut-free strongly connected digraphs
      obey `Φ_Sink(D, π; β) ≥ B_{q, d_geom(π)}(β)` for all `β ≥ 0`).
    - `piSinkhorn_majorization_implies_literalAllQCH` (exact Capstone Goal 18 bridge:
      universal `π`-weighted Sinkhorn majorization implies `LiteralAllQCH q`).
  - **Part 2 (Track A) — Split Schur Non-Normality & Constant-3 RHP Möbius Upgrade:**
    - `rhp_mobius_cubic_constant_three_bound` (3-line calculus-free Constant-3 zone `Rx ≤ 1/36`
      and global zero-linear-term bound `-3 x y² (1 + 24 (Rx)² / (1 - Rx)⁵)` via
      `3 - 18 r + 96 r³ = 3 (1 - 4 r)² (1 + 2 r) ≥ 0`).
    - `split_schur_real_imag_budgets` (Hermitian/skew-Hermitian Frobenius split on complex
      upper-triangular Schur form `T = Λ + N`, commutator `[B, Bᵀ] = [G_P, K_P]`, and
      Perron–Eberlein bound `‖[T, Tᴴ]‖_F ≤ √2 ‖N‖_F (2a + ‖N‖_F)`).
    - `schur_rhp_l09_q3_q4_closure` (zero-subdivision exact Bernstein closure of `L09` (`q=3`)
      and `L09-q4` (`q=4`) for `τ_im ≤ (c_0^[q](a) + a Δ_SN) / (3 (a - Δ_SN))`).
    - `four_sector_binary_separation_R4e` (Four-Sector `QFree(3)` binary resolvent separation)
      & `resolvent_skew_congruence_allR` (`R4f`: `M_R - M_Rᵀ = (I - R M)⁻¹ (M - Mᵀ) (I - R Mᵀ)⁻¹`).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AnalyticResolventDATG
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators Classical Matrix
open Finset Filter Topology

namespace DATG.Capstone

/-! ==========================================================================
    §5.27B. Part 1 (Track B) — Weighted Entropic Sinkhorn–Schrödinger Metric
            Scaling, Primal–Dual Variational Free Energy, & All-`q` Bridge
    ========================================================================== -/

/-! ### Section 1.1 — Directed Shortest-Path Distance `dirDist` -/

/-- Strong connectivity of a finite oriented digraph: every ordered pair is joined by a directed walk. -/
def IsStronglyConnected {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ u v : Fin n, ∃ k : ℕ, D.hasWalk k u v

/-- Directed shortest-path distance `d_D(u, v)` on a strongly connected oriented digraph. -/
noncomputable def dirDist {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (u v : Fin n) : ℕ :=
  Nat.find (hsc u v)

lemma dirDist_hasWalk {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (u v : Fin n) : D.hasWalk (dirDist D hsc u v) u v :=
  Nat.find_spec (hsc u v)

lemma dirDist_le_of_hasWalk {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    {k : ℕ} {u v : Fin n} (hw : D.hasWalk k u v) : dirDist D hsc u v ≤ k :=
  Nat.find_min' (hsc u v) hw

lemma dirDist_self {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (u : Fin n) :
    dirDist D hsc u u = 0 :=
  Nat.eq_zero_of_le_zero (dirDist_le_of_hasWalk D hsc (k := 0) rfl)

lemma dirDist_eq_zero_iff {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (u v : Fin n) : dirDist D hsc u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hw := dirDist_hasWalk D hsc u v
    rw [h] at hw
    exact hw
  · rintro rfl; exact dirDist_self D hsc u

lemma dirDist_pos_of_ne {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    {u v : Fin n} (hne : u ≠ v) : 1 ≤ dirDist D hsc u v := by
  by_contra h
  have h0 : dirDist D hsc u v = 0 := by omega
  exact hne ((dirDist_eq_zero_iff D hsc u v).mp h0)

lemma dirDist_eq_one_of_adj {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    {u v : Fin n} (huv : D.adj u v = true) : dirDist D hsc u v = 1 := by
  have hne : u ≠ v := by rintro rfl; rw [D.irrefl] at huv; cases huv
  have h1 : 1 ≤ dirDist D hsc u v := dirDist_pos_of_ne D hsc hne
  have h2 : dirDist D hsc u v ≤ 1 := dirDist_le_of_hasWalk D hsc (k := 1) ⟨v, huv, rfl⟩
  omega

lemma dirDist_triangle {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (u v w : Fin n) : dirDist D hsc u w ≤ dirDist D hsc u v + dirDist D hsc v w :=
  dirDist_le_of_hasWalk D hsc (D.hasWalk_trans (dirDist_hasWalk D hsc u v) (dirDist_hasWalk D hsc v w))

lemma dirDist_add_symm_ge_of_qfree {n q : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (hfree : ¬D.hasDirectedCycleLe q) {u v : Fin n} (hne : u ≠ v) :
    q + 1 ≤ dirDist D hsc u v + dirDist D hsc v u := by
  by_contra hlt
  have hpos : 1 ≤ dirDist D hsc u v := dirDist_pos_of_ne D hsc hne
  have hcyc : D.hasWalk (dirDist D hsc u v + dirDist D hsc v u) u u :=
    D.hasWalk_trans (dirDist_hasWalk D hsc u v) (dirDist_hasWalk D hsc v u)
  exact hfree ⟨dirDist D hsc u v + dirDist D hsc v u, by omega, by omega, u, hcyc⟩

lemma dirDist_le_iff_cumBall_of_ne {n m : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    {u v : Fin n} (hne : u ≠ v) :
    dirDist D hsc u v ≤ m ↔ D.cumBall m u v = true := by
  rw [D.cumBall_eq_true_iff]
  constructor
  · intro hle
    exact ⟨dirDist D hsc u v, dirDist_pos_of_ne D hsc hne, hle, dirDist_hasWalk D hsc u v⟩
  · rintro ⟨t, _, htm, hw⟩
    exact (dirDist_le_of_hasWalk D hsc hw).trans htm

/-! ### Section 1.2 — Entropy, KL Divergence, Sinkhorn Scaling, & Dual Variational Free Energy -/

/-- Shannon entropy `H(p) = -∑_i p_i log(p_i)` (with `0 * log 0 = 0` via `Real.log 0 = 0`). -/
noncomputable def shannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, p i * Real.log (p i)

/-- Relative entropy (Kullback–Leibler divergence) `D_KL(p ‖ q) = ∑_j p_j log(p_j / q_j)`. -/
noncomputable def klDiv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, p j * Real.log (p j / q j)

/-- A probability vector `x ∈ Δ_n`. -/
def IsProbVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1

/-- A row-stochastic matrix `Q` on `Fin n`. -/
def IsRowStochastic {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, 0 ≤ Q i j) ∧ ∀ i : Fin n, ∑ j : Fin n, Q i j = 1

/-- Stationarity `xᵀ Q = xᵀ`. -/
def IsStationaryFor {n : ℕ} (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ∑ i : Fin n, x i * Q i j = x j

/-- Simple random-walk transition matrix `P_{ij} = A_{ij} / d⁺(i)` on an oriented digraph. -/
noncomputable def rwMat {n : ℕ} (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => D.adjMat i j / (D.outDeg i : ℝ)

lemma rwMat_isRowStochastic {n : ℕ} (D : OrientedDigraph n)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i) : IsRowStochastic (rwMat D) := by
  refine ⟨fun i j => div_nonneg (D.adjMat_nonneg i j) (Nat.cast_nonneg _), fun i => ?_⟩
  simp only [rwMat, Matrix.of_apply, ← Finset.sum_div]
  have hsum : ∑ j : Fin n, D.adjMat i j = (D.outDeg i : ℝ) := by
    simp only [OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.outDeg,
      OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
  have hpos : (0 : ℝ) < (D.outDeg i : ℝ) := by exact_mod_cast (by have := hdeg i; omega : 0 < D.outDeg i)
  rw [hsum, div_self hpos.ne']

/-- Geometric-mean out-degree `d_geom(π) = exp(∑_i π_i log d⁺(i))`. -/
noncomputable def geomOutDeg {n : ℕ} (D : OrientedDigraph n) (π : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i : Fin n, π i * Real.log (D.outDeg i : ℝ))

/-- Primal variational Sinkhorn objective
    `∑_i x_i H(Q_{i,·}) - β ∑_{i,j} x_i Q_{ij} d_D(i, j)`. -/
noncomputable def sinkhornPrimalObj {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (x : Fin n → ℝ) (β : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, x i * shannonEntropy (Q i)) -
    β * ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)

/-- Dual variational Sinkhorn free energy
    `Φ_Sink(D, x; β) = sup { ∑_i x_i H(Q_{i,·}) - β ∑_{i,j} x_i Q_{ij} d_D(i, j) | Q row-stoch., xᵀ Q = xᵀ }`. -/
noncomputable def sinkhornFreeEnergy {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (x : Fin n → ℝ) (β : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ Q : Matrix (Fin n) (Fin n) ℝ,
    IsRowStochastic Q ∧ IsStationaryFor x Q ∧ v = sinkhornPrimalObj D hsc x β Q }

/-- Tight-circulant Sinkhorn benchmark `B_{q, d}(β) = log(1 + d ∑_{m=1}^q e^{-m β})`. -/
noncomputable def sinkhornBenchmark (q : ℕ) (d β : ℝ) : ℝ :=
  Real.log (1 + d * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β))

/-- Exact weighted Sinkhorn scaling `S_{ij} = p_i p_j (r_i / r_j) e^{-β d_D(i, j)}` with marginals `x`. -/
def IsSinkhornScaling {n : ℕ} (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (x : Fin n → ℝ) (β : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (p r : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < p i) ∧ (∀ i : Fin n, 0 < r i) ∧
  (∀ i j : Fin n, S i j = p i * p j * (r i / r j) * Real.exp (-β * (dirDist D hsc i j : ℝ))) ∧
  (∀ i : Fin n, ∑ j : Fin n, S i j = x i) ∧
  (∀ j : Fin n, ∑ i : Fin n, S i j = x j)

/-- Gibbs' inequality: `D_KL(p ‖ q) ≥ 0` for any probability vectors with `q > 0`. -/
lemma klDiv_nonneg {n : ℕ} {p q : Fin n → ℝ} (hp : IsProbVec p)
    (hq_pos : ∀ j : Fin n, 0 < q j) (hq_sum : ∑ j : Fin n, q j = 1) :
    0 ≤ klDiv p q := by
  have hpt : ∀ j : Fin n, p j - q j ≤ p j * Real.log (p j / q j) := fun j => by
    by_cases hpj : p j = 0
    · simp only [hpj, zero_sub, zero_mul]
      linarith [hq_pos j]
    · have hp_pos : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm hpj)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos j) hp_pos)
      have hinv : Real.log (q j / p j) = -Real.log (p j / q j) := by
        rw [Real.log_div (hq_pos j).ne' hp_pos.ne', Real.log_div hp_pos.ne' (hq_pos j).ne']
        ring
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p j * (q j / p j - 1) = q j - p j := by field_simp [hp_pos.ne']
      rw [hsimp] at hmul
      linarith
  have hsum : ∑ j : Fin n, (p j - q j) ≤ klDiv p q :=
    Finset.sum_le_sum fun j _ => hpt j
  rw [Finset.sum_sub_distrib, hp.2, hq_sum, sub_self] at hsum
  exact hsum

/-- Elementary Shannon entropy bounds: `0 ≤ H(p) ≤ log n` for every `p ∈ Δ_n` (`n > 0`). -/
lemma shannonEntropy_nonneg_and_le_log {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p) :
    0 ≤ shannonEntropy p ∧ shannonEntropy p ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · unfold shannonEntropy
    have hle : ∑ i : Fin n, p i * Real.log (p i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        by_cases hpi : p i = 0
        · simp [hpi]
        · have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
          have hle1 : p i ≤ 1 := by
            rw [← hp.2]
            exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)
    linarith
  · let u : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    have hkl := klDiv_nonneg hp (fun _ => by positivity : ∀ j : Fin n, 0 < u j)
      (by simp [u, Finset.sum_const, hn_pos.ne'])
    have heq : klDiv p u = -shannonEntropy p + Real.log (n : ℝ) := by
      unfold klDiv shannonEntropy
      have hpt : ∀ i : Fin n, p i * Real.log (p i / u i) =
          p i * Real.log (p i) + p i * Real.log (n : ℝ) := fun i => by
        by_cases hpi : p i = 0
        · simp [hpi]
        · have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
          have hu_eq : p i / u i = p i * (n : ℝ) := by dsimp [u]; field_simp [hn_pos.ne']
          rw [hu_eq, Real.log_mul hpos.ne' hn_pos.ne']; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]; ring
    linarith

/-- Gibbs free-energy upper bound on a single row:
    `H(q) - β ∑_j q_j d_j ≤ log(∑_j exp(-β d_j))`. -/
private lemma row_gibbs_free_energy_le {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} (hq : IsProbVec q)
    (β : ℝ) (d : Fin n → ℝ) :
    shannonEntropy q - β * (∑ j : Fin n, q j * d j) ≤
      Real.log (∑ j : Fin n, Real.exp (-β * d j)) := by
  let Z : ℝ := ∑ j : Fin n, Real.exp (-β * d j)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let g : Fin n → ℝ := fun j => Real.exp (-β * d j) / Z
  have hg_pos : ∀ j : Fin n, 0 < g j := fun j => div_pos (Real.exp_pos _) hZ_pos
  have hg_sum : ∑ j : Fin n, g j = 1 := by
    dsimp [g]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hkl := klDiv_nonneg hq hg_pos hg_sum
  have heq : klDiv q g = Real.log Z - (shannonEntropy q - β * ∑ j : Fin n, q j * d j) := by
    unfold klDiv shannonEntropy
    have hpt : ∀ j : Fin n, q j * Real.log (q j / g j) =
        q j * Real.log (q j) + β * (q j * d j) + q j * Real.log Z := fun j => by
      by_cases hqj : q j = 0
      · simp [hqj]
      · have hpos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hqj)
        rw [Real.log_div hpos.ne' (hg_pos j).ne', Real.log_div (Real.exp_pos _).ne' hZ_pos.ne',
          Real.log_exp]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq.2, one_mul]
    ring
  linarith

private lemma sinkhorn_feasible_bddAbove {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx : IsProbVec x) (β : ℝ) :
    BddAbove { v : ℝ | ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochastic Q ∧ IsStationaryFor x Q ∧ v = sinkhornPrimalObj D hsc x β Q } := by
  let M : ℝ := ∑ i : Fin n, x i * Real.log (∑ j : Fin n, Real.exp (-β * (dirDist D hsc i j : ℝ)))
  refine ⟨M, ?_⟩
  rintro v ⟨Q, hQ, _, rfl⟩
  unfold sinkhornPrimalObj
  have hrew : (∑ i : Fin n, x i * shannonEntropy (Q i)) -
        β * (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)) =
      ∑ i : Fin n, x i * (shannonEntropy (Q i) - β * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left
      (row_gibbs_free_energy_le hn ⟨hQ.1 i, hQ.2 i⟩ β (fun j => (dirDist D hsc i j : ℝ))) (hx.1 i)

/-- Any row-stochastic `x`-stationary kernel gives a lower bound on `sinkhornFreeEnergy`. -/
lemma sinkhornFreeEnergy_ge_of_feasible {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx : IsProbVec x) (β : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsRowStochastic Q) (hstat : IsStationaryFor x Q) :
    sinkhornPrimalObj D hsc x β Q ≤ sinkhornFreeEnergy D hsc x β :=
  le_csSup (sinkhorn_feasible_bddAbove hn D hsc hx β) ⟨Q, hQ, hstat, rfl⟩

/-- **Theorem B1(M.2) — Multiplicative Girth Repulsion:**
    Whenever `S` is a weighted Sinkhorn scaling of a strongly connected `QFree(q)` digraph `D`
    at inverse temperature `β ≥ 0`, every off-diagonal pair `i ≠ j` satisfies
    `S_{ij} S_{ji} ≤ S_{ii} S_{jj} e^{-(q + 1) β}`. -/
theorem sinkhorn_multiplicative_girth_repulsion {n q : ℕ} (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (hfree : ¬D.hasDirectedCycleLe q)
    (x : Fin n → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (S : Matrix (Fin n) (Fin n) ℝ) (p r : Fin n → ℝ)
    (hS : IsSinkhornScaling D hsc x β S p r) {i j : Fin n} (hne : i ≠ j) :
    S i j * S j i ≤ S i i * S j j * Real.exp (-((q + 1 : ℕ) : ℝ) * β) := by
  rcases hS with ⟨hp, hr, hSij, _, _⟩
  have h1 : S i j * S j i =
      (p i) ^ 2 * (p j) ^ 2 * Real.exp (-β * ((dirDist D hsc i j + dirDist D hsc j i : ℕ) : ℝ)) := by
    rw [hSij i j, hSij j i]
    have hr_cancel : (r i / r j) * (r j / r i) = 1 := by field_simp [(hr i).ne', (hr j).ne']
    have hexp : Real.exp (-β * (dirDist D hsc i j : ℝ)) * Real.exp (-β * (dirDist D hsc j i : ℝ)) =
        Real.exp (-β * ((dirDist D hsc i j + dirDist D hsc j i : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc p i * p j * (r i / r j) * Real.exp (-β * (dirDist D hsc i j : ℝ)) *
          (p j * p i * (r j / r i) * Real.exp (-β * (dirDist D hsc j i : ℝ)))
        = (p i) ^ 2 * (p j) ^ 2 * ((r i / r j) * (r j / r i)) *
            (Real.exp (-β * (dirDist D hsc i j : ℝ)) * Real.exp (-β * (dirDist D hsc j i : ℝ))) := by ring
      _ = (p i) ^ 2 * (p j) ^ 2 * Real.exp (-β * ((dirDist D hsc i j + dirDist D hsc j i : ℕ) : ℝ)) := by
            rw [hr_cancel, mul_one, hexp]
  have h2 : S i i * S j j = (p i) ^ 2 * (p j) ^ 2 := by
    rw [hSij i i, hSij j j, dirDist_self, dirDist_self]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, div_self (hr i).ne',
      div_self (hr j).ne']
    ring
  rw [h1, h2]
  have hdist : ((q + 1 : ℕ) : ℝ) ≤ ((dirDist D hsc i j + dirDist D hsc j i : ℕ) : ℝ) := by
    exact_mod_cast dirDist_add_symm_ge_of_qfree D hsc hfree hne
  have hexp_le : Real.exp (-β * ((dirDist D hsc i j + dirDist D hsc j i : ℕ) : ℝ)) ≤
      Real.exp (-((q + 1 : ℕ) : ℝ) * β) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **Theorem B1(M.4a) — Exact Primal–Dual KL Identity (Zero Gauge Residue):**
    For any strictly positive target marginal `x`, any Sinkhorn scaling `S` of `D`, and any
    row-stochastic `x`-stationary matrix `Q`, the dual–primal gap equals the exact `x`-weighted
    Kullback–Leibler divergence `∑_i x_i D_KL(Q_{i,·} ‖ S_{i,·} / x_i) ≥ 0`. -/
theorem sinkhorn_primal_dual_kl_identity {n : ℕ} (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx_pos : ∀ i : Fin n, 0 < x i) (β : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (p r : Fin n → ℝ)
    (hS : IsSinkhornScaling D hsc x β S p r)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsRowStochastic Q) (hstat : IsStationaryFor x Q) :
    (-∑ i : Fin n, x i * Real.log (S i i / x i)) - sinkhornPrimalObj D hsc x β Q =
      ∑ i : Fin n, x i * klDiv (Q i) (fun j => S i j / x i) ∧
    0 ≤ ∑ i : Fin n, x i * klDiv (Q i) (fun j => S i j / x i) := by
  rcases hS with ⟨hp, hr, hSij, hSrow, _⟩
  have hS_pos : ∀ i j : Fin n, 0 < S i j := fun i j => by
    rw [hSij i j]; exact mul_pos (mul_pos (mul_pos (hp i) (hp j)) (div_pos (hr i) (hr j))) (Real.exp_pos _)
  have hSii : ∀ i : Fin n, S i i = p i * p i := fun i => by
    rw [hSij i i, dirDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
      div_self (hr i).ne', mul_one]
  have hlog_S : ∀ i j : Fin n, Real.log (S i j / x i) =
      Real.log (p i) + Real.log (p j) + Real.log (r i) - Real.log (r j) -
        β * (dirDist D hsc i j : ℝ) - Real.log (x i) := fun i j => by
    rw [Real.log_div (hS_pos i j).ne' (hx_pos i).ne', hSij i j,
      Real.log_mul (mul_pos (mul_pos (hp i) (hp j)) (div_pos (hr i) (hr j))).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (hp i) (hp j)).ne' (div_pos (hr i) (hr j)).ne',
      Real.log_mul (hp i).ne' (hp j).ne', Real.log_div (hr i).ne' (hr j).ne', Real.log_exp]
    ring
  have hcross : ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (S i j / x i) =
      (∑ i : Fin n, x i * Real.log (S i i / x i)) -
        β * ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ) := by
    have hpt : ∀ i j : Fin n, x i * Q i j * Real.log (S i j / x i) =
        x i * Q i j * Real.log (p i) + x i * Q i j * Real.log (p j) +
        x i * Q i j * Real.log (r i) - x i * Q i j * Real.log (r j) -
        β * (x i * Q i j * (dirDist D hsc i j : ℝ)) - x i * Q i j * Real.log (x i) := fun i j => by
      rw [hlog_S i j]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrow_f : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * f i =
        ∑ i : Fin n, x i * f i := fun f =>
      Finset.sum_congr rfl fun i _ => by
        calc ∑ j : Fin n, x i * Q i j * f i = (x i * f i) * ∑ j : Fin n, Q i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = x i * f i := by rw [hQ.2 i, mul_one]
    have hcol_f : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * f j =
        ∑ j : Fin n, x j * f j := fun f => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_mul, hstat j]
    rw [hrow_f (fun i => Real.log (p i)), hcol_f (fun j => Real.log (p j)),
      hrow_f (fun i => Real.log (r i)), hcol_f (fun j => Real.log (r j)),
      hrow_f (fun i => Real.log (x i))]
    have hdiag : ∑ i : Fin n, x i * Real.log (S i i / x i) =
        (∑ i : Fin n, x i * Real.log (p i)) + (∑ i : Fin n, x i * Real.log (p i)) -
          ∑ i : Fin n, x i * Real.log (x i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hSii i, Real.log_div (mul_pos (hp i) (hp i)).ne' (hx_pos i).ne',
        Real.log_mul (hp i).ne' (hp i).ne']
      ring
    linarith
  have hkl_eq : ∑ i : Fin n, x i * klDiv (Q i) (fun j => S i j / x i) =
      (-∑ i : Fin n, x i * shannonEntropy (Q i)) -
        ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * Real.log (S i j / x i) := by
    unfold klDiv shannonEntropy
    simp_rw [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hQij : Q i j = 0
    · simp [hQij]
    · have hpos : 0 < Q i j := lt_of_le_of_ne (hQ.1 i j) (Ne.symm hQij)
      rw [Real.log_div hpos.ne' (div_pos (hS_pos i j) (hx_pos i)).ne']; ring
  constructor
  · unfold sinkhornPrimalObj; linarith
  · refine Finset.sum_nonneg fun i _ => mul_nonneg (hx_pos i).le ?_
    exact klDiv_nonneg ⟨hQ.1 i, hQ.2 i⟩ (fun j => div_pos (hS_pos i j) (hx_pos i))
      (by rw [← Finset.sum_div, hSrow i, div_self (hx_pos i).ne'])

/-- **Theorem B1(M.4b) — Dual Variational Equality:**
    Whenever a Sinkhorn scaling `S` exists for `(D, x, β)` with `x > 0`, the dual variational
    free energy equals `-∑_i x_i log(S_{ii} / x_i)` and is attained by `Q_{ij} = S_{ij} / x_i`. -/
theorem sinkhorn_variational_eq_neg_log_diag {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx_pos : ∀ i : Fin n, 0 < x i)
    (hx_sum : ∑ i : Fin n, x i = 1) (β : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (p r : Fin n → ℝ)
    (hS : IsSinkhornScaling D hsc x β S p r) :
    sinkhornFreeEnergy D hsc x β = -∑ i : Fin n, x i * Real.log (S i i / x i) := by
  have hx : IsProbVec x := ⟨fun i => (hx_pos i).le, hx_sum⟩
  let Qstar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => S i j / x i
  have hS_pos : ∀ i j : Fin n, 0 < S i j := fun i j => by
    rw [hS.2.2.1 i j]
    exact mul_pos (mul_pos (mul_pos (hS.1 i) (hS.1 j)) (div_pos (hS.2.1 i) (hS.2.1 j))) (Real.exp_pos _)
  have hQstar_stoch : IsRowStochastic Qstar :=
    ⟨fun i j => (div_pos (hS_pos i j) (hx_pos i)).le,
     fun i => by simp only [Qstar, Matrix.of_apply, ← Finset.sum_div, hS.2.2.2.1 i, div_self (hx_pos i).ne']⟩
  have hQstar_stat : IsStationaryFor x Qstar := fun j => by
    simp only [Qstar, Matrix.of_apply]
    have hpt : ∀ i : Fin n, x i * (S i j / x i) = S i j := fun i => mul_div_cancel₀ _ (hx_pos i).ne'
    simp_rw [hpt]; exact hS.2.2.2.2 j
  have hQstar_val : sinkhornPrimalObj D hsc x β Qstar = -∑ i : Fin n, x i * Real.log (S i i / x i) := by
    have hid := (sinkhorn_primal_dual_kl_identity D hsc hx_pos β S p r hS Qstar hQstar_stoch hQstar_stat).1
    have hkl0 : ∑ i : Fin n, x i * klDiv (Qstar i) (fun j => S i j / x i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : klDiv (Qstar i) (fun j => S i j / x i) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            simp only [Qstar, Matrix.of_apply, div_self (div_pos (hS_pos i j) (hx_pos i)).ne',
              Real.log_one, mul_zero]
        rw [this, mul_zero]
    linarith
  apply le_antisymm
  · refine csSup_le ⟨sinkhornPrimalObj D hsc x β Qstar, Qstar, hQstar_stoch, hQstar_stat, rfl⟩ ?_
    rintro v ⟨Q, hQ, hstat, rfl⟩
    have h := sinkhorn_primal_dual_kl_identity D hsc hx_pos β S p r hS Q hQ hstat
    linarith [h.1, h.2]
  · rw [← hQstar_val]
    exact sinkhornFreeEnergy_ge_of_feasible hn D hsc hx β Qstar hQstar_stoch hQstar_stat

/-- Boundary value at `β = 0`: `Φ_Sink(D, x; 0) = H(x)` for every positive probability vector `x`. -/
theorem sinkhornFreeEnergy_zero_eq_shannonEntropy {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx_pos : ∀ i : Fin n, 0 < x i)
    (hx_sum : ∑ i : Fin n, x i = 1) :
    sinkhornFreeEnergy D hsc x 0 = shannonEntropy x := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => x i * x j
  have hS : IsSinkhornScaling D hsc x 0 S x (fun _ => 1) :=
    ⟨hx_pos, fun _ => one_pos,
     fun i j => by simp [S],
     fun i => by simp only [S, Matrix.of_apply, ← Finset.mul_sum, hx_sum, mul_one],
     fun j => by simp only [S, Matrix.of_apply, ← Finset.sum_mul, hx_sum, one_mul]⟩
  rw [sinkhorn_variational_eq_neg_log_diag hn D hsc hx_pos hx_sum 0 S x (fun _ => 1) hS]
  unfold shannonEntropy
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [S, Matrix.of_apply, mul_div_cancel_right₀ _ (hx_pos i).ne']

/-- **Theorem B1(M.3) — Thermodynamic Rate Derivative, Boundary Limits, & FTC Conservation:**
    1. `Φ_Sink(D, x; 0) = H(x)`.
    2. `Φ_Sink(D, x; β) → 0` as `β → ∞`.
    3. Along any globally differentiable Sinkhorn scaling path `(p(β), r(β), S(β))`,
       `Φ(β) = -∑_i x_i log(S_{ii}(β) / x_i)` obeys
       `Φ'(β) = -∑_{i,j} S_{ij}(β) d_D(i, j)` for all `β ∈ ℝ`, and for every `B ≥ 0`,
       `∫_{0}^{B} (∑_{i,j} S_{ij}(β) d_D(i, j)) dβ = H(x) - Φ(B)`. -/
theorem sinkhorn_thermodynamic_rate_integral {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) {x : Fin n → ℝ} (hx_pos : ∀ i : Fin n, 0 < x i)
    (hx_sum : ∑ i : Fin n, x i = 1) :
    sinkhornFreeEnergy D hsc x 0 = shannonEntropy x ∧
    Tendsto (fun β : ℝ => sinkhornFreeEnergy D hsc x β) atTop (nhds 0) ∧
    (∀ (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (p r : ℝ → Fin n → ℝ),
      (∀ β : ℝ, IsSinkhornScaling D hsc x β (S β) (p β) (r β)) →
      (∀ i : Fin n, Differentiable ℝ (fun t => p t i)) →
      (∀ i : Fin n, Differentiable ℝ (fun t => r t i)) →
      (∀ β : ℝ,
        HasDerivAt (fun t => -∑ i : Fin n, x i * Real.log (S t i i / x i))
          (-(∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ))) β) ∧
      (∀ B : ℝ, 0 ≤ B →
        (∫ β in (0 : ℝ)..B, ∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ)) =
          shannonEntropy x - (-∑ i : Fin n, x i * Real.log (S B i i / x i)))) := by
  have hx : IsProbVec x := ⟨fun i => (hx_pos i).le, hx_sum⟩
  refine ⟨sinkhornFreeEnergy_zero_eq_shannonEntropy hn D hsc hx_pos hx_sum, ?_, ?_⟩
  · have hI_val : ∀ β : ℝ, sinkhornPrimalObj D hsc x β (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := fun β => by
      unfold sinkhornPrimalObj shannonEntropy
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
          Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) i j) = 0 := fun i =>
        Finset.sum_eq_zero fun j _ => by simp only [Matrix.one_apply]; split_ifs <;> simp
      have h2 : ∀ i : Fin n, ∑ j : Fin n,
          x i * (1 : Matrix (Fin n) (Fin n) ℝ) i j * (dirDist D hsc i j : ℝ) = 0 := fun i =>
        Finset.sum_eq_zero fun j _ => by
          simp only [Matrix.one_apply]; split_ifs with h
          · subst h; simp [dirDist_self]
          · simp
      simp [h1, h2]
    have hI_stoch : IsRowStochastic (1 : Matrix (Fin n) (Fin n) ℝ) :=
      ⟨fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
       fun i => by simp [Matrix.one_apply]⟩
    have hI_stat : IsStationaryFor x (1 : Matrix (Fin n) (Fin n) ℝ) := fun j => by
      simp [Matrix.one_apply]
    have hlow : ∀ β : ℝ, 0 ≤ sinkhornFreeEnergy D hsc x β := fun β => by
      linarith [hI_val β, sinkhornFreeEnergy_ge_of_feasible hn D hsc hx β 1 hI_stoch hI_stat]
    have hup : ∀ β : ℝ, 0 ≤ β → sinkhornFreeEnergy D hsc x β ≤ Real.log (1 + (n : ℝ) * Real.exp (-β)) :=
      fun β hβ => by
        refine csSup_le ⟨0, 1, hI_stoch, hI_stat, (hI_val β).symm⟩ ?_
        rintro v ⟨Q, hQ, _, rfl⟩
        unfold sinkhornPrimalObj
        have hrew : (∑ i : Fin n, x i * shannonEntropy (Q i)) -
              β * (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * (dirDist D hsc i j : ℝ)) =
            ∑ i : Fin n, x i * (shannonEntropy (Q i) - β * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        have hrow_le : ∀ i : Fin n,
            shannonEntropy (Q i) - β * (∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)) ≤
              Real.log (1 + (n : ℝ) * Real.exp (-β)) := fun i => by
          have hg := row_gibbs_free_energy_le hn ⟨hQ.1 i, hQ.2 i⟩ β (fun j => (dirDist D hsc i j : ℝ))
          have hZ_pos : 0 < ∑ j : Fin n, Real.exp (-β * (dirDist D hsc i j : ℝ)) :=
            Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
          have hZ_le : ∑ j : Fin n, Real.exp (-β * (dirDist D hsc i j : ℝ)) ≤
              1 + (n : ℝ) * Real.exp (-β) := by
            have hpt : ∀ j : Fin n, Real.exp (-β * (dirDist D hsc i j : ℝ)) ≤
                (if j = i then (1 : ℝ) else 0) + Real.exp (-β) := fun j => by
              by_cases hji : j = i
              · subst hji; simp [dirDist_self]; exact (Real.exp_pos _).le
              · simp only [hji, ↓reduceIte, zero_add]
                have hd1 : (1 : ℝ) ≤ (dirDist D hsc i j : ℝ) := by
                  exact_mod_cast dirDist_pos_of_ne D hsc (Ne.symm hji)
                exact Real.exp_le_exp.mpr (by nlinarith)
            calc ∑ j : Fin n, Real.exp (-β * (dirDist D hsc i j : ℝ))
                ≤ ∑ j : Fin n, ((if j = i then (1 : ℝ) else 0) + Real.exp (-β)) :=
                    Finset.sum_le_sum fun j _ => hpt j
              _ = 1 + (n : ℝ) * Real.exp (-β) := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const,
                      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp
          exact hg.trans (Real.log_le_log hZ_pos hZ_le)
        calc ∑ i : Fin n, x i * (shannonEntropy (Q i) - β * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ))
            ≤ ∑ i : Fin n, x i * Real.log (1 + (n : ℝ) * Real.exp (-β)) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_le i) (hx.1 i)
          _ = Real.log (1 + (n : ℝ) * Real.exp (-β)) := by rw [← Finset.sum_mul, hx_sum, one_mul]
    have htend_up : Tendsto (fun β : ℝ => Real.log (1 + (n : ℝ) * Real.exp (-β))) atTop (nhds 0) := by
      have h1 : Tendsto (fun β : ℝ => 1 + (n : ℝ) * Real.exp (-β)) atTop (nhds 1) := by
        have hexp : Tendsto (fun β : ℝ => Real.exp (-β)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa using tendsto_const_nhds.add (hexp.const_mul (n : ℝ))
      simpa [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up
      (Eventually.of_forall hlow) (eventually_ge_atTop (0 : ℝ) |>.mono hup)
  · intro S p r hS hp_diff hr_diff
    have hS_cont : ∀ i j : Fin n, Continuous (fun t => S t i j) := fun i j => by
      have heq : (fun t => S t i j) = fun t =>
          p t i * p t j * (r t i / r t j) * Real.exp (-t * (dirDist D hsc i j : ℝ)) :=
        funext fun t => (hS t).2.2.1 i j
      rw [heq]
      exact ((((hp_diff i).continuous.mul (hp_diff j).continuous).mul
        ((hr_diff i).continuous.div (hr_diff j).continuous fun t => ((hS t).2.1 j).ne')).mul
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)))
    have hderiv : ∀ β : ℝ,
        HasDerivAt (fun t => -∑ i : Fin n, x i * Real.log (S t i i / x i))
          (-(∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ))) β := fun β => by
      let u : Fin n → ℝ := fun i => deriv (fun t => p t i) β / p β i
      let v : Fin n → ℝ := fun i => deriv (fun t => r t i) β / r β i
      have hlogp : ∀ i, HasDerivAt (fun t => Real.log (p t i)) (u i) β := fun i =>
        (hp_diff i β).hasDerivAt.log ((hS β).1 i).ne'
      have hlogr : ∀ i, HasDerivAt (fun t => Real.log (r t i)) (v i) β := fun i =>
        (hr_diff i β).hasDerivAt.log ((hS β).2.1 i).ne'
      have hS_deriv : ∀ i j : Fin n,
          HasDerivAt (fun t => S t i j)
            (S β i j * (u i + u j + v i - v j - (dirDist D hsc i j : ℝ))) β := fun i j => by
        let g : ℝ → ℝ := fun t =>
          Real.log (p t i) + Real.log (p t j) + Real.log (r t i) - Real.log (r t j) -
            t * (dirDist D hsc i j : ℝ)
        have hS_eq : (fun t => S t i j) = fun t => Real.exp (g t) := funext fun t => by
          rw [(hS t).2.2.1 i j]
          have hpos_p1 := (hS t).1 i
          have hpos_p2 := (hS t).1 j
          have hpos_r1 := (hS t).2.1 i
          have hpos_r2 := (hS t).2.1 j
          have hlog_eq : g t = Real.log (p t i * p t j * (r t i / r t j)) +
              (-t * (dirDist D hsc i j : ℝ)) := by
            rw [Real.log_mul (mul_pos hpos_p1 hpos_p2).ne' (div_pos hpos_r1 hpos_r2).ne',
              Real.log_mul hpos_p1.ne' hpos_p2.ne', Real.log_div hpos_r1.ne' hpos_r2.ne']
            dsimp [g]; ring
          rw [hlog_eq, Real.exp_add, Real.exp_log (mul_pos (mul_pos hpos_p1 hpos_p2) (div_pos hpos_r1 hpos_r2))]
        have hg : HasDerivAt g (u i + u j + v i - v j - (dirDist D hsc i j : ℝ)) β := by
          have hlin : HasDerivAt (fun t : ℝ => t * (dirDist D hsc i j : ℝ)) (dirDist D hsc i j : ℝ) β := by
            simpa using (hasDerivAt_id β).mul_const (dirDist D hsc i j : ℝ)
          exact ((((hlogp i).add (hlogp j)).add (hlogr i)).sub (hlogr j)).sub hlin
        rw [hS_eq]
        have hexp := hg.exp
        rw [← congrFun hS_eq β] at hexp
        exact hexp
      have htot_const : (fun t => ∑ i : Fin n, ∑ j : Fin n, S t i j) = fun _ => 1 := funext fun t => by
        simp_rw [(hS t).2.2.2.1]; exact hx_sum
      have htot_deriv0 : HasDerivAt (fun t => ∑ i : Fin n, ∑ j : Fin n, S t i j) 0 β := by
        rw [htot_const]; exact hasDerivAt_const β 1
      have htot_derivS : HasDerivAt (fun t => ∑ i : Fin n, ∑ j : Fin n, S t i j)
          (∑ i : Fin n, ∑ j : Fin n, S β i j * (u i + u j + v i - v j - (dirDist D hsc i j : ℝ))) β :=
        HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hS_deriv i j
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
          S β i j * (u i + u j + v i - v j - (dirDist D hsc i j : ℝ)) = 0 :=
        htot_derivS.unique htot_deriv0
      have hcalc : ∑ i : Fin n, ∑ j : Fin n,
            S β i j * (u i + u j + v i - v j - (dirDist D hsc i j : ℝ)) =
          2 * (∑ i : Fin n, x i * u i) -
            ∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ) := by
        have hpt : ∀ i j : Fin n,
            S β i j * (u i + u j + v i - v j - (dirDist D hsc i j : ℝ)) =
            S β i j * u i + S β i j * u j + S β i j * v i - S β i j * v j -
              S β i j * (dirDist D hsc i j : ℝ) := fun _ _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hrow_f : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, S β i j * f i = ∑ i : Fin n, x i * f i :=
          fun f => Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, (hS β).2.2.2.1 i]
        have hcol_f : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, S β i j * f j = ∑ j : Fin n, x j * f j :=
          fun f => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, (hS β).2.2.2.2 j]
        rw [hrow_f u, hcol_f u, hrow_f v, hcol_f v]; ring
      have h2u : 2 * (∑ i : Fin n, x i * u i) =
          ∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ) := by linarith
      have hPhi_eq : (fun t => -∑ i : Fin n, x i * Real.log (S t i i / x i)) =
          fun t => -∑ i : Fin n, x i * (2 * Real.log (p t i) - Real.log (x i)) := funext fun t => by
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hSii : S t i i = p t i * p t i := by
          rw [(hS t).2.2.1 i i, dirDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
            div_self ((hS t).2.1 i).ne', mul_one]
        rw [hSii, Real.log_div (mul_pos ((hS t).1 i) ((hS t).1 i)).ne' (hx_pos i).ne',
          Real.log_mul ((hS t).1 i).ne' ((hS t).1 i).ne']
        ring
      rw [hPhi_eq]
      have hPhi_d : HasDerivAt (fun t => -∑ i : Fin n, x i * (2 * Real.log (p t i) - Real.log (x i)))
          (-(∑ i : Fin n, x i * (2 * u i))) β := by
        refine (HasDerivAt.fun_sum fun i _ => ?_).neg
        have h1 : HasDerivAt (fun t => 2 * Real.log (p t i) - Real.log (x i)) (2 * u i) β :=
          ((hlogp i).const_mul 2).sub_const (Real.log (x i))
        exact h1.const_mul (x i)
      have heq_d : -(∑ i : Fin n, x i * (2 * u i)) =
          -(∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ)) := by
        rw [← h2u, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rwa [heq_d] at hPhi_d
    refine ⟨hderiv, fun B _ => ?_⟩
    have hrate_cont : Continuous (fun β => ∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ)) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hS_cont i j).mul continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => ∑ i : Fin n, x i * Real.log (S t i i / x i))
      (f' := fun β => ∑ i : Fin n, ∑ j : Fin n, S β i j * (dirDist D hsc i j : ℝ))
      (a := 0) (b := B)
      (fun β _ => by
        have h := (hderiv β).neg
        convert h using 1
        · ext t; simp
        · ring)
      (hrate_cont.intervalIntegrable 0 B)
    have hPhi0 : -∑ i : Fin n, x i * Real.log (S 0 i i / x i) = shannonEntropy x := by
      rw [← sinkhorn_variational_eq_neg_log_diag hn D hsc hx_pos hx_sum 0 (S 0) (p 0) (r 0) (hS 0),
        sinkhornFreeEnergy_zero_eq_shannonEntropy hn D hsc hx_pos hx_sum]
    linarith

/-! ### Section 1.3 — `π`-Weighted Sinkhorn Lower Bounds, Rényi-2, Abelian Cayley,
        Diameter-2, Shortcut-Free, & Goal 18 Bridge -/

/-- Helper: row entropy of the simple random walk `rwMat D` at vertex `i` equals `log(d⁺(i))`. -/
private lemma shannonEntropy_rwMat_row {n : ℕ} (D : OrientedDigraph n)
    (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i) (i : Fin n) :
    shannonEntropy (rwMat D i) = Real.log (D.outDeg i : ℝ) := by
  have hd_pos : (0 : ℝ) < (D.outDeg i : ℝ) := by
    exact_mod_cast (by have := hdeg i; omega : 0 < D.outDeg i)
  unfold shannonEntropy rwMat
  have hsum : ∑ j : Fin n, (D.adjMat i j / (D.outDeg i : ℝ)) * Real.log (D.adjMat i j / (D.outDeg i : ℝ)) =
      -Real.log (D.outDeg i : ℝ) := by
    have hpt : ∀ j : Fin n,
        (D.adjMat i j / (D.outDeg i : ℝ)) * Real.log (D.adjMat i j / (D.outDeg i : ℝ)) =
        if D.adj i j = true then -(Real.log (D.outDeg i : ℝ) / (D.outDeg i : ℝ)) else 0 := fun j => by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases h : D.adj i j = true
      · simp only [h, ↓reduceIte, Real.log_div one_ne_zero hd_pos.ne', Real.log_one, zero_sub]
        ring
      · simp [h]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((D.outDeg i : ℕ) : ℝ) * -(Real.log (D.outDeg i : ℝ) / (D.outDeg i : ℝ)) = _
    field_simp [hd_pos.ne']
  simp only [Matrix.of_apply]
  linarith

/-- **Theorem B5(1) — Universal `π`-Weighted One-Step Sinkhorn Floor:**
    For every strongly connected digraph `D` with `δ⁺ ≥ 1`, stationary distribution `π` of `rwMat D`,
    and `β ≥ 0`, `log(1 + d_geom(π) e^{-β}) ≤ Φ_Sink(D, π; β)`. -/
theorem sinkhorn_pi_one_step_floor {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    {π : Fin n → ℝ} (hπ : IsProbVec π) (hstat : IsStationaryFor π (rwMat D)) (β : ℝ) :
    Real.log (1 + geomOutDeg D π * Real.exp (-β)) ≤ sinkhornFreeEnergy D hsc π β := by
  let dg : ℝ := geomOutDeg D π
  have hdg_pos : 0 < dg := Real.exp_pos _
  let Z : ℝ := 1 + dg * Real.exp (-β)
  have hZ_pos : 0 < Z := by positivity
  let α : ℝ := dg * Real.exp (-β) / Z
  have hα_pos : 0 < α := div_pos (mul_pos hdg_pos (Real.exp_pos _)) hZ_pos
  have h1α_pos : 0 < 1 - α := by
    have : 1 - α = 1 / Z := by dsimp [α, Z]; field_simp [hZ_pos.ne']; ring
    rw [this]; positivity
  let Q : Matrix (Fin n) (Fin n) ℝ := (1 - α) • (1 : Matrix (Fin n) (Fin n) ℝ) + α • rwMat D
  have hP_st := rwMat_isRowStochastic D hdeg
  have hQ_st : IsRowStochastic Q := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      have h1 : 0 ≤ (1 - α) * (if i = j then (1 : ℝ) else 0) :=
        mul_nonneg h1α_pos.le (by split_ifs <;> norm_num)
      exact add_nonneg h1 (mul_nonneg hα_pos.le (hP_st.1 i j))
    · simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hP_st.2 i]; ring
  have hQ_stat : IsStationaryFor π Q := fun j => by
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, π i * ((1 - α) * (if i = j then (1 : ℝ) else 0)) = (1 - α) * π j := by
      have hpt : ∀ i : Fin n, π i * ((1 - α) * (if i = j then (1 : ℝ) else 0)) =
          if i = j then (1 - α) * π j else 0 := fun i => by split_ifs with h <;> simp [h]; ring
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ i : Fin n, π i * (α * rwMat D i j) = α * π j := by
      have hpt : ∀ i : Fin n, π i * (α * rwMat D i j) = α * (π i * rwMat D i j) := fun _ => by ring
      simp_rw [hpt, ← Finset.mul_sum, hstat j]
    rw [h1, h2]; ring
  have hP_diag : ∀ i : Fin n, rwMat D i i = 0 := fun i => by
    simp [rwMat, OrientedDigraph.adjMat, D.irrefl]
  have hH_row : ∀ i : Fin n, shannonEntropy (Q i) =
      -(1 - α) * Real.log (1 - α) - α * Real.log α + α * Real.log (D.outDeg i : ℝ) := fun i => by
    unfold shannonEntropy
    have hpt : ∀ j : Fin n, Q i j * Real.log (Q i j) =
        (if j = i then (1 - α) * Real.log (1 - α) else 0) +
        α * (rwMat D i j * Real.log α + rwMat D i j * Real.log (rwMat D i j)) := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte,
          hP_diag j, mul_zero, add_zero, mul_one, zero_mul, Real.log_zero, add_zero]
      · have hij : i ≠ j := Ne.symm hji
        simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          hij, hji, ↓reduceIte, mul_zero, zero_add]
        by_cases hp0 : rwMat D i j = 0
        · simp [hp0]
        · have hp_pos : 0 < rwMat D i j := lt_of_le_of_ne (hP_st.1 i j) (Ne.symm hp0)
          rw [Real.log_mul hα_pos.ne' hp_pos.ne']; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, ← Finset.sum_mul, hP_st.2 i, one_mul]
    have hE := shannonEntropy_rwMat_row D hdeg i
    unfold shannonEntropy at hE
    have hE' : ∑ j : Fin n, rwMat D i j * Real.log (rwMat D i j) = -Real.log (D.outDeg i : ℝ) := by linarith
    rw [hE']; ring
  have hcost_row : ∀ i : Fin n, ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) = α := fun i => by
    have hpt : ∀ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) = α * rwMat D i j := fun j => by
      by_cases hji : j = i
      · subst hji; simp [dirDist_self, hP_diag j]
      · have hij : i ≠ j := Ne.symm hji
        simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij,
          ↓reduceIte, mul_zero, zero_add]
        by_cases hadj : D.adj i j = true
        · rw [dirDist_eq_one_of_adj D hsc hadj]; simp
        · have h0 : rwMat D i j = 0 := by simp [rwMat, OrientedDigraph.adjMat, hadj]
          simp [h0]
    simp_rw [hpt, ← Finset.mul_sum, hP_st.2 i, mul_one]
  have hobj : sinkhornPrimalObj D hsc π β Q = Real.log Z := by
    unfold sinkhornPrimalObj
    have hH : ∑ i : Fin n, π i * shannonEntropy (Q i) =
        -(1 - α) * Real.log (1 - α) - α * Real.log α + α * Real.log dg := by
      simp_rw [hH_row]
      have hpt : ∀ i : Fin n,
          π i * (-(1 - α) * Real.log (1 - α) - α * Real.log α + α * Real.log (D.outDeg i : ℝ)) =
          π i * (-(1 - α) * Real.log (1 - α) - α * Real.log α) +
            α * (π i * Real.log (D.outDeg i : ℝ)) := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ.2, one_mul]
      dsimp [dg, geomOutDeg]; rw [Real.log_exp]
    have hC : ∑ i : Fin n, ∑ j : Fin n, π i * Q i j * (dirDist D hsc i j : ℝ) = α := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, π i * Q i j * (dirDist D hsc i j : ℝ) =
          π i * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) := fun i => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, hcost_row, ← Finset.sum_mul, hπ.2, one_mul]
    rw [hH, hC]
    have hlog1 : Real.log (1 - α) = -Real.log Z := by
      have : 1 - α = 1 / Z := by dsimp [α, Z]; field_simp [hZ_pos.ne']; ring
      rw [this, Real.log_div one_ne_zero hZ_pos.ne', Real.log_one, zero_sub]
    have hlog2 : Real.log α = Real.log dg - β - Real.log Z := by
      dsimp [α]
      rw [Real.log_div (mul_pos hdg_pos (Real.exp_pos _)).ne' hZ_pos.ne',
        Real.log_mul hdg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog1, hlog2]; ring
  rw [← hobj]
  exact sinkhornFreeEnergy_ge_of_feasible hn D hsc hπ β Q hQ_st hQ_stat

/-- **Theorem B5(2) — 3-Line Unconditional `q = 2` Rényi-2 Stationary Entropy Bound:**
    On EVERY oriented digraph `D` with minimum out-degree `≥ d` (`d ≥ 1`) and ANY stationary
    distribution `π` of its simple random walk `rwMat D`,
    `log(2 d + 1) ≤ H_2(π) := -log(∑ π_i²) ≤ H(π)`. -/
theorem qfree2_stationary_renyi2_entropy_ge_log_two_d_add_one {n d : ℕ} (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hdeg : ∀ i : Fin n, d ≤ D.outDeg i)
    {π : Fin n → ℝ} (hπ : IsProbVec π) (hstat : IsStationaryFor π (rwMat D)) :
    Real.log (2 * (d : ℝ) + 1) ≤ -Real.log (∑ i : Fin n, (π i) ^ 2) ∧
    -Real.log (∑ i : Fin n, (π i) ^ 2) ≤ shannonEntropy π := by
  have hS2_pos : 0 < ∑ i : Fin n, (π i) ^ 2 := by
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, 0 < π i0 := by
      by_contra h0; push Not at h0
      have : ∑ i : Fin n, π i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hπ.1 i)
      linarith [hπ.2]
    exact lt_of_lt_of_le (sq_pos_of_pos hi0)
      (Finset.single_le_sum (fun i _ => sq_nonneg (π i)) (Finset.mem_univ i0))
  have harc : (d : ℝ) * (∑ j : Fin n, (π j) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, π i * D.adjMat i j * π j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hrow : (d : ℝ) * π j ≤ ∑ i : Fin n, π i * D.adjMat i j := by
      rw [← hstat j, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [rwMat, Matrix.of_apply]
      have hdi : (d : ℝ) ≤ (D.outDeg i : ℝ) := by exact_mod_cast hdeg i
      have hdi_pos : (0 : ℝ) < (D.outDeg i : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have h1 : (d : ℝ) / (D.outDeg i : ℝ) ≤ 1 := (div_le_one hdi_pos).mpr hdi
      have hnn : 0 ≤ π i * D.adjMat i j := mul_nonneg (hπ.1 i) (D.adjMat_nonneg i j)
      have heq : (d : ℝ) * (π i * (D.adjMat i j / (D.outDeg i : ℝ))) =
          ((d : ℝ) / (D.outDeg i : ℝ)) * (π i * D.adjMat i j) := by ring
      rw [heq]; nlinarith
    calc (d : ℝ) * (π j) ^ 2 = ((d : ℝ) * π j) * π j := by ring
      _ ≤ (∑ i : Fin n, π i * D.adjMat i j) * π j := mul_le_mul_of_nonneg_right hrow (hπ.1 j)
      _ = ∑ i : Fin n, π i * D.adjMat i j * π j := Finset.sum_mul _ _ _
  have h1sq : (2 * (d : ℝ) + 1) * (∑ i : Fin n, (π i) ^ 2) ≤ 1 := by
    have hpair : ∑ i : Fin n, ∑ j : Fin n, π i * ((if i = j then (1 : ℝ) else 0) +
          D.adjMat i j + D.adjMat j i) * π j ≤ ∑ i : Fin n, ∑ j : Fin n, π i * π j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have hle : (if i = j then (1 : ℝ) else 0) + D.adjMat i j + D.adjMat j i ≤ 1 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply]
          by_cases hij : i = j
          · subst hij; simp [D.irrefl]
          · simp only [hij, ↓reduceIte, zero_add]
            by_cases h1 : D.adj i j = true
            · simp [h1, D.antisymm i j h1]
            · by_cases h2 : D.adj j i = true <;> simp [h1, h2]
        have hnn : 0 ≤ π i * π j := mul_nonneg (hπ.1 i) (hπ.1 j)
        nlinarith
    have hR : ∑ i : Fin n, ∑ j : Fin n, π i * π j = 1 := by
      simp_rw [← Finset.mul_sum, hπ.2, mul_one, hπ.2]
    have hL : ∑ i : Fin n, ∑ j : Fin n, π i * ((if i = j then (1 : ℝ) else 0) +
          D.adjMat i j + D.adjMat j i) * π j =
        (∑ i : Fin n, (π i) ^ 2) + 2 * (∑ i : Fin n, ∑ j : Fin n, π i * D.adjMat i j * π j) := by
      have hpt : ∀ i j : Fin n, π i * ((if i = j then (1 : ℝ) else 0) + D.adjMat i j + D.adjMat j i) * π j =
          (if i = j then (π i) ^ 2 else 0) + π i * D.adjMat i j * π j + π i * D.adjMat j i * π j :=
        fun i j => by by_cases hij : i = j <;> simp [hij, sq] <;> ring
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsym : ∑ i : Fin n, ∑ j : Fin n, π i * D.adjMat j i * π j =
          ∑ i : Fin n, ∑ j : Fin n, π i * D.adjMat i j * π j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    linarith
  constructor
  · have h2d1_pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    have hle_inv : ∑ i : Fin n, (π i) ^ 2 ≤ (2 * (d : ℝ) + 1)⁻¹ := by
      rw [inv_eq_one_div]; exact (le_div_iff₀' h2d1_pos).mpr (by linarith)
    have hlog := Real.log_le_log hS2_pos hle_inv
    rw [Real.log_inv] at hlog; linarith
  · have hpt : ∀ i : Fin n, π i * Real.log (π i / ∑ k : Fin n, (π k) ^ 2) ≤
        (π i) ^ 2 / (∑ k : Fin n, (π k) ^ 2) - π i := fun i => by
      by_cases hpi : π i = 0
      · simp [hpi]
      · have hpos : 0 < π i := lt_of_le_of_ne (hπ.1 i) (Ne.symm hpi)
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpos hS2_pos)) hpos.le
        have hr : π i * (π i / ∑ k : Fin n, (π k) ^ 2 - 1) = (π i) ^ 2 / (∑ k : Fin n, (π k) ^ 2) - π i := by
          ring
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hL : ∑ i : Fin n, π i * Real.log (π i / ∑ k : Fin n, (π k) ^ 2) =
        -shannonEntropy π - Real.log (∑ k : Fin n, (π k) ^ 2) := by
      unfold shannonEntropy
      have h1 : ∀ i : Fin n, π i * Real.log (π i / ∑ k : Fin n, (π k) ^ 2) =
          π i * Real.log (π i) - π i * Real.log (∑ k : Fin n, (π k) ^ 2) := fun i => by
        by_cases hpi : π i = 0
        · simp [hpi]
        · have hpos : 0 < π i := lt_of_le_of_ne (hπ.1 i) (Ne.symm hpi)
          rw [Real.log_div hpos.ne' hS2_pos.ne']; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.2, one_mul]; ring
    have hR : ∑ i : Fin n, ((π i) ^ 2 / (∑ k : Fin n, (π k) ^ 2) - π i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hS2_pos.ne', hπ.2, sub_self]
    linarith

/-- Helper Abel summation identity for cumulative counts `f : ℕ → ℝ`. -/
private lemma abel_sum_identity (f : ℕ → ℝ) (u : ℝ) : ∀ M : ℕ,
    f 0 + ∑ m ∈ Finset.Icc 1 M, (f m - f (m - 1)) * u ^ m =
      (1 - u) * (∑ m ∈ Finset.range M, f m * u ^ m) + f M * u ^ M := by
  intro M; induction M with
  | zero => simp
  | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel, Finset.sum_range_succ, pow_succ]
      linarith

/-- **Theorem B4 — All-`β` Sinkhorn Majorization on ALL Finite Abelian Cayley `QFree(q)` Digraphs:**
    Reusing `abelian_cayley_ball_ge_td` (via Kneser's theorem) and Abel summation, every strongly
    connected finite Abelian Cayley `QFree(q)` digraph (`q ≥ 2`) satisfies
    `B_{q, |S|}(β) ≤ Φ_Sink(Cay(H, S), unif; β)` for ALL `β ≥ 0`! -/
theorem sinkhorn_abelian_cayley_all_beta {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q : ℕ} (hq : 2 ≤ q) (S : Finset H) (h0 : (0 : H) ∉ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j)
    (hsc : IsStronglyConnected (abelianCayleyDigraph S h0 (hqfree 2 (by omega) hq)))
    {β : ℝ} (hβ : 0 ≤ β) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) hq)
    let unif : Fin (Fintype.card H) → ℝ := fun _ => (1 : ℝ) / (Fintype.card H : ℝ)
    sinkhornBenchmark q (S.card : ℝ) β ≤ sinkhornFreeEnergy D hsc unif β := by
  intro D unif
  let e := Fintype.equivFin H
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcardR_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast hcard_pos
  -- Translation invariance of `D.hasWalk` and `dirDist`.
  have hwalk_shift : ∀ (k : ℕ) (a b c : Fin (Fintype.card H)),
      D.hasWalk k a b → D.hasWalk k (e (e.symm a + e.symm c)) (e (e.symm b + e.symm c)) := by
    intro k; induction k with
    | zero => intro a b c h; change a = b at h; subst h; rfl
    | succ k ih =>
        intro a b c ⟨w, haw, hwb⟩
        refine ⟨e (e.symm w + e.symm c), ?_, ih w b c hwb⟩
        change decide (e.symm (e (e.symm w + e.symm c)) - e.symm (e (e.symm a + e.symm c)) ∈ S) = true
        rw [e.symm_apply_apply, e.symm_apply_apply,
          show e.symm w + e.symm c - (e.symm a + e.symm c) = e.symm w - e.symm a by abel]
        exact haw
  have hdist_trans : ∀ (i j : Fin (Fintype.card H)),
      dirDist D hsc i j = dirDist D hsc (e 0) (e (e.symm j - e.symm i)) := fun i j => by
    apply le_antisymm
    · have hw := hwalk_shift (dirDist D hsc (e 0) (e (e.symm j - e.symm i))) (e 0)
        (e (e.symm j - e.symm i)) i (dirDist_hasWalk D hsc (e 0) (e (e.symm j - e.symm i)))
      simp only [e.symm_apply_apply, zero_add, sub_add_cancel, e.apply_symm_apply] at hw
      exact dirDist_le_of_hasWalk D hsc hw
    · have hw := hwalk_shift (dirDist D hsc i j) i j (e (-e.symm i)) (dirDist_hasWalk D hsc i j)
      simp only [e.symm_apply_apply, add_neg_cancel, ← sub_eq_add_neg] at hw
      exact dirDist_le_of_hasWalk D hsc hw
  -- Vertex-transitive explicit Sinkhorn scaling: `S_mat i j = exp(-β d(i, j)) / (|H| * Z)`.
  let d0 : H → ℕ := fun g => dirDist D hsc (e 0) (e g)
  let Z : ℝ := ∑ g : H, Real.exp (-β * (d0 g : ℝ))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun g _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  have hrow_Z : ∀ i : Fin (Fintype.card H), ∑ j : Fin (Fintype.card H),
      Real.exp (-β * (dirDist D hsc i j : ℝ)) = Z := fun i => by
    simp_rw [hdist_trans i]
    let φ : Fin (Fintype.card H) ≃ H := e.symm.trans (Equiv.subRight (e.symm i))
    exact Equiv.sum_comp φ (fun g : H => Real.exp (-β * (d0 g : ℝ)))
  have hcol_Z : ∀ j : Fin (Fintype.card H), ∑ i : Fin (Fintype.card H),
      Real.exp (-β * (dirDist D hsc i j : ℝ)) = Z := fun j => by
    simp_rw [hdist_trans _ j]
    let φ : Fin (Fintype.card H) ≃ H := e.symm.trans (Equiv.subLeft (e.symm j))
    exact Equiv.sum_comp φ (fun g : H => Real.exp (-β * (d0 g : ℝ)))
  let p_sc : Fin (Fintype.card H) → ℝ := fun _ => 1 / Real.sqrt ((Fintype.card H : ℝ) * Z)
  let S_mat : Matrix (Fin (Fintype.card H)) (Fin (Fintype.card H)) ℝ :=
    Matrix.of fun i j => Real.exp (-β * (dirDist D hsc i j : ℝ)) / ((Fintype.card H : ℝ) * Z)
  have hS_sc : IsSinkhornScaling D hsc unif β S_mat p_sc (fun _ => 1) := by
    refine ⟨fun _ => div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hcardR_pos hZ_pos)),
      fun _ => one_pos, fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [S_mat, Matrix.of_apply, p_sc, div_self one_ne_zero, mul_one]
      have hsq : (1 / Real.sqrt ((Fintype.card H : ℝ) * Z)) *
          (1 / Real.sqrt ((Fintype.card H : ℝ) * Z)) = 1 / ((Fintype.card H : ℝ) * Z) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (mul_pos hcardR_pos hZ_pos).le]
      rw [hsq]; ring
    · simp only [S_mat, Matrix.of_apply, ← Finset.sum_div, hrow_Z i, unif]
      field_simp [hcardR_pos.ne', hZ_pos.ne']
    · simp only [S_mat, Matrix.of_apply, ← Finset.sum_div, hcol_Z j, unif]
      field_simp [hcardR_pos.ne', hZ_pos.ne']
  have hPhi_eq : sinkhornFreeEnergy D hsc unif β = Real.log Z := by
    rw [sinkhorn_variational_eq_neg_log_diag hcard_pos D hsc (fun _ => by positivity)
      (by simp [unif, Finset.sum_const, hcardR_pos.ne']) β S_mat p_sc (fun _ => 1) hS_sc]
    have hpt : ∀ i : Fin (Fintype.card H), unif i * Real.log (S_mat i i / unif i) =
        unif i * (-Real.log Z) := fun i => by
      simp only [S_mat, Matrix.of_apply, dirDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, unif]
      have hdiv : (1 / ((Fintype.card H : ℝ) * Z)) / (1 / (Fintype.card H : ℝ)) = 1 / Z := by
        field_simp [hcardR_pos.ne', hZ_pos.ne']
      rw [hdiv, Real.log_div one_ne_zero hZ_pos.ne', Real.log_one, zero_sub]
    simp_rw [hpt, ← Finset.sum_mul, show ∑ i : Fin (Fintype.card H), unif i = 1 by
      simp [unif, Finset.sum_const, hcardR_pos.ne'], one_mul, neg_neg]
  rw [hPhi_eq]
  -- Compare `Z = ∑_{g ∈ H} u^{d0 g}` against `1 + |S| ∑_{m=1}^q u^m` by Abel summation + Kneser!
  have hwalk_sumset : ∀ (k : ℕ) (g : H), D.hasWalk k (e 0) (e g) ↔ g ∈ iterSumset S k := by
    intro k; induction k with
    | zero =>
        intro g; constructor
        · intro h; have : (0 : H) = g := e.injective h; subst this; simp
        · intro h; rw [mem_iterSumset_zero] at h; subst h; rfl
    | succ k ih =>
        intro g; constructor
        · rintro ⟨w, h0w, hwg⟩
          have h1 : e.symm w ∈ S := by
            have h0w' : e.symm w - e.symm (e 0) ∈ S := of_decide_eq_true h0w
            rwa [e.symm_apply_apply, sub_zero] at h0w'
          have hshift := hwalk_shift k w (e g) (e (-e.symm w)) hwg
          simp only [e.symm_apply_apply, add_neg_cancel] at hshift
          have h2 : g + -e.symm w ∈ iterSumset S k := (ih (g + -e.symm w)).mp hshift
          exact mem_iterSumset_succ.mpr ⟨g + -e.symm w, h2, e.symm w, h1, by abel⟩
        · intro hg
          obtain ⟨a, ha, s, hs, rfl⟩ := mem_iterSumset_succ.mp hg
          have h1 : D.adj (e 0) (e s) = true := by
            change decide (e.symm (e s) - e.symm (e 0) ∈ S) = true
            simp [hs]
          have h2 := hwalk_shift k (e 0) (e a) (e s) ((ih a).mpr ha)
          simp only [e.symm_apply_apply, zero_add] at h2
          exact ⟨e s, h1, h2⟩
  let B : ℕ → ℕ := fun m => (Finset.univ.filter fun g : H => d0 g ≤ m).card
  have hB0 : B 0 = 1 := by
    have hfilt : (Finset.univ.filter fun g : H => d0 g ≤ 0) = {0} := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.le_zero]
      constructor
      · intro h; exact e.injective ((dirDist_eq_zero_iff D hsc (e 0) (e g)).mp h).symm
      · rintro rfl; exact dirDist_self D hsc (e 0)
    dsimp [B]; rw [hfilt, Finset.card_singleton]
  have hBall_eq : ∀ m : ℕ, 1 ≤ m → m ≤ q → B m = (sumsetUnion S m).card + 1 := fun m hm1 hmq => by
    have hfilt : (Finset.univ.filter fun g : H => d0 g ≤ m) = insert 0 (sumsetUnion S m) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_sumsetUnion]
      constructor
      · intro hle
        by_cases hg0 : g = 0
        · exact Or.inl hg0
        · right
          have hne : e 0 ≠ e g := fun h => hg0 (e.injective h).symm
          exact ⟨d0 g, dirDist_pos_of_ne D hsc hne, hle, (hwalk_sumset (d0 g) g).mp (dirDist_hasWalk D hsc _ _)⟩
      · rintro (rfl | ⟨k, _, hkm, hk⟩)
        · simp [d0, dirDist_self]
        · exact (dirDist_le_of_hasWalk D hsc ((hwalk_sumset k g).mpr hk)).trans hkm
    have h0_not : (0 : H) ∉ sumsetUnion S m := fun h => by
      obtain ⟨k, hk1, hkm, hk⟩ := mem_sumsetUnion.mp h
      exact hqfree k hk1 (hkm.trans hmq) hk
    dsimp [B]; rw [hfilt, Finset.card_insert_of_notMem h0_not]
  have hKneser := (abelian_cayley_ball_ge_td hq S h0 hqfree).1
  have hB_ge : ∀ m : ℕ, min m q * S.card + 1 ≤ B m := fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp [hB0]
    · by_cases hmq : m ≤ q
      · rw [min_eq_left hmq, hBall_eq m (by omega) hmq]
        have := hKneser m (by omega) hmq; omega
      · rw [min_eq_right (by omega)]
        have hmono : B q ≤ B m :=
          Finset.card_le_card fun g hg => Finset.mem_filter.mpr
            ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2.trans (by omega)⟩
        have hq_ge : q * S.card + 1 ≤ B q := by
          rw [hBall_eq q (by omega) le_rfl]
          have := hKneser q (by omega) le_rfl; omega
        omega
  let M : ℕ := max q (Finset.univ.sup d0)
  have hMq : q ≤ M := le_max_left _ _
  have hMd : ∀ g : H, d0 g ≤ M := fun g => (Finset.le_sup (Finset.mem_univ g)).trans (le_max_right _ _)
  let u : ℝ := Real.exp (-β)
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu_nn : 0 ≤ u := (Real.exp_pos _).le
  have hZ_abel : Z = (1 - u) * (∑ m ∈ Finset.range M, (B m : ℝ) * u ^ m) + (B M : ℝ) * u ^ M := by
    rw [← abel_sum_identity (fun m => (B m : ℝ)) u M]
    have hdiff : ∀ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) =
        ((Finset.univ.filter fun g : H => d0 g = m).card : ℝ) := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpart : (Finset.univ.filter fun g : H => d0 g ≤ m) =
          (Finset.univ.filter fun g : H => d0 g ≤ m - 1) ∪ (Finset.univ.filter fun g : H => d0 g = m) := by
        ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter fun g : H => d0 g ≤ m - 1)
          (Finset.univ.filter fun g : H => d0 g = m) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hcard : B m = B (m - 1) + (Finset.univ.filter fun g : H => d0 g = m).card := by
        dsimp [B]; rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hR : (B m : ℝ) = (B (m - 1) : ℝ) + ((Finset.univ.filter fun g : H => d0 g = m).card : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hsum_m : (B 0 : ℝ) + ∑ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) * u ^ m =
        ∑ m ∈ Finset.range (M + 1), ((Finset.univ.filter fun g : H => d0 g = m).card : ℝ) * u ^ m := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      · have hbij : ∑ m ∈ Finset.Icc 1 M, ((B m : ℝ) - (B (m - 1) : ℝ)) * u ^ m =
            ∑ m ∈ Finset.Icc 1 M, ((Finset.univ.filter fun g : H => d0 g = m).card : ℝ) * u ^ m :=
          Finset.sum_congr rfl fun m hm => by rw [hdiff m hm]
        rw [hbij]
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m1 hm1 m2 hm2 heq => by
            have h1 := (Finset.mem_Icc.mp hm1).1; have h2 := (Finset.mem_Icc.mp hm2).1; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun m hm => by have h1 := (Finset.mem_Icc.mp hm).1; rw [Nat.sub_add_cancel h1])
      · have hfilt0 : (Finset.univ.filter fun g : H => d0 g = 0) = (Finset.univ.filter fun g : H => d0 g ≤ 0) := by
          ext g; simp
        dsimp [B]; rw [hfilt0]
    rw [hsum_m]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset H))
      (t := Finset.range (M + 1)) (g := d0) (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hMd g)))
      (fun g => u ^ (d0 g))
    have hZ_eq : Z = ∑ g : H, u ^ (d0 g) := Finset.sum_congr rfl fun g _ => by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hZ_eq, ← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∑ g ∈ Finset.univ.filter (fun g : H => d0 g = m), u ^ (d0 g) =
        ∑ _g ∈ Finset.univ.filter (fun g : H => d0 g = m), u ^ m :=
      Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℝ := fun m => ((min m q * S.card + 1 : ℕ) : ℝ)
  have hBench_abel : 1 + (S.card : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) =
      (1 - u) * (∑ m ∈ Finset.range M, A m * u ^ m) + A M * u ^ M := by
    rw [← abel_sum_identity A u M]
    have hA0 : A 0 = 1 := by simp [A]
    rw [hA0]; congr 1
    have hsub : Finset.Icc 1 q ⊆ Finset.Icc 1 M := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hMq⟩
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmq := (Finset.mem_Icc.mp hm).2
      have hAm : A m - A (m - 1) = (S.card : ℝ) := by
        dsimp [A]; rw [min_eq_left hmq, min_eq_left (by omega : m - 1 ≤ q)]
        push_cast; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      rw [hAm]; dsimp [u]; rw [← Real.exp_nat_mul]; congr 2; ring
    · intro m hm hnot
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hgt : q < m := by simp only [Finset.mem_Icc] at hnot; omega
      have hAm : A m - A (m - 1) = 0 := by
        dsimp [A]; rw [min_eq_right (by omega : q ≤ m), min_eq_right (by omega : q ≤ m - 1)]; ring
      rw [hAm, zero_mul]
  have hZ_ge : 1 + (S.card : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) ≤ Z := by
    rw [hBench_abel, hZ_abel]
    refine add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_right (by dsimp [A]; exact_mod_cast hB_ge m) (pow_nonneg hu_nn m)) (by linarith))
      (mul_le_mul_of_nonneg_right (by dsimp [A]; exact_mod_cast hB_ge M) (pow_nonneg hu_nn M))
  have hBench_pos : 0 < 1 + (S.card : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) := by
    have : 0 ≤ (S.card : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  exact Real.log_le_log hBench_pos hZ_ge

/-- **Theorem B6(1) — All-`β` `π`-Weighted Sinkhorn Majorization on ALL Strongly Connected Diameter-2 Digraphs
    (Including All Irregular Strongly Connected Tournaments):**
    Using the time-reversed Markov kernel `P*_{ij} = π_j P_{ji} / π_i` with `Q = c_0 I + c_1 P + c_2 P*`,
    every strongly connected diameter-`≤ 2` oriented digraph with positive stationary distribution `π`
    obeys `B_{2, d_geom(π)}(β) ≤ Φ_Sink(D, π; β)` for ALL `β ≥ 0`! -/
theorem diameter2_sinkhorn_pi_all_beta {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    (hdiam : ∀ i j : Fin n, dirDist D hsc i j ≤ 2)
    {π : Fin n → ℝ} (hπ_pos : ∀ i : Fin n, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : IsStationaryFor π (rwMat D)) {β : ℝ} (hβ : 0 ≤ β) :
    sinkhornBenchmark 2 (geomOutDeg D π) β ≤ sinkhornFreeEnergy D hsc π β := by
  have hπ : IsProbVec π := ⟨fun i => (hπ_pos i).le, hπ_sum⟩
  let P := rwMat D
  have hP_st : IsRowStochastic P := rwMat_isRowStochastic D hdeg
  let Prev : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => π j * P j i / π i
  have hPrev_st : IsRowStochastic Prev :=
    ⟨fun i j => div_nonneg (mul_nonneg (hπ_pos j).le (hP_st.1 j i)) (hπ_pos i).le,
     fun i => by
       simp only [Prev, Matrix.of_apply, ← Finset.sum_div, P, hstat i, div_self (hπ_pos i).ne']⟩
  have hPrev_stat : IsStationaryFor π Prev := fun j => by
    simp only [Prev, Matrix.of_apply]
    have hpt : ∀ i : Fin n, π i * (π j * P j i / π i) = π j * P j i := fun i => by
      field_simp [(hπ_pos i).ne']
    simp_rw [hpt, ← Finset.mul_sum, hP_st.2 j, mul_one]
  -- Exact entropy conservation under time-reversal: `∑ π_i H(P*_i) = ∑ π_i H(P_i) = log(d_geom)`.
  have hH_rev : ∑ i : Fin n, π i * shannonEntropy (Prev i) = Real.log (geomOutDeg D π) := by
    have hsum_P : ∑ j : Fin n, π j * shannonEntropy (P j) = Real.log (geomOutDeg D π) := by
      dsimp [geomOutDeg]; rw [Real.log_exp]
      exact Finset.sum_congr rfl fun j _ => by rw [shannonEntropy_rwMat_row D hdeg j]
    rw [← hsum_P]
    unfold shannonEntropy
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    have hpt : ∀ i j : Fin n, π i * (Prev i j * Real.log (Prev i j)) =
        π j * P j i * Real.log (P j i) + π j * P j i * Real.log (π j) -
          π j * P j i * Real.log (π i) := fun i j => by
      simp only [Prev, Matrix.of_apply]
      by_cases hp0 : P j i = 0
      · simp [hp0]
      · have hp_pos : 0 < P j i := lt_of_le_of_ne (hP_st.1 j i) (Ne.symm hp0)
        have hmul : π i * (π j * P j i / π i) = π j * P j i := by field_simp [(hπ_pos i).ne']
        rw [← mul_assoc, hmul, Real.log_div (mul_pos (hπ_pos j) hp_pos).ne' (hπ_pos i).ne',
          Real.log_mul (hπ_pos j).ne' hp_pos.ne']
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, π j * P j i * Real.log (P j i) =
        ∑ j : Fin n, ∑ i : Fin n, π j * (P j i * Real.log (P j i)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, π j * P j i * Real.log (π j) = ∑ j : Fin n, π j * Real.log (π j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ i : Fin n, π j * P j i * Real.log (π j) = (π j * Real.log (π j)) * ∑ i : Fin n, P j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = π j * Real.log (π j) := by rw [hP_st.2 j, mul_one]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, π j * P j i * Real.log (π i) = ∑ i : Fin n, π i * Real.log (π i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hstat i]
    rw [h1, h2, h3]; ring
  let dg : ℝ := geomOutDeg D π
  have hdg_pos : 0 < dg := Real.exp_pos _
  let Z : ℝ := 1 + dg * (Real.exp (-β) + Real.exp (-2 * β))
  have hZ_pos : 0 < Z := by positivity
  let c0 : ℝ := 1 / Z
  let c1 : ℝ := dg * Real.exp (-β) / Z
  let c2 : ℝ := dg * Real.exp (-2 * β) / Z
  have hc0 : 0 < c0 := by positivity
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc_sum : c0 + c1 + c2 = 1 := by dsimp [c0, c1, c2, Z]; field_simp [hZ_pos.ne']; ring
  let Q : Matrix (Fin n) (Fin n) ℝ := c0 • 1 + c1 • P + c2 • Prev
  have hQ_st : IsRowStochastic Q := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      have h1 : 0 ≤ c0 * (if i = j then (1 : ℝ) else 0) := mul_nonneg hc0.le (by split_ifs <;> norm_num)
      exact add_nonneg (add_nonneg h1 (mul_nonneg hc1.le (hP_st.1 i j))) (mul_nonneg hc2.le (hPrev_st.1 i j))
    · simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hP_st.2 i, hPrev_st.2 i]; linarith
  have hQ_stat : IsStationaryFor π Q := fun j => by
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_add,
      Finset.sum_add_distrib]
    have h0 : ∑ i : Fin n, π i * (c0 * (if i = j then (1 : ℝ) else 0)) = c0 * π j := by
      have hpt : ∀ i : Fin n, π i * (c0 * (if i = j then (1 : ℝ) else 0)) =
          if i = j then c0 * π j else 0 := fun i => by split_ifs with h <;> simp [h]; ring
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : ∑ i : Fin n, π i * (c1 * P i j) = c1 * π j := by
      have hpt : ∀ i : Fin n, π i * (c1 * P i j) = c1 * (π i * P i j) := fun _ => by ring
      dsimp only [P] at hpt ⊢
      simp_rw [hpt, ← Finset.mul_sum, hstat j]
    have h2 : ∑ i : Fin n, π i * (c2 * Prev i j) = c2 * π j := by
      have hpt : ∀ i : Fin n, π i * (c2 * Prev i j) = c2 * (π i * Prev i j) := fun _ => by ring
      simp_rw [hpt, ← Finset.mul_sum, hPrev_stat j]
    rw [h0, h1, h2]
    have hcomb : (c0 + c1 + c2) * π j = π j := by rw [hc_sum, one_mul]
    linarith
  -- Disjoint supports of `I`, `P`, `P*` give exact entropy decomposition!
  have hP_zero_of_eq : ∀ i : Fin n, P i i = 0 := fun i => by simp [P, rwMat, OrientedDigraph.adjMat, D.irrefl]
  have hPrev_zero_of_eq : ∀ i : Fin n, Prev i i = 0 := fun i => by simp [Prev, hP_zero_of_eq i]
  have hdisj_P_Prev : ∀ i j : Fin n, P i j = 0 ∨ Prev i j = 0 := fun i j => by
    by_cases hij : D.adj i j = true
    · right; simp [Prev, P, rwMat, OrientedDigraph.adjMat, D.antisymm i j hij]
    · left; simp [P, rwMat, OrientedDigraph.adjMat, hij]
  have hH_Q : ∑ i : Fin n, π i * shannonEntropy (Q i) =
      -(c0 * Real.log c0 + c1 * Real.log c1 + c2 * Real.log c2) + (c1 + c2) * Real.log dg := by
    have hrow : ∀ i : Fin n, shannonEntropy (Q i) =
        -(c0 * Real.log c0 + c1 * Real.log c1 + c2 * Real.log c2) +
          c1 * shannonEntropy (P i) + c2 * shannonEntropy (Prev i) := fun i => by
      unfold shannonEntropy
      have hpt : ∀ j : Fin n, Q i j * Real.log (Q i j) =
          (if j = i then c0 * Real.log c0 else 0) +
          c1 * (P i j * Real.log c1 + P i j * Real.log (P i j)) +
          c2 * (Prev i j * Real.log c2 + Prev i j * Real.log (Prev i j)) := fun j => by
        by_cases hji : j = i
        · subst hji
          simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte,
            hP_zero_of_eq j, hPrev_zero_of_eq j, mul_zero, add_zero, mul_one, zero_mul, Real.log_zero]
        · have hij : i ≠ j := Ne.symm hji
          simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, hji,
            ↓reduceIte, mul_zero, zero_add]
          rcases hdisj_P_Prev i j with hP0 | hPr0
          · simp only [hP0, mul_zero, zero_add, zero_mul, Real.log_zero, add_zero]
            by_cases hPr : Prev i j = 0
            · simp [hPr]
            · rw [Real.log_mul hc2.ne' (lt_of_le_of_ne (hPrev_st.1 i j) (Ne.symm hPr)).ne']; ring
          · simp only [hPr0, mul_zero, add_zero, zero_mul, Real.log_zero]
            by_cases hP : P i j = 0
            · simp [hP]
            · rw [Real.log_mul hc1.ne' (lt_of_le_of_ne (hP_st.1 i j) (Ne.symm hP)).ne']; ring
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, ← Finset.sum_mul, hP_st.2 i, hPrev_st.2 i, one_mul]
      ring
    simp_rw [hrow]
    have hpt : ∀ i : Fin n,
        π i * (-(c0 * Real.log c0 + c1 * Real.log c1 + c2 * Real.log c2) +
          c1 * shannonEntropy (P i) + c2 * shannonEntropy (Prev i)) =
        π i * (-(c0 * Real.log c0 + c1 * Real.log c1 + c2 * Real.log c2)) +
          c1 * (π i * shannonEntropy (P i)) + c2 * (π i * shannonEntropy (Prev i)) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ_sum, one_mul, hH_rev]
    have hH_P : ∑ i : Fin n, π i * shannonEntropy (P i) = Real.log dg := by
      dsimp [dg, geomOutDeg]; rw [Real.log_exp]
      exact Finset.sum_congr rfl fun i _ => by rw [shannonEntropy_rwMat_row D hdeg i]
    rw [hH_P]; ring
  have hcost_Q : ∑ i : Fin n, ∑ j : Fin n, π i * Q i j * (dirDist D hsc i j : ℝ) ≤ c1 + 2 * c2 := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) ≤ c1 + 2 * c2 := fun i => by
      have hpt : ∀ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) ≤ c1 * P i j + 2 * c2 * Prev i j := fun j => by
        simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        have h0 : c0 * (if i = j then (1 : ℝ) else 0) * (dirDist D hsc i j : ℝ) = 0 := by
          split_ifs with hij
          · subst hij; simp [dirDist_self]
          · simp
        have h1 : c1 * P i j * (dirDist D hsc i j : ℝ) = c1 * P i j := by
          by_cases hadj : D.adj i j = true
          · rw [dirDist_eq_one_of_adj D hsc hadj]; simp
          · have hP0 : P i j = 0 := by simp [P, rwMat, OrientedDigraph.adjMat, hadj]
            simp [hP0]
        have h2 : c2 * Prev i j * (dirDist D hsc i j : ℝ) ≤ 2 * c2 * Prev i j := by
          have hd2 : (dirDist D hsc i j : ℝ) ≤ 2 := by exact_mod_cast hdiam i j
          have hnn : 0 ≤ c2 * Prev i j := mul_nonneg hc2.le (hPrev_st.1 i j)
          nlinarith
        linarith
      calc ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)
          ≤ ∑ j : Fin n, (c1 * P i j + 2 * c2 * Prev i j) := Finset.sum_le_sum fun j _ => hpt j
        _ = c1 + 2 * c2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP_st.2 i, hPrev_st.2 i]
              ring
    calc ∑ i : Fin n, ∑ j : Fin n, π i * Q i j * (dirDist D hsc i j : ℝ)
        = ∑ i : Fin n, π i * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, π i * (c1 + 2 * c2) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hπ_pos i).le
      _ = c1 + 2 * c2 := by rw [← Finset.sum_mul, hπ_sum, one_mul]
  have hlogZ : Real.log Z ≤ sinkhornPrimalObj D hsc π β Q := by
    unfold sinkhornPrimalObj
    rw [hH_Q]
    have hlog_eq : -(c0 * Real.log c0 + c1 * Real.log c1 + c2 * Real.log c2) +
        (c1 + c2) * Real.log dg - β * (c1 + 2 * c2) = Real.log Z := by
      have hl0 : Real.log c0 = -Real.log Z := by
        dsimp [c0]; rw [Real.log_div one_ne_zero hZ_pos.ne', Real.log_one, zero_sub]
      have hl1 : Real.log c1 = Real.log dg - β - Real.log Z := by
        dsimp [c1]; rw [Real.log_div (mul_pos hdg_pos (Real.exp_pos _)).ne' hZ_pos.ne',
          Real.log_mul hdg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hl2 : Real.log c2 = Real.log dg - 2 * β - Real.log Z := by
        dsimp [c2]; rw [Real.log_div (mul_pos hdg_pos (Real.exp_pos _)).ne' hZ_pos.ne',
          Real.log_mul hdg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [hl0, hl1, hl2]
      have hcomb : (c0 + c1 + c2) * Real.log Z = Real.log Z := by rw [hc_sum, one_mul]
      linarith
    nlinarith
  have hBench : sinkhornBenchmark 2 dg β = Real.log Z := by
    unfold sinkhornBenchmark
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    dsimp [Z]; congr 2; push_cast; ring
  rw [hBench]
  exact hlogZ.trans (sinkhornFreeEnergy_ge_of_feasible hn D hsc hπ β Q hQ_st hQ_stat)

/-- Helper: Markov power row-stochasticity and stationarity. -/
private lemma rowStoch_pow {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsRowStochastic P)
    {π : Fin n → ℝ} (hstat : IsStationaryFor π P) :
    ∀ m : ℕ, IsRowStochastic (P ^ m) ∧ IsStationaryFor π (P ^ m) := by
  intro m; induction m with
  | zero =>
      refine ⟨⟨fun i j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
        fun i => by simp [pow_zero, Matrix.one_apply]⟩,
        fun j => by simp [pow_zero, Matrix.one_apply]⟩
  | succ m ih =>
      refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun j => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1.1 i k) (hP.1 k j)
      · simp_rw [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hP.2, mul_one]; exact ih.1.2 i
      · simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ k : Fin n, ∑ i : Fin n, π i * ((P ^ m) i k * P k j) =
            (∑ i : Fin n, π i * (P ^ m) i k) * P k j := fun k => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∀ k : Fin n, ∑ i : Fin n, π i * (P ^ m) i k = π k := ih.2
        simp_rw [h1, h2]; exact hstat j

/-- Helper: Markov conditional-entropy monotonicity `H(X_m | X_0) ≥ H(X_1 | X_0)` for `m ≥ 1`. -/
private lemma markov_pow_entropy_ge_one_step {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRowStochastic P) {π : Fin n → ℝ} (hπ : IsProbVec π) (hstat : IsStationaryFor π P)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin n, π i * shannonEntropy (P i) ≤ ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hPm1 := rowStoch_pow P hP hstat (m - 1)
  have hconc : ∀ i k : Fin n,
      ∑ j : Fin n, (P ^ (m - 1)) i j * (-(P j k * Real.log (P j k))) ≤
        -((P ^ m) i k * Real.log ((P ^ m) i k)) := fun i k => by
    have havg : (P ^ m) i k = ∑ j : Fin n, (P ^ (m - 1)) i j * P j k := by
      conv_lhs => rw [hm_eq, pow_succ, Matrix.mul_apply]
    by_cases h0 : (P ^ m) i k = 0
    · rw [h0, zero_mul, neg_zero]
      have hall0 : ∀ j : Fin n, (P ^ (m - 1)) i j * P j k = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hPm1.1.1 i r) (hP.1 r k)).mp
          (havg.symm.trans h0) j (Finset.mem_univ j)
      have hterm0 : ∀ j : Fin n, (P ^ (m - 1)) i j * -(P j k * Real.log (P j k)) = 0 := fun j => by
        rcases mul_eq_zero.mp (hall0 j) with h | h <;> simp [h]
      simp [hterm0]
    · have hpm_nn : 0 ≤ (P ^ m) i k := by
        rw [havg]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hPm1.1.1 i j) (hP.1 j k)
      have hpm_pos : 0 < (P ^ m) i k := lt_of_le_of_ne hpm_nn (Ne.symm h0)
      have hpt : ∀ j : Fin n,
          (P ^ (m - 1)) i j * (P j k * Real.log ((P ^ m) i k) - P j k * Real.log (P j k)) ≤
            (P ^ (m - 1)) i j * ((P ^ m) i k - P j k) := fun j => by
        by_cases hpj : P j k = 0
        · simp only [hpj, zero_mul, sub_zero, mul_zero]
          exact mul_nonneg (hPm1.1.1 i j) hpm_pos.le
        · have hpj_pos : 0 < P j k := lt_of_le_of_ne (hP.1 j k) (Ne.symm hpj)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hpm_pos hpj_pos)
          rw [Real.log_div hpm_pos.ne' hpj_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hpj_pos.le
          have hr : P j k * ((P ^ m) i k / P j k - 1) = (P ^ m) i k - P j k := by field_simp [hpj_pos.ne']
          rw [hr] at hmul
          have hmul2 := mul_le_mul_of_nonneg_left hmul (hPm1.1.1 i j)
          linarith
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
      have hR : ∑ j : Fin n, (P ^ (m - 1)) i j * ((P ^ m) i k - P j k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPm1.1.2 i, one_mul, ← havg, sub_self]
      have hL : ∑ j : Fin n, (P ^ (m - 1)) i j * (P j k * Real.log ((P ^ m) i k) - P j k * Real.log (P j k)) =
          (P ^ m) i k * Real.log ((P ^ m) i k) +
            ∑ j : Fin n, (P ^ (m - 1)) i j * -(P j k * Real.log (P j k)) := by
        have h1 : ∀ j : Fin n,
            (P ^ (m - 1)) i j * (P j k * Real.log ((P ^ m) i k) - P j k * Real.log (P j k)) =
            ((P ^ (m - 1)) i j * P j k) * Real.log ((P ^ m) i k) +
              (P ^ (m - 1)) i j * -(P j k * Real.log (P j k)) := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← havg]
      linarith
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (P ^ (m - 1)) i j * shannonEntropy (P j) ≤
      shannonEntropy ((P ^ m) i) := fun i => by
    unfold shannonEntropy
    calc ∑ j : Fin n, (P ^ (m - 1)) i j * -∑ k : Fin n, P j k * Real.log (P j k)
        = ∑ k : Fin n, ∑ j : Fin n, (P ^ (m - 1)) i j * -(P j k * Real.log (P j k)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ ∑ k : Fin n, -((P ^ m) i k * Real.log ((P ^ m) i k)) := Finset.sum_le_sum fun k _ => hconc i k
      _ = -∑ k : Fin n, (P ^ m) i k * Real.log ((P ^ m) i k) := by rw [Finset.sum_neg_distrib]
  calc ∑ i : Fin n, π i * shannonEntropy (P i)
      = ∑ j : Fin n, (∑ i : Fin n, π i * (P ^ (m - 1)) i j) * shannonEntropy (P j) :=
          Finset.sum_congr rfl fun j _ => by rw [hPm1.2 j]
    _ = ∑ i : Fin n, π i * ∑ j : Fin n, (P ^ (m - 1)) i j * shannonEntropy (P j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin n, π i * shannonEntropy ((P ^ m) i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hπ.1 i)

/-- **Theorem B6(2) — All-`β` `π`-Weighted Sinkhorn Majorization on ALL `q`-Shortcut-Free Digraphs:**
    If `D` is strongly connected with `δ⁺ ≥ 1` and `q`-shortcut-free (no pair `(i, j)` has two
    distinct walk lengths `0 ≤ m₁ < m₂ ≤ q`), then for every stationary distribution `π` of `rwMat D`
    and every `β ≥ 0`, `B_{q, d_geom(π)}(β) ≤ Φ_Sink(D, π; β)`! -/
theorem shortcutFree_sinkhorn_pi_all_beta {n q : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hsc : IsStronglyConnected D) (hdeg : ∀ i : Fin n, 1 ≤ D.outDeg i)
    (hsf : ∀ m₁ m₂ : ℕ, m₁ < m₂ → m₂ ≤ q → ∀ i j : Fin n, D.hasWalk m₁ i j → ¬D.hasWalk m₂ i j)
    {π : Fin n → ℝ} (hπ : IsProbVec π) (hstat : IsStationaryFor π (rwMat D))
    {β : ℝ} (hβ : 0 ≤ β) :
    sinkhornBenchmark q (geomOutDeg D π) β ≤ sinkhornFreeEnergy D hsc π β := by
  let P := rwMat D
  have hP_st := rwMat_isRowStochastic D hdeg
  have hPpow := rowStoch_pow P hP_st hstat
  have hpow_supp : ∀ m i j, (P ^ m) i j ≠ 0 → D.hasWalk m i j := by
    intro m; induction m with
    | zero =>
        intro i j hne; simp only [pow_zero, Matrix.one_apply] at hne
        by_contra h; exact hne (by simp [show i ≠ j from h])
    | succ m ih =>
        intro i j hne; rw [pow_succ', Matrix.mul_apply] at hne
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have h1 : P i k ≠ 0 := left_ne_zero_of_mul hk
        have h2 : (P ^ m) k j ≠ 0 := right_ne_zero_of_mul hk
        have hadj : D.adj i k = true := by
          simp only [P, rwMat, OrientedDigraph.adjMat, Matrix.of_apply] at h1
          by_contra hn'; simp [hn'] at h1
        exact ⟨k, hadj, ih k j h2⟩
  let dg : ℝ := geomOutDeg D π
  have hdg_pos : 0 < dg := Real.exp_pos _
  let Z : ℝ := 1 + dg * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)
  have hZ_pos : 0 < Z := by
    have : 0 ≤ dg * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) :=
      mul_nonneg hdg_pos.le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  let c : ℕ → ℝ := fun m => if m = 0 then 1 / Z else dg * Real.exp (-(m : ℝ) * β) / Z
  have hc_pos : ∀ m : ℕ, 0 < c m := fun m => by dsimp [c]; split_ifs <;> positivity
  have hc_sum : ∑ m ∈ Finset.range (q + 1), c m = 1 := by
    rw [Finset.sum_range_succ']
    have h0 : c 0 = 1 / Z := by simp [c]
    have hrest : ∑ k ∈ Finset.range q, c (k + 1) =
        (dg * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) / Z := by
      have h1 : ∑ k ∈ Finset.range q, c (k + 1) =
          ∑ m ∈ Finset.Icc 1 q, dg * Real.exp (-(m : ℝ) * β) / Z := by
        refine Finset.sum_bij (fun k _ => k + 1)
          (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
            by have := (Finset.mem_Icc.mp hm).1; omega⟩)
          (fun k _ => by
            dsimp only [c]; simp only [Nat.succ_ne_zero, ↓reduceIte])
      rw [h1, ← Finset.sum_div, ← Finset.mul_sum]
    rw [h0, hrest]
    have hsum : (dg * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) / Z + 1 / Z = Z / Z := by
      dsimp [Z]; ring
    rw [hsum, div_self hZ_pos.ne']
  let Q : Matrix (Fin n) (Fin n) ℝ := ∑ m ∈ Finset.range (q + 1), c m • (P ^ m)
  have hQ_st : IsRowStochastic Q := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (hc_pos m).le ((hPpow m).1.1 i j)
    · simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun m => (hPpow m).1.2 i, mul_one]; exact hc_sum
  have hQ_stat : IsStationaryFor π Q := fun j => by
    simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ m, ∑ i : Fin n, π i * (c m * (P ^ m) i j) = c m * π j := fun m => by
      calc ∑ i : Fin n, π i * (c m * (P ^ m) i j) = c m * ∑ i : Fin n, π i * (P ^ m) i j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = c m * π j := by rw [(hPpow m).2 j]
    simp_rw [h1, ← Finset.sum_mul, hc_sum, one_mul]
  -- Pairwise disjointness of supports of `P^0, ..., P^q` gives exact entropy decomposition!
  have hH_Q : ∑ i : Fin n, π i * shannonEntropy (Q i) =
      (-∑ m ∈ Finset.range (q + 1), c m * Real.log (c m)) +
        ∑ m ∈ Finset.range (q + 1), c m * (∑ i : Fin n, π i * shannonEntropy ((P ^ m) i)) := by
    have hpt : ∀ i j : Fin n, Q i j * Real.log (Q i j) =
        ∑ m ∈ Finset.range (q + 1), c m * (P ^ m) i j * (Real.log (c m) + Real.log ((P ^ m) i j)) :=
      fun i j => by
        by_cases hall0 : ∀ m ∈ Finset.range (q + 1), (P ^ m) i j = 0
        · have hQ0 : Q i j = 0 := by
            simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun m hm => by rw [hall0 m hm, mul_zero]
          rw [hQ0, zero_mul]
          exact (Finset.sum_eq_zero fun m hm => by rw [hall0 m hm, mul_zero, zero_mul]).symm
        · push Not at hall0
          obtain ⟨m0, hm0_mem, hm0_ne⟩ := hall0
          have hm0_le : m0 ≤ q := by have := Finset.mem_range.mp hm0_mem; omega
          have hothers : ∀ m ∈ Finset.range (q + 1), m ≠ m0 → (P ^ m) i j = 0 := fun m hm hne => by
            by_contra hne0
            have hm_le : m ≤ q := by have := Finset.mem_range.mp hm; omega
            have hw1 := hpow_supp m0 i j hm0_ne
            have hw2 := hpow_supp m i j hne0
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hsf m m0 hlt hm0_le i j hw2 hw1
            · exact hsf m0 m hgt hm_le i j hw1 hw2
          have hQ_eq : Q i j = c m0 * (P ^ m0) i j := by
            simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single m0 (fun m hm hne => by rw [hothers m hm hne, mul_zero])
              (fun h => absurd hm0_mem h)]
          rw [hQ_eq, Real.log_mul (hc_pos m0).ne' (lt_of_le_of_ne ((hPpow m0).1.1 i j) (Ne.symm hm0_ne)).ne']
          rw [Finset.sum_eq_single m0 (fun m hm hne => by rw [hothers m hm hne, mul_zero, zero_mul])
            (fun h => absurd hm0_mem h)]
    have hrow : ∀ i : Fin n, shannonEntropy (Q i) =
        (-∑ m ∈ Finset.range (q + 1), c m * Real.log (c m)) +
          ∑ m ∈ Finset.range (q + 1), c m * shannonEntropy ((P ^ m) i) := fun i => by
      unfold shannonEntropy
      simp_rw [hpt i, mul_add]
      rw [Finset.sum_comm]
      have hsplit : ∑ m ∈ Finset.range (q + 1), ∑ j : Fin n,
            (c m * (P ^ m) i j * Real.log (c m) + c m * (P ^ m) i j * Real.log ((P ^ m) i j)) =
          (∑ m ∈ Finset.range (q + 1), c m * Real.log (c m)) +
          ∑ m ∈ Finset.range (q + 1), c m * ∑ j : Fin n, (P ^ m) i j * Real.log ((P ^ m) i j) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          calc ∑ j : Fin n, c m * (P ^ m) i j * Real.log (c m)
              = (c m * Real.log (c m)) * ∑ j : Fin n, (P ^ m) i j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = c m * Real.log (c m) := by rw [(hPpow m).1.2 i, mul_one]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.2, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  have hH_ge : (-∑ m ∈ Finset.range (q + 1), c m * Real.log (c m)) +
      (∑ m ∈ Finset.Icc 1 q, c m) * Real.log dg ≤ ∑ i : Fin n, π i * shannonEntropy (Q i) := by
    rw [hH_Q]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_range_succ']
    have h0_ent : ∑ i : Fin n, π i * shannonEntropy ((P ^ 0) i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hH0 : shannonEntropy ((P ^ 0) i) = 0 := by
          unfold shannonEntropy
          have : ∑ j : Fin n, (P ^ 0) i j * Real.log ((P ^ 0) i j) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
          linarith
        rw [hH0, mul_zero]
    rw [h0_ent, mul_zero, add_zero]
    have h1 : ∑ k ∈ Finset.range q, c (k + 1) * (∑ i : Fin n, π i * shannonEntropy ((P ^ (k + 1)) i)) =
        ∑ m ∈ Finset.Icc 1 q, c m * (∑ i : Fin n, π i * shannonEntropy ((P ^ m) i)) :=
      Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := (Finset.mem_Icc.mp hm).1; omega⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hc_pos m).le
    have hbase : Real.log dg = ∑ i : Fin n, π i * shannonEntropy (P i) := by
      dsimp [dg, geomOutDeg]; rw [Real.log_exp]
      exact Finset.sum_congr rfl fun i _ => by rw [shannonEntropy_rwMat_row D hdeg i]
    rw [hbase]
    exact markov_pow_entropy_ge_one_step P hP_st hπ hstat (Finset.mem_Icc.mp hm).1
  have hcost_le : ∑ i : Fin n, ∑ j : Fin n, π i * Q i j * (dirDist D hsc i j : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 q, (m : ℝ) * c m := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 q, (m : ℝ) * c m := fun i => by
      calc ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ)
          = ∑ m ∈ Finset.range (q + 1), c m * ∑ j : Fin n, (P ^ m) i j * (dirDist D hsc i j : ℝ) := by
              simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ m ∈ Finset.range (q + 1), c m * (m : ℝ) := by
              refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hc_pos m).le
              calc ∑ j : Fin n, (P ^ m) i j * (dirDist D hsc i j : ℝ)
                  ≤ ∑ j : Fin n, (P ^ m) i j * (m : ℝ) := Finset.sum_le_sum fun j _ => by
                      by_cases hp0 : (P ^ m) i j = 0
                      · simp [hp0]
                      · exact mul_le_mul_of_nonneg_left
                          (by exact_mod_cast dirDist_le_of_hasWalk D hsc (hpow_supp m i j hp0))
                          ((hPpow m).1.1 i j)
                _ = (m : ℝ) := by rw [← Finset.sum_mul, (hPpow m).1.2 i, one_mul]
        _ = ∑ m ∈ Finset.Icc 1 q, (m : ℝ) * c m := by
              rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
              refine Finset.sum_bij (fun k _ => k + 1)
                (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
                  by have := (Finset.mem_Icc.mp hm).1; omega⟩)
                (fun k _ => by ring)
    calc ∑ i : Fin n, ∑ j : Fin n, π i * Q i j * (dirDist D hsc i j : ℝ)
        = ∑ i : Fin n, π i * ∑ j : Fin n, Q i j * (dirDist D hsc i j : ℝ) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, π i * (∑ m ∈ Finset.Icc 1 q, (m : ℝ) * c m) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hπ.1 i)
      _ = ∑ m ∈ Finset.Icc 1 q, (m : ℝ) * c m := by rw [← Finset.sum_mul, hπ.2, one_mul]
  have hlogZ : Real.log Z =
      (-∑ m ∈ Finset.range (q + 1), c m * Real.log (c m)) +
        (∑ m ∈ Finset.Icc 1 q, c m) * Real.log dg - β * (∑ m ∈ Finset.Icc 1 q, (m : ℝ) * c m) := by
    rw [Finset.sum_range_succ']
    have hl0 : c 0 * Real.log (c 0) = -c 0 * Real.log Z := by
      dsimp [c]; simp only [Real.log_div one_ne_zero hZ_pos.ne', Real.log_one, zero_sub]; ring
    have hrest : ∑ k ∈ Finset.range q, c (k + 1) * Real.log (c (k + 1)) =
        ∑ m ∈ Finset.Icc 1 q, (c m * Real.log dg - β * ((m : ℝ) * c m) - c m * Real.log Z) := by
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := (Finset.mem_Icc.mp hm).1; omega⟩)
        (fun k _ => by
          have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
          have hlog : Real.log (c (k + 1)) = Real.log dg - ((k + 1 : ℕ) : ℝ) * β - Real.log Z := by
            dsimp only [c]; simp only [hne, ↓reduceIte]
            rw [Real.log_div (mul_pos hdg_pos (Real.exp_pos _)).ne' hZ_pos.ne',
              Real.log_mul hdg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
          rw [hlog]; ring)
    rw [hl0, hrest, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    have hcsum' : c 0 + ∑ m ∈ Finset.Icc 1 q, c m = 1 := by
      rw [← hc_sum, Finset.sum_range_succ', add_comm]; congr 1
      refine Finset.sum_bij (fun m _ => m - 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m1 hm1 m2 hm2 heq => by
          have h1 := (Finset.mem_Icc.mp hm1).1; have h2 := (Finset.mem_Icc.mp hm2).1; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by have h1 := (Finset.mem_Icc.mp hm).1; rw [Nat.sub_add_cancel h1])
    have hZ_comb : (c 0 + ∑ m ∈ Finset.Icc 1 q, c m) * Real.log Z = Real.log Z := by
      rw [hcsum', one_mul]
    linarith
  have hobj : Real.log Z ≤ sinkhornPrimalObj D hsc π β Q := by
    unfold sinkhornPrimalObj; nlinarith
  change Real.log Z ≤ sinkhornFreeEnergy D hsc π β
  exact hobj.trans (sinkhornFreeEnergy_ge_of_feasible hn D hsc hπ β Q hQ_st hQ_stat)

/-- Helper: every nonempty finite oriented digraph has a nonempty terminal (sink) strongly
    connected component `C` closed under outgoing arcs. -/
private lemma exists_sink_scc {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) :
    ∃ C : Finset (Fin n), C.Nonempty ∧
      (∀ u ∈ C, ∀ v : Fin n, D.adj u v = true → v ∈ C) ∧
      (∀ u ∈ C, ∀ v ∈ C, ∃ k : ℕ, D.hasWalk k u v) := by
  let reach : Fin n → Fin n → Prop := fun u v => ∃ k : ℕ, D.hasWalk k u v
  have hr_refl : ∀ u : Fin n, reach u u := fun u => ⟨0, rfl⟩
  have hr_trans : ∀ u v w : Fin n, reach u v → reach v w → reach u w := fun _ _ _ ⟨k1, h1⟩ ⟨k2, h2⟩ =>
    ⟨k1 + k2, D.hasWalk_trans h1 h2⟩
  let R : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun v => reach u v
  have hu_in_R : ∀ u : Fin n, u ∈ R u := fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr_refl u⟩
  have hR_sub : ∀ u v : Fin n, reach u v → R v ⊆ R u := fun u v huv w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hr_trans u v w huv (Finset.mem_filter.mp hw).2⟩
  obtain ⟨u0, _, hu0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun u => (R u).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨R u0, ⟨u0, hu_in_R u0⟩, ?_, ?_⟩
  · intro u hu v huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      hr_trans u0 u v (Finset.mem_filter.mp hu).2 ⟨1, v, huv, rfl⟩⟩
  · intro u hu v hv
    have hsub : R u ⊆ R u0 := hR_sub u0 u (Finset.mem_filter.mp hu).2
    have hcard : (R u0).card ≤ (R u).card := hu0_min u (Finset.mem_univ u)
    have heq : R u = R u0 := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← heq] at hv
    exact (Finset.mem_filter.mp hv).2

/-- **Capstone Goal 18 Bridge (`V57` Track B) — `π`-Weighted Sinkhorn Majorization Implies `LiteralAllQCH q`:**
    For any `q ≥ 1`, if every nonempty strongly connected `QFree(q)` digraph `D` with minimum
    out-degree `≥ d` (`d ≥ 1`) and strictly positive stationary distribution `π` satisfies
    `B_{q, d}(β) ≤ Φ_Sink(D, π; β)` for all `β ≥ 0`, then `LiteralAllQCH q` holds! -/
theorem piSinkhorn_majorization_implies_literalAllQCH {q : ℕ} (hq : 1 ≤ q)
    (hSink : ∀ (m d : ℕ) (_hm : 0 < m) (_hd : 1 ≤ d) (D : OrientedDigraph m)
      (hsc : IsStronglyConnected D), ¬D.hasDirectedCycleLe q →
      (∀ i : Fin m, d ≤ D.outDeg i) →
      ∀ (π : Fin m → ℝ), (∀ i : Fin m, 0 < π i) → (∑ i : Fin m, π i = 1) →
      IsStationaryFor π (rwMat D) →
      ∀ β : ℝ, 0 ≤ β → sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc π β) :
    LiteralAllQCH q := by
  intro n hn D hdeg
  by_contra hfree
  obtain ⟨C, hC_ne, hC_closed, hC_sc⟩ := exists_sink_scc hn D
  let m : ℕ := C.card
  have hm : 0 < m := Finset.card_pos.mpr hC_ne
  let e : Fin m ≃ C := C.equivFin.symm
  let DC : OrientedDigraph m :=
    { adj := fun i j => D.adj (e i).1 (e j).1
      irrefl := fun i => D.irrefl (e i).1
      antisymm := fun i j hij => D.antisymm (e i).1 (e j).1 hij }
  have hDC_walk : ∀ (k : ℕ) (i j : Fin m), DC.hasWalk k i j ↔ D.hasWalk k (e i).1 (e j).1 := by
    intro k; induction k with
    | zero =>
        intro i j; constructor
        · intro h; change i = j at h; subst h; rfl
        · intro h; exact e.injective (Subtype.ext h)
    | succ k ih =>
        intro i j; constructor
        · rintro ⟨w, hiw, hwj⟩; exact ⟨(e w).1, hiw, (ih w j).mp hwj⟩
        · rintro ⟨w, hiw, hwj⟩
          have hwC : w ∈ C := hC_closed (e i).1 (e i).2 w hiw
          refine ⟨e.symm ⟨w, hwC⟩, ?_, (ih _ j).mpr ?_⟩
          · change D.adj (e i).1 (e (e.symm ⟨w, hwC⟩)).1 = true
            simpa [e.apply_symm_apply] using hiw
          · simpa [e.apply_symm_apply] using hwj
  have hDC_sc : IsStronglyConnected DC := fun i j => by
    obtain ⟨k, hw⟩ := hC_sc (e i).1 (e i).2 (e j).1 (e j).2
    exact ⟨k, (hDC_walk k i j).mpr hw⟩
  have hDC_free : ¬DC.hasDirectedCycleLe q := fun ⟨k, hk1, hkq, i, hw⟩ =>
    hfree ⟨k, hk1, hkq, (e i).1, (hDC_walk k i i).mp hw⟩
  have hDC_deg : ∀ i : Fin m, DC.outDeg i = D.outDeg (e i).1 := fun i =>
    Finset.card_bij (fun j _ => (e j).1)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun v hv =>
        let hvC := hC_closed (e i).1 (e i).2 v (Finset.mem_filter.mp hv).2
        ⟨e.symm ⟨v, hvC⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           change D.adj (e i).1 (e (e.symm ⟨v, hvC⟩)).1 = true
           simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hv).2⟩,
         by simp [e.apply_symm_apply]⟩)
  obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    DC.outDeg ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let d : ℕ := DC.outDeg i0
  have hd_le : ∀ i : Fin m, d ≤ DC.outDeg i := fun i => hi0_min i (Finset.mem_univ i)
  have hqd_ge : n ≤ q * d := by
    have h1 := hdeg (e i0).1
    dsimp [d]; rw [hDC_deg i0]; exact h1
  have hd_pos : 1 ≤ d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, mul_zero] at hqd_ge; omega
  -- Existence and strict positivity of stationary distribution `π` on strongly connected `DC`.
  have hP_st := rwMat_isRowStochastic DC (fun i => hd_pos.trans (hd_le i))
  obtain ⟨π, hπ_nn, hπ_sum, hπ_stat⟩ := exists_stationary_dist hm (rwMat DC) hP_st.1 hP_st.2
  have hπ_pos : ∀ i : Fin m, 0 < π i := by
    obtain ⟨u0, hu0⟩ : ∃ u0 : Fin m, 0 < π u0 := by
      by_contra h0; push Not at h0
      have : ∑ i : Fin m, π i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hπ_nn i)
      linarith
    have hprop : ∀ (k : ℕ) (a b : Fin m), 0 < π a → DC.hasWalk k a b → 0 < π b := by
      intro k; induction k with
      | zero => intro a b ha h; change a = b at h; subst h; exact ha
      | succ k ih =>
          intro a b ha ⟨w, haw, hwb⟩
          have hw_pos : 0 < π w := by
            have hterm : 0 < π a * rwMat DC a w := by
              have hd_pos_a : (0 : ℝ) < (DC.outDeg a : ℝ) := by
                exact_mod_cast (by have := hd_le a; omega : 0 < DC.outDeg a)
              simp only [rwMat, OrientedDigraph.adjMat, Matrix.of_apply, haw, ↓reduceIte]
              exact mul_pos ha (div_pos one_pos hd_pos_a)
            have hle : π a * rwMat DC a w ≤ ∑ u : Fin m, π u * rwMat DC u w :=
              Finset.single_le_sum (fun u _ => mul_nonneg (hπ_nn u) (hP_st.1 u w)) (Finset.mem_univ a)
            linarith [hπ_stat w]
          exact ih w b hw_pos hwb
    intro i
    obtain ⟨k, hw⟩ := hDC_sc u0 i
    exact hprop k u0 i hu0 hw
  -- Evaluate `hSink` at `β = 0`: `log(1 + q * d) ≤ Φ_Sink(DC, π; 0) = H(π) ≤ log m ≤ log n`!
  have hSink0 := hSink m d hm hd_pos DC hDC_sc hDC_free hd_le π hπ_pos hπ_sum hπ_stat 0 le_rfl
  rw [sinkhornFreeEnergy_zero_eq_shannonEntropy hm DC hDC_sc hπ_pos hπ_sum] at hSink0
  have hH_le : shannonEntropy π ≤ Real.log (m : ℝ) :=
    (shannonEntropy_nonneg_and_le_log hm ⟨hπ_nn, hπ_sum⟩).2
  have hBench0 : sinkhornBenchmark q (d : ℝ) 0 = Real.log (1 + (q : ℝ) * (d : ℝ)) := by
    unfold sinkhornBenchmark
    simp only [mul_zero, Real.exp_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
    congr 1; ring
  rw [hBench0] at hSink0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1qd_pos : (0 : ℝ) < 1 + (q : ℝ) * (d : ℝ) := by positivity
  have h1qd_le_m : 1 + (q : ℝ) * (d : ℝ) ≤ (m : ℝ) := by
    have hlog_le : Real.log (1 + (q : ℝ) * (d : ℝ)) ≤ Real.log (m : ℝ) := hSink0.trans hH_le
    exact (Real.log_le_log_iff h1qd_pos hm_pos).mp hlog_le
  have hm_le_n : m ≤ n := by
    have := Finset.card_le_univ C
    simpa [m] using this
  have h1qd_nat : 1 + q * d ≤ m := by
    have : ((1 + q * d : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; exact h1qd_le_m
    exact_mod_cast this
  omega

/-! ==========================================================================
    §5.27B. Part 2 (Track A) — Constant-3 RHP Möbius Cubic Bound, Split Schur
            Non-Normality Budgets, Upgraded `L09` (`q = 3, 4`) Closure,
            Four-Sector `R4e`, & All-`R` Orientation Congruence `R4f`
    ========================================================================== -/

/-! ### Section 2.1 — Constant-3 Zone & Global Zero-Linear-Term RHP Möbius Bound (`Lemma A2`) -/

/-- **Lemma A2 (`V57` Track A) — Constant-3 RHP Zone & Global Zero-Linear-Term Möbius Bound:**
    For `x ≥ 0, y ∈ ℝ, R ≥ 0` with `R x < 1` and `R²(x² + y²) < 1`, setting `lam = x + i y`:
    1. *(Constant-3 Zone, `R x ≤ 1 / 36`):* `-3 x y² ≤ Re((lam / (1 - R lam))³)`.
    2. *(Global Zero-Linear-Term Bound, `R x < 1`):*
       `-3 x y² (1 + 24 (R x)² / (1 - R x)⁵) ≤ Re((lam / (1 - R lam))³)`.
    Proved purely algebraically without calculus via `3 - 18 r + 96 r³ = 3 (1 - 4 r)² (1 + 2 r) ≥ 0`. -/
theorem rhp_mobius_cubic_constant_three_bound {x y R : ℝ}
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hRx : R * x < 1) (hnorm : R ^ 2 * (x ^ 2 + y ^ 2) < 1) :
    let lam : ℂ := ⟨x, y⟩
    (R * x ≤ 1 / 36 → -3 * x * y ^ 2 ≤ ((lam / (1 - (R : ℂ) * lam)) ^ 3).re) ∧
    (-3 * x * y ^ 2 * (1 + 24 * (R * x) ^ 2 / (1 - R * x) ^ 5) ≤
      ((lam / (1 - (R : ℂ) * lam)) ^ 3).re) := by
  intro lam
  have h1s_pos : 0 < 1 - R * x := by linarith
  let p : ℝ := x - R * (x ^ 2 + y ^ 2)
  let D : ℝ := (1 - R * x) ^ 2 + R ^ 2 * y ^ 2
  have hD_ge : (1 - R * x) ^ 2 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (R * y)]
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos h1s_pos) hD_ge
  have hnsq : Complex.normSq (1 - (R : ℂ) * lam) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam, D]; ring
  have hre : (lam / (1 - (R : ℂ) * lam)).re = p / D := by
    rw [Complex.div_re, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam, p]; ring
  have him : (lam / (1 - (R : ℂ) * lam)).im = y / D := by
    rw [Complex.div_im, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, lam]; ring
  have hcube : ((lam / (1 - (R : ℂ) * lam)) ^ 3).re = p * (p ^ 2 - 3 * y ^ 2) / D ^ 3 := by
    have : (lam / (1 - (R : ℂ) * lam)) ^ 3 =
        (lam / (1 - (R : ℂ) * lam)) * (lam / (1 - (R : ℂ) * lam)) *
          (lam / (1 - (R : ℂ) * lam)) := by ring
    rw [this]; simp only [Complex.mul_re, Complex.mul_im, hre, him]; ring
  rw [hcube]
  -- Handle degenerate cases `x = 0`, `y = 0`, `R = 0`, or `p ≤ 0` cleanly first.
  by_cases hdeg : x = 0 ∨ y = 0 ∨ R = 0 ∨ p ≤ 0
  · rcases hdeg with rfl | rfl | rfl | hp
    · simp only [mul_zero, zero_mul, sub_zero, p, D]
      have hnonneg : 0 ≤ (-R * y ^ 2) * ((-R * y ^ 2) ^ 2 - 3 * y ^ 2) / (1 + R ^ 2 * y ^ 2) ^ 3 := by
        have hnum : 0 ≤ (R * y ^ 2) * (3 * y ^ 2 - (R * y ^ 2) ^ 2) := by
          have hRy2 : R ^ 2 * y ^ 2 ≤ 1 := by linarith
          have hsq : (R * y ^ 2) ^ 2 ≤ y ^ 2 := by
            calc (R * y ^ 2) ^ 2 = (R ^ 2 * y ^ 2) * y ^ 2 := by ring
              _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hRy2 (sq_nonneg y)
              _ = y ^ 2 := one_mul _
          nlinarith [mul_nonneg hR (sq_nonneg y), sq_nonneg y]
        have hrew : (-R * y ^ 2) * ((-R * y ^ 2) ^ 2 - 3 * y ^ 2) =
            (R * y ^ 2) * (3 * y ^ 2 - (R * y ^ 2) ^ 2) := by ring
        rw [hrew]; positivity
      have hrewrite : (0 - R * (0 ^ 2 + y ^ 2)) * ((0 - R * (0 ^ 2 + y ^ 2)) ^ 2 - 3 * y ^ 2) /
            (1 ^ 2 + R ^ 2 * y ^ 2) ^ 3 =
          (-R * y ^ 2) * ((-R * y ^ 2) ^ 2 - 3 * y ^ 2) / (1 + R ^ 2 * y ^ 2) ^ 3 := by ring
      rw [hrewrite]; exact ⟨fun _ => hnonneg, hnonneg⟩
    · have hrew : p * (p ^ 2 - 3 * 0 ^ 2) / D ^ 3 = (x * (1 - R * x)) ^ 3 / ((1 - R * x) ^ 2) ^ 3 := by
        dsimp [p, D]; ring
      have hnn : 0 ≤ (x * (1 - R * x)) ^ 3 / ((1 - R * x) ^ 2) ^ 3 :=
        div_nonneg (pow_nonneg (mul_nonneg hx h1s_pos.le) 3) (by positivity)
      rw [hrew]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
      exact ⟨fun _ => hnn, hnn⟩
    · simp only [zero_mul, sub_zero, one_pow, div_one, p, D]
      rw [show (1 + 0 ^ 2 * y ^ 2) ^ 3 = 1 by ring, div_one]
      have h1 : -3 * x * y ^ 2 ≤ x * (x ^ 2 - 3 * y ^ 2) := by nlinarith [sq_nonneg x]
      exact ⟨fun _ => h1, by simpa using h1⟩
    · let q : ℝ := -p
      have hq_nn : 0 ≤ q := by linarith
      have hq_le : q ≤ R * y ^ 2 := by dsimp [q, p]; nlinarith
      have hq2_le : q ^ 2 ≤ y ^ 2 := by
        calc q ^ 2 ≤ (R * y ^ 2) ^ 2 := pow_le_pow_left₀ hq_nn hq_le 2
          _ = (R ^ 2 * y ^ 2) * y ^ 2 := by ring
          _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R * x)]) (sq_nonneg y)
          _ = y ^ 2 := one_mul _
      have hnn : 0 ≤ p * (p ^ 2 - 3 * y ^ 2) / D ^ 3 := by
        have : p * (p ^ 2 - 3 * y ^ 2) = q * (3 * y ^ 2 - q ^ 2) := by dsimp [q]; ring
        rw [this]; exact div_nonneg (by nlinarith [sq_nonneg y]) (by positivity)
      have h1 : -3 * x * y ^ 2 ≤ 0 := by nlinarith [sq_nonneg y]
      have h2 : -3 * x * y ^ 2 * (1 + 24 * (R * x) ^ 2 / (1 - R * x) ^ 5) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 (by positivity)
      exact ⟨fun _ => h1.trans hnn, h2.trans hnn⟩
  · push Not at hdeg
    rcases hdeg with ⟨hx_ne, hy_ne, hR_ne, hp_pos⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx_ne)
    have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR_ne)
    have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
    let s : ℝ := R * x
    let w : ℝ := R ^ 2 * y ^ 2
    have hs_pos : 0 < s := mul_pos hR_pos hx_pos
    have hw_pos : 0 < w := mul_pos (sq_pos_of_pos hR_pos) hy2_pos
    have hs1_pos : 0 < 1 - s := h1s_pos
    have hP_pos : 0 < s * (1 - s) - w := by
      have : R * p = s * (1 - s) - w := by dsimp [p, s, w]; ring
      linarith [mul_pos hR_pos hp_pos]
    let u : ℝ := w / (s * (1 - s))
    have hu_pos : 0 < u := div_pos hw_pos (mul_pos hs_pos hs1_pos)
    have hu_lt1 : u < 1 := (div_lt_one (mul_pos hs_pos hs1_pos)).mpr (by linarith)
    -- Master inequality: `p(3 y² - p²) / (x y² D³) ≤ (3 + 3 s(1-s) - 2 √(3 s(1-s))) / (1-s)⁵`.
    have hmaster : p * (3 * y ^ 2 - p ^ 2) / (x * y ^ 2 * D ^ 3) ≤
        (3 + 3 * s * (1 - s) - 2 * Real.sqrt (3 * s * (1 - s))) / (1 - s) ^ 5 := by
      have hscale : p * (3 * y ^ 2 - p ^ 2) / (x * y ^ 2 * D ^ 3) =
          (3 * (1 - u) - s * (1 - s) * (1 - u) ^ 3 / u) / ((1 - s) ^ 2 * ((1 - s) + s * u) ^ 3) := by
        have hw_eq : w = s * (1 - s) * u := by dsimp [u]; field_simp [(mul_pos hs_pos hs1_pos).ne']
        have hRp : R * p = s * (1 - s) * (1 - u) := by
          have : R * p = s * (1 - s) - w := by dsimp [p, s, w]; ring
          rw [this, hw_eq]; ring
        have hD_eq : D = (1 - s) * ((1 - s) + s * u) := by
          have : D = (1 - s) ^ 2 + w := rfl
          rw [this, hw_eq]; ring
        have hnum_eq : R ^ 3 * (p * (3 * y ^ 2 - p ^ 2)) =
            (s * (1 - s) * (1 - u)) * (3 * (s * (1 - s) * u) - (s * (1 - s) * (1 - u)) ^ 2) := by
          have h1 : R ^ 3 * (p * (3 * y ^ 2 - p ^ 2)) = (R * p) * (3 * w - (R * p) ^ 2) := by
            dsimp [w]; ring
          rw [h1, hRp, hw_eq]
        have hden_eq : R ^ 3 * (x * y ^ 2 * D ^ 3) =
            (s * (s * (1 - s) * u)) * ((1 - s) * ((1 - s) + s * u)) ^ 3 := by
          have h1 : R ^ 3 * (x * y ^ 2 * D ^ 3) = s * w * D ^ 3 := by dsimp [s, w]; ring
          rw [h1, hw_eq, hD_eq]
        have hlhs : p * (3 * y ^ 2 - p ^ 2) / (x * y ^ 2 * D ^ 3) =
            (R ^ 3 * (p * (3 * y ^ 2 - p ^ 2))) / (R ^ 3 * (x * y ^ 2 * D ^ 3)) := by
          field_simp [hR_pos.ne']
        rw [hlhs, hnum_eq, hden_eq]
        have hsu_pos : 0 < (1 - s) + s * u := by positivity
        field_simp [hs_pos.ne', hs1_pos.ne', hu_pos.ne', hsu_pos.ne']
      rw [hscale]
      have hcube_ge : 1 - 3 * u ≤ (1 - u) ^ 3 := by nlinarith [sq_nonneg u]
      have hamgm : 2 * Real.sqrt (3 * s * (1 - s)) ≤ 3 * u + s * (1 - s) / u := by
        have hsq : 0 ≤ (Real.sqrt (3 * u) - Real.sqrt (s * (1 - s) / u)) ^ 2 := sq_nonneg _
        have hprod : Real.sqrt (3 * u) * Real.sqrt (s * (1 - s) / u) = Real.sqrt (3 * s * (1 - s)) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hu_pos.ne']
        nlinarith [Real.sq_sqrt (show 0 ≤ 3 * u by positivity),
          Real.sq_sqrt (show 0 ≤ s * (1 - s) / u by positivity), hprod]
      have hnum_le : 3 * (1 - u) - s * (1 - s) * (1 - u) ^ 3 / u ≤
          3 + 3 * s * (1 - s) - 2 * Real.sqrt (3 * s * (1 - s)) := by
        have h1 : s * (1 - s) * (1 - 3 * u) / u ≤ s * (1 - s) * (1 - u) ^ 3 / u :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube_ge (by positivity)) hu_pos.le
        have h2 : s * (1 - s) * (1 - 3 * u) / u = s * (1 - s) / u - 3 * s * (1 - s) := by
          field_simp [hu_pos.ne']
        linarith
      have hden_ge : (1 - s) ^ 5 ≤ (1 - s) ^ 2 * ((1 - s) + s * u) ^ 3 := by
        have h3 : (1 - s) ^ 3 ≤ ((1 - s) + s * u) ^ 3 :=
          pow_le_pow_left₀ hs1_pos.le (le_add_of_nonneg_right (mul_nonneg hs_pos.le hu_pos.le)) 3
        calc (1 - s) ^ 5 = (1 - s) ^ 2 * (1 - s) ^ 3 := by ring
          _ ≤ (1 - s) ^ 2 * ((1 - s) + s * u) ^ 3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      have hRHS_nn : 0 ≤ 3 + 3 * s * (1 - s) - 2 * Real.sqrt (3 * s * (1 - s)) := by
        have hsq : 0 ≤ (Real.sqrt (3 * s * (1 - s)) - 1) ^ 2 := sq_nonneg _
        have hsr : (Real.sqrt (3 * s * (1 - s))) ^ 2 = 3 * s * (1 - s) :=
          Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) hs1_pos.le)
        linarith only [hsq, hsr]
      calc (3 * (1 - u) - s * (1 - s) * (1 - u) ^ 3 / u) / ((1 - s) ^ 2 * ((1 - s) + s * u) ^ 3)
          ≤ (3 + 3 * s * (1 - s) - 2 * Real.sqrt (3 * s * (1 - s))) /
              ((1 - s) ^ 2 * ((1 - s) + s * u) ^ 3) :=
            div_le_div_of_nonneg_right hnum_le (mul_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg hs1_pos.le (mul_nonneg hs_pos.le hu_pos.le)) 3))
        _ ≤ (3 + 3 * s * (1 - s) - 2 * Real.sqrt (3 * s * (1 - s))) / (1 - s) ^ 5 :=
            div_le_div_of_nonneg_left hRHS_nn (pow_pos hs1_pos 5) hden_ge
    have hreduce : ∀ K : ℝ,
        (3 + 3 * s * (1 - s) - 2 * Real.sqrt (3 * s * (1 - s))) / (1 - s) ^ 5 ≤ K →
        -K * x * y ^ 2 ≤ p * (p ^ 2 - 3 * y ^ 2) / D ^ 3 := fun K hK => by
      have h1 : p * (3 * y ^ 2 - p ^ 2) / (x * y ^ 2 * D ^ 3) ≤ K := hmaster.trans hK
      have h2 := (div_le_iff₀ (mul_pos (mul_pos hx_pos hy2_pos) (pow_pos hD_pos 3))).mp h1
      have h3 : -K * x * y ^ 2 * D ^ 3 ≤ p * (p ^ 2 - 3 * y ^ 2) := by linarith only [h2]
      exact (le_div_iff₀ (pow_pos hD_pos 3)).mpr h3
    constructor
    · intro hs36
      apply hreduce 3
      rw [div_le_iff₀ (pow_pos hs1_pos 5)]
      let r : ℝ := Real.sqrt s
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg s
      have hr2 : r ^ 2 = s := Real.sq_sqrt hs_pos.le
      have hr_le : r ≤ 1 / 6 := by
        have h1 : r ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by rw [hr2]; linarith only [hs36]
        nlinarith only [h1, hr_nn]
      have hsqrt_ge : 3 * r ≤ 2 * Real.sqrt (3 * s * (1 - s)) := by
        have hsq : (3 * r) ^ 2 ≤ (2 * Real.sqrt (3 * s * (1 - s))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) hs1_pos.le), hr2]
          nlinarith only [hs_pos, hs36]
        nlinarith only [hsq, hr_nn, Real.sqrt_nonneg (3 * s * (1 - s))]
      have hbern : 1 - 5 * s ≤ (1 - s) ^ 5 := by
        have hid : (1 - s) ^ 5 - (1 - 5 * s) = s ^ 2 * (10 * (1 - s) + s ^ 2 * (5 - s)) := by ring
        have hnn : 0 ≤ s ^ 2 * (10 * (1 - s) + s ^ 2 * (5 - s)) :=
          mul_nonneg (sq_nonneg s) (add_nonneg (by linarith only [hs1_pos]) (mul_nonneg (sq_nonneg s) (by linarith only [hs1_pos])))
        linarith only [hid, hnn]
      have hr_ineq : 3 * (1 - 5 * s) - (3 + 3 * s * (1 - s) - 3 * r) = 3 * r * (1 - 6 * r) + 3 * r ^ 4 := by
        rw [← hr2]; ring
      have hpos_r : 0 ≤ 3 * r * (1 - 6 * r) + 3 * r ^ 4 :=
        add_nonneg (mul_nonneg (by linarith only [hr_nn]) (by linarith only [hr_le])) (by positivity)
      linarith only [hsqrt_ge, hbern, hr_ineq, hpos_r]
    · have hgoal := hreduce (3 * (1 + 24 * s ^ 2 / (1 - s) ^ 5)) (by
        rw [div_le_iff₀ (pow_pos hs1_pos 5)]
        have hrhs : 3 * (1 + 24 * s ^ 2 / (1 - s) ^ 5) * (1 - s) ^ 5 =
            3 * (1 - s) ^ 5 + 72 * s ^ 2 := by
          field_simp [hs1_pos.ne']; ring
        rw [hrhs]
        by_cases hs4 : s ≤ 1 / 4
        · let r : ℝ := Real.sqrt s
          have hr_nn : 0 ≤ r := Real.sqrt_nonneg s
          have hr2 : r ^ 2 = s := Real.sq_sqrt hs_pos.le
          have hsqrt_ge : 3 * r ≤ 2 * Real.sqrt (3 * s * (1 - s)) := by
            have hsq : (3 * r) ^ 2 ≤ (2 * Real.sqrt (3 * s * (1 - s))) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) hs1_pos.le), hr2]
              nlinarith only [hs_pos, hs4]
            nlinarith only [hsq, hr_nn, Real.sqrt_nonneg (3 * s * (1 - s))]
          have hpow5 : 1 - 5 * s + (15 / 2 : ℝ) * s ^ 2 ≤ (1 - s) ^ 5 := by
            have hid : (1 - s) ^ 5 - (1 - 5 * s + (15 / 2 : ℝ) * s ^ 2) =
                s ^ 2 * ((5 / 2 - 10 * s) + s ^ 2 * (5 - s)) := by ring
            have hnn : 0 ≤ s ^ 2 * ((5 / 2 - 10 * s) + s ^ 2 * (5 - s)) :=
              mul_nonneg (sq_nonneg s) (add_nonneg (by linarith only [hs4]) (mul_nonneg (sq_nonneg s) (by linarith only [hs1_pos])))
            linarith only [hid, hnn]
          have hfac : 0 ≤ 3 * r * (1 - 4 * r) ^ 2 * (1 + 2 * r) := by positivity
          have hid : 3 * (1 - 5 * r ^ 2 + (15 / 2 : ℝ) * (r ^ 2) ^ 2) + 72 * (r ^ 2) ^ 2 -
              (3 + 3 * r ^ 2 * (1 - r ^ 2) - 3 * r) =
              3 * r * (1 - 4 * r) ^ 2 * (1 + 2 * r) + (3 / 2 : ℝ) * r ^ 4 := by ring
          rw [← hr2] at hpow5 hsqrt_ge ⊢
          linarith only [hpow5, hsqrt_ge, hid, hfac, pow_nonneg hr_nn 4]
        · push Not at hs4
          have hsq0 : 0 ≤ 2 * Real.sqrt (3 * s * (1 - s)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
          have hpow0 : 0 ≤ 3 * (1 - s) ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hs1_pos.le 5)
          have hq : 3 + 3 * s * (1 - s) ≤ 72 * s ^ 2 := by nlinarith only [hs4, sq_nonneg (s - 1 / 2)]
          linarith only [hsq0, hpow0, hq])
      have heq : -(3 * (1 + 24 * s ^ 2 / (1 - s) ^ 5)) * x * y ^ 2 =
          -3 * x * y ^ 2 * (1 + 24 * (R * x) ^ 2 / (1 - R * x) ^ 5) := by dsimp [s]; ring
      rwa [heq] at hgoal

/-! ### Section 2.2 — Split Schur Non-Normality & Perron–Eberlein Commutator Bound (`Thm A1`) -/

/-- Squared complex Frobenius norm `‖M‖_F² = ∑_{i,j} ‖M_{ij}‖²`. -/
noncomputable def frobNormSqC {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ 2

/-- **Theorem A1 (`V57` Track A) — Split Schur Real/Imaginary Frobenius Budgets &
    Perron–Eberlein Commutator Lower Bound:**
    1. For ANY real matrix `B`, setting `G_P = -(B + Bᵀ)` and `K_P = (1/2)(B - Bᵀ)`,
       `[B, Bᵀ] = [G_P, K_P]` identically.
    2. For ANY complex upper-triangular Schur form `T = Λ + N` (`T_{ij} = 0` for `j < i`,
       `N = T - diag(T)`), the Hermitian part `H = (1/2)(T + Tᴴ)` and skew-Hermitian part
       `S = (1/2)(T - Tᴴ)` obey the exact split budgets
       `‖H‖_F² = ∑ (Re T_{ii})² + (1/2) ‖N‖_F²` and `‖S‖_F² = ∑ (Im T_{ii})² + (1/2) ‖N‖_F²`.
    3. If `‖T_{ii}‖ ≤ a` (`a ≥ 0`) for all `i`, then
       `‖[T, Tᴴ]‖_F ≤ √2 ‖N‖_F (2 a + ‖N‖_F)`. -/
theorem split_schur_real_imag_budgets {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin m) ℂ) (hUT : ∀ i j : Fin m, j < i → T i j = 0)
    {a : ℝ} (ha : 0 ≤ a) (hspec : ∀ i : Fin m, ‖T i i‖ ≤ a) :
    let GP : Matrix (Fin m) (Fin m) ℝ := -(B + B.transpose)
    let KP : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (B - B.transpose)
    let Λ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i => T i i
    let N : Matrix (Fin m) (Fin m) ℂ := T - Λ
    let H : Matrix (Fin m) (Fin m) ℂ := (1 / 2 : ℂ) • (T + T.conjTranspose)
    let S : Matrix (Fin m) (Fin m) ℂ := (1 / 2 : ℂ) • (T - T.conjTranspose)
    (B * B.transpose - B.transpose * B = GP * KP - KP * GP) ∧
    (frobNormSqC H = (∑ i : Fin m, (T i i).re ^ 2) + (1 / 2 : ℝ) * frobNormSqC N) ∧
    (frobNormSqC S = (∑ i : Fin m, (T i i).im ^ 2) + (1 / 2 : ℝ) * frobNormSqC N) ∧
    (Real.sqrt (frobNormSqC (T * T.conjTranspose - T.conjTranspose * T)) ≤
      Real.sqrt 2 * Real.sqrt (frobNormSqC N) * (2 * a + Real.sqrt (frobNormSqC N))) := by
  intro GP KP Λ N H S
  have hN_diag : ∀ i : Fin m, N i i = 0 := fun i => by simp [N, Λ]
  have hN_lower : ∀ i j : Fin m, j < i → N i j = 0 := fun i j hji => by
    simp [N, Λ, hUT i j hji, ne_of_gt hji]
  have hN_upper : ∀ i j : Fin m, i < j → N i j = T i j := fun i j hij => by
    simp [N, Λ, ne_of_lt hij]
  have hN_nn : 0 ≤ frobNormSqC N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hnorm_star : ∀ z : ℂ, ‖star z‖ = ‖z‖ := fun z => Complex.norm_conj z
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `[B, Bᵀ] = [G_P, K_P]`
    ext i j
    simp only [GP, KP, Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  · -- Part 2a: `‖H‖_F² = ∑ (Re T_ii)² + (1/2) ‖N‖_F²`
    have hsplit : ∀ i j : Fin m, ‖H i j‖ ^ 2 =
        (if i = j then (T i i).re ^ 2 else 0) +
        (1 / 4 : ℝ) * ‖N i j‖ ^ 2 + (1 / 4 : ℝ) * ‖N j i‖ ^ 2 := fun i j => by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hTji : T j i = 0 := hUT j i hij
        have hNji : N j i = 0 := hN_lower j i hij
        have hHij : H i j = (1 / 2 : ℂ) * N i j := by
          simp [H, Matrix.conjTranspose_apply, hTji, hN_upper i j hij]
        rw [hHij, norm_mul, hhalf_norm, hNji, norm_zero]
        simp only [ne_of_lt hij, ↓reduceIte]; ring
      · have hHii : H i i = ((T i i).re : ℂ) := by
          simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
            Complex.star_def]
          apply Complex.ext
          · simp; ring
          · simp
        rw [hHii, Complex.norm_real, Real.norm_eq_abs, sq_abs, hN_diag i, norm_zero]
        simp only [↓reduceIte]; ring
      · have hTij : T i j = 0 := hUT i j hji
        have hNij : N i j = 0 := hN_lower i j hji
        have hHij : H i j = (1 / 2 : ℂ) * star (N j i) := by
          simp [H, Matrix.conjTranspose_apply, hTij, hN_upper j i hji]
        rw [hHij, norm_mul, hhalf_norm, hnorm_star, hNij, norm_zero]
        simp only [ne_of_gt hji, ↓reduceIte]; ring
    unfold frobNormSqC
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    have hsw : ∑ i : Fin m, ∑ j : Fin m, ‖N j i‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖N i j‖ ^ 2 :=
      Finset.sum_comm
    rw [hsw]; ring
  · -- Part 2b: `‖S‖_F² = ∑ (Im T_ii)² + (1/2) ‖N‖_F²`
    have hsplit : ∀ i j : Fin m, ‖S i j‖ ^ 2 =
        (if i = j then (T i i).im ^ 2 else 0) +
        (1 / 4 : ℝ) * ‖N i j‖ ^ 2 + (1 / 4 : ℝ) * ‖N j i‖ ^ 2 := fun i j => by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hTji : T j i = 0 := hUT j i hij
        have hNji : N j i = 0 := hN_lower j i hij
        have hSij : S i j = (1 / 2 : ℂ) * N i j := by
          simp [S, Matrix.conjTranspose_apply, hTji, hN_upper i j hij]
        rw [hSij, norm_mul, hhalf_norm, hNji, norm_zero]
        simp only [ne_of_lt hij, ↓reduceIte]; ring
      · have hSii : S i i = ⟨0, (T i i).im⟩ := by
          simp only [S, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
            Complex.star_def]
          apply Complex.ext
          · simp
          · simp; ring
        have hnsq : ‖(⟨0, (T i i).im⟩ : ℂ)‖ ^ 2 = (T i i).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        rw [hSii, hnsq, hN_diag i, norm_zero]
        simp only [↓reduceIte]; ring
      · have hTij : T i j = 0 := hUT i j hji
        have hNij : N i j = 0 := hN_lower i j hji
        have hSij : S i j = -(1 / 2 : ℂ) * star (N j i) := by
          simp [S, Matrix.conjTranspose_apply, hTij, hN_upper j i hji]
        rw [hSij, norm_mul, norm_neg, hhalf_norm, hnorm_star, hNij, norm_zero]
        simp only [ne_of_gt hji, ↓reduceIte]; ring
    unfold frobNormSqC
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    have hsw : ∑ i : Fin m, ∑ j : Fin m, ‖N j i‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖N i j‖ ^ 2 :=
      Finset.sum_comm
    rw [hsw]; ring
  · -- Part 3: Perron–Eberlein commutator bound `‖[T, Tᴴ]‖_F ≤ √2 ‖N‖_F (2a + ‖N‖_F)`
    have hT_eq : T = Λ + N := by simp [N]
    let L : Matrix (Fin m) (Fin m) ℂ := Λ * N.conjTranspose - N.conjTranspose * Λ
    let U : Matrix (Fin m) (Fin m) ℂ := N * Λ.conjTranspose - Λ.conjTranspose * N
    let C : Matrix (Fin m) (Fin m) ℂ := N * N.conjTranspose - N.conjTranspose * N
    have hcomm_eq : T * T.conjTranspose - T.conjTranspose * T = (L + U) + C := by
      have hΛcomm : Λ * Λ.conjTranspose = Λ.conjTranspose * Λ := by
        ext i j; simp [Λ, Matrix.mul_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp [mul_comm]
        · simp [hij]
      rw [hT_eq, Matrix.conjTranspose_add]
      simp only [Matrix.add_mul, Matrix.mul_add, hΛcomm]
      dsimp [L, U, C]; abel
    -- Step 3a: `‖L + U‖_F² ≤ 8 a² ‖N‖_F²`
    have hLU_bd : frobNormSqC (L + U) ≤ 8 * a ^ 2 * frobNormSqC N := by
      have hpt : ∀ i j : Fin m, ‖(L + U) i j‖ ^ 2 ≤
          4 * a ^ 2 * (‖N i j‖ ^ 2 + ‖N j i‖ ^ 2) := fun i j => by
        have hLij : L i j = (T i i - T j j) * star (N j i) := by
          simp only [L, Λ, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Matrix.conjTranspose_apply]; ring
        have hUij : U i j = (star (T j j) - star (T i i)) * N i j := by
          have hΛH : Λ.conjTranspose = Matrix.diagonal fun k => star (T k k) := by
            ext r s; simp [Λ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : r = s <;> simp [h, eq_comm]
          simp only [U, hΛH, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
        have hdiff_bd : ‖T i i - T j j‖ ≤ 2 * a :=
          (norm_sub_le (T i i) (T j j)).trans (by linarith [hspec i, hspec j])
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hNji : N j i = 0 := hN_lower j i hij
          have hval : (L + U) i j = (star (T j j) - star (T i i)) * N i j := by
            simp [Matrix.add_apply, hLij, hUij, hNji]
          rw [hval, norm_mul, ← star_sub, hnorm_star, norm_sub_rev, hNji, norm_zero]
          have hsq : ‖T i i - T j j‖ ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2
          nlinarith [sq_nonneg ‖N i j‖]
        · simp [Matrix.add_apply, hLij, hUij, hN_diag i]
        · have hNij : N i j = 0 := hN_lower i j hji
          have hval : (L + U) i j = (T i i - T j j) * star (N j i) := by
            simp [Matrix.add_apply, hLij, hUij, hNij]
          rw [hval, norm_mul, hnorm_star, hNij, norm_zero]
          have hsq : ‖T i i - T j j‖ ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2
          nlinarith [sq_nonneg ‖N j i‖]
      calc frobNormSqC (L + U)
          ≤ ∑ i : Fin m, ∑ j : Fin m, 4 * a ^ 2 * (‖N i j‖ ^ 2 + ‖N j i‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = 8 * a ^ 2 * frobNormSqC N := by
              unfold frobNormSqC
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hsw : ∑ i : Fin m, ∑ j : Fin m, ‖N j i‖ ^ 2 =
                  ∑ i : Fin m, ∑ j : Fin m, ‖N i j‖ ^ 2 := Finset.sum_comm
              rw [hsw]; ring
    -- Step 3b: `‖[N, Nᴴ]‖_F² ≤ 2 ‖N‖_F⁴` via `tr((NNᴴ - NᴴN)²) = ‖NNᴴ‖_F² + ‖NᴴN‖_F² - 2 ‖N²‖_F²`.
    have hC_bd : frobNormSqC C ≤ 2 * (frobNormSqC N) ^ 2 := by
      have hfrob_tr : ∀ X : Matrix (Fin m) (Fin m) ℂ,
          (frobNormSqC X : ℂ) = Matrix.trace (X * X.conjTranspose) := fun X => by
        unfold frobNormSqC
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hC_herm : C.conjTranspose = C := by
        simp [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have htr_expand : Matrix.trace (C * C.conjTranspose) =
          Matrix.trace ((N * N.conjTranspose) * (N * N.conjTranspose).conjTranspose) +
          Matrix.trace ((N.conjTranspose * N) * (N.conjTranspose * N).conjTranspose) -
          2 * Matrix.trace ((N * N) * (N * N).conjTranspose) := by
        rw [hC_herm]
        have h1 : C * C = (N * N.conjTranspose) * (N * N.conjTranspose) +
            (N.conjTranspose * N) * (N.conjTranspose * N) -
            (N * N.conjTranspose) * (N.conjTranspose * N) -
            (N.conjTranspose * N) * (N * N.conjTranspose) := by
          dsimp [C]; noncomm_ring
        have hH1 : (N * N.conjTranspose).conjTranspose = N * N.conjTranspose := by
          simp [Matrix.conjTranspose_mul]
        have hH2 : (N.conjTranspose * N).conjTranspose = N.conjTranspose * N := by
          simp [Matrix.conjTranspose_mul]
        have hN2H : (N * N).conjTranspose = N.conjTranspose * N.conjTranspose := by
          simp [Matrix.conjTranspose_mul]
        have htrA : Matrix.trace ((N * N.conjTranspose) * (N.conjTranspose * N)) =
            Matrix.trace ((N * N) * (N * N).conjTranspose) := by
          calc Matrix.trace ((N * N.conjTranspose) * (N.conjTranspose * N))
              = Matrix.trace ((N * (N.conjTranspose * N.conjTranspose)) * N) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (N * (N * (N.conjTranspose * N.conjTranspose))) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((N * N) * (N * N).conjTranspose) := by rw [hN2H]; simp only [Matrix.mul_assoc]
        have htrB : Matrix.trace ((N.conjTranspose * N) * (N * N.conjTranspose)) =
            Matrix.trace ((N * N) * (N * N).conjTranspose) := by
          calc Matrix.trace ((N.conjTranspose * N) * (N * N.conjTranspose))
              = Matrix.trace (N.conjTranspose * ((N * N) * N.conjTranspose)) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (((N * N) * N.conjTranspose) * N.conjTranspose) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((N * N) * (N * N).conjTranspose) := by rw [hN2H]; simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hH1, hH2, htrA, htrB]; ring
      have hreal_id : frobNormSqC C =
          frobNormSqC (N * N.conjTranspose) + frobNormSqC (N.conjTranspose * N) -
            2 * frobNormSqC (N * N) := by
        have hC_eq : (frobNormSqC C : ℂ) =
            ((frobNormSqC (N * N.conjTranspose) + frobNormSqC (N.conjTranspose * N) -
              2 * frobNormSqC (N * N) : ℝ) : ℂ) := by
          rw [hfrob_tr C, htr_expand, ← hfrob_tr (N * N.conjTranspose),
            ← hfrob_tr (N.conjTranspose * N), ← hfrob_tr (N * N)]
          push_cast; rfl
        exact Complex.ofReal_injective hC_eq
      have hmul_submult : ∀ X Y : Matrix (Fin m) (Fin m) ℂ,
          frobNormSqC (X * Y) ≤ frobNormSqC X * frobNormSqC Y := fun X Y => by
        unfold frobNormSqC
        have hpt : ∀ i j : Fin m, ‖(X * Y) i j‖ ^ 2 ≤
            (∑ k : Fin m, ‖X i k‖ ^ 2) * (∑ k : Fin m, ‖Y k j‖ ^ 2) := fun i j => by
          rw [Matrix.mul_apply]
          have htri : ‖∑ k : Fin m, X i k * Y k j‖ ≤ ∑ k : Fin m, ‖X i k‖ * ‖Y k j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖X i k‖) (fun k => ‖Y k j‖))
        calc ∑ i : Fin m, ∑ j : Fin m, ‖(X * Y) i j‖ ^ 2
            ≤ ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin m, ‖X i k‖ ^ 2) * (∑ k : Fin m, ‖Y k j‖ ^ 2) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
          _ = (∑ i : Fin m, ∑ k : Fin m, ‖X i k‖ ^ 2) * (∑ k : Fin m, ∑ j : Fin m, ‖Y k j‖ ^ 2) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                congr 1; exact Finset.sum_comm
      have hNH : frobNormSqC N.conjTranspose = frobNormSqC N := by
        unfold frobNormSqC; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp [Matrix.conjTranspose_apply]
      have hN2_nn : 0 ≤ frobNormSqC (N * N) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := hmul_submult N N.conjTranspose
      have h2 := hmul_submult N.conjTranspose N
      rw [hNH] at h1 h2; nlinarith
    -- Step 3c: Frobenius triangle inequality `√‖(L+U)+C‖_F² ≤ √‖L+U‖_F² + √‖C‖_F²`
    have htri_frob : ∀ X Y : Matrix (Fin m) (Fin m) ℂ,
        Real.sqrt (frobNormSqC (X + Y)) ≤ Real.sqrt (frobNormSqC X) + Real.sqrt (frobNormSqC Y) :=
      fun X Y => by
        have hX_nn : 0 ≤ frobNormSqC X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hY_nn : 0 ≤ frobNormSqC Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hcs : ∑ i : Fin m, ∑ j : Fin m, ‖X i j‖ * ‖Y i j‖ ≤
            Real.sqrt (frobNormSqC X) * Real.sqrt (frobNormSqC Y) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ)
            (fun p : Fin m × Fin m => ‖X p.1 p.2‖) (fun p : Fin m × Fin m => ‖Y p.1 p.2‖)
          rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h1
          have h2 : (∑ i : Fin m, ∑ j : Fin m, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤
              (Real.sqrt (frobNormSqC X) * Real.sqrt (frobNormSqC Y)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]; exact h1
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (norm_nonneg (X i j)) (norm_nonneg (Y i j)),
            mul_nonneg (Real.sqrt_nonneg (frobNormSqC X)) (Real.sqrt_nonneg (frobNormSqC Y))]
        have hsq : frobNormSqC (X + Y) ≤ frobNormSqC X + frobNormSqC Y +
            2 * ∑ i : Fin m, ∑ j : Fin m, ‖X i j‖ * ‖Y i j‖ := by
          unfold frobNormSqC
          have hpt : ∀ i j : Fin m, ‖(X + Y) i j‖ ^ 2 ≤ ‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) :=
            fun i j => by
              have hle := norm_add_le (X i j) (Y i j)
              have hsq' := pow_le_pow_left₀ (norm_nonneg _) hle 2
              rw [Matrix.add_apply]; linarith only [hsq', show (‖X i j‖ + ‖Y i j‖) ^ 2 = ‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) by ring]
          calc ∑ i : Fin m, ∑ j : Fin m, ‖(X + Y) i j‖ ^ 2
              ≤ ∑ i : Fin m, ∑ j : Fin m, (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖)) :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
            _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [add_sq, Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]; linarith
    rw [hcomm_eq]
    have hLU_rt : Real.sqrt (frobNormSqC (L + U)) ≤ 2 * Real.sqrt 2 * a * Real.sqrt (frobNormSqC N) := by
      refine (Real.sqrt_le_sqrt hLU_bd).trans ?_
      have h8 : 8 * a ^ 2 * frobNormSqC N = (2 * Real.sqrt 2 * a * Real.sqrt (frobNormSqC N)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hN_nn]; ring
      rw [h8, Real.sqrt_sq (by positivity)]
    have hC_rt : Real.sqrt (frobNormSqC C) ≤ Real.sqrt 2 * frobNormSqC N := by
      refine (Real.sqrt_le_sqrt hC_bd).trans ?_
      have h2 : 2 * (frobNormSqC N) ^ 2 = (Real.sqrt 2 * frobNormSqC N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h2, Real.sqrt_sq (by positivity)]
    have hN_sq : Real.sqrt (frobNormSqC N) * Real.sqrt (frobNormSqC N) = frobNormSqC N :=
      Real.mul_self_sqrt hN_nn
    calc Real.sqrt (frobNormSqC ((L + U) + C))
        ≤ Real.sqrt (frobNormSqC (L + U)) + Real.sqrt (frobNormSqC C) := htri_frob (L + U) C
      _ ≤ 2 * Real.sqrt 2 * a * Real.sqrt (frobNormSqC N) + Real.sqrt 2 * frobNormSqC N := by linarith
      _ = Real.sqrt 2 * Real.sqrt (frobNormSqC N) * (2 * a + Real.sqrt (frobNormSqC N)) := by
            linear_combination -Real.sqrt 2 * hN_sq

/-! ### Section 2.3 — Upgraded Schur + Constant-3 RHP Closure for `L09` (`q = 3, 4`) (`Thm A3`) -/

/-- Exact telescoping upper bound for partial sums of `2 / (1 - t)³ = ∑_{k=0}^∞ (k+1)(k+2) t^k`. -/
private lemma perron_cubic_partial_sum_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * t ^ k ≤ 2 / (1 - t) ^ 3 := by
  have hid : (1 - t) ^ 3 * (∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * t ^ k) =
      2 - t ^ (N + 1) * (((N + 2 : ℕ) : ℝ) * ((N + 3 : ℕ) : ℝ) * (1 - t) ^ 2 +
        2 * ((N + 3 : ℕ) : ℝ) * t * (1 - t) + 2 * t ^ 2) := by
    induction N with
    | zero => simp; ring
    | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast; ring
  have h1t_pos : 0 < (1 - t) ^ 3 := pow_pos (by linarith) 3
  have hrem_nn : 0 ≤ t ^ (N + 1) * (((N + 2 : ℕ) : ℝ) * ((N + 3 : ℕ) : ℝ) * (1 - t) ^ 2 +
      2 * ((N + 3 : ℕ) : ℝ) * t * (1 - t) + 2 * t ^ 2) := by
    have h1t : 0 ≤ 1 - t := by linarith
    positivity
  rw [le_div_iff₀ h1t_pos]
  nlinarith

/-- Calculus-free log-concavity minimum principle for `(A + B R) * (1 - c R)^5` on `[R1, R2]`
    via weighted AM–GM (`Real.geom_mean_le_arith_mean2_weighted`). -/
private lemma affine_pow5_min_at_endpoints {A B c R1 R2 R : ℝ}
    (hR1 : R1 ≤ R) (hR2 : R ≤ R2)
    (hL1 : 0 < A + B * R1) (hL2 : 0 < A + B * R2)
    (hC1 : 0 < 1 - c * R1) (hC2 : 0 < 1 - c * R2) :
    min ((A + B * R1) * (1 - c * R1) ^ 5) ((A + B * R2) * (1 - c * R2) ^ 5) ≤
      (A + B * R) * (1 - c * R) ^ 5 := by
  by_cases hEq : R1 = R2
  · have hR : R = R1 := le_antisymm (hEq ▸ hR2) hR1
    rw [hR, ← hEq, min_self]
  · have hdiff : 0 < R2 - R1 := sub_pos.mpr (lt_of_le_of_ne (hR1.trans hR2) hEq)
    let w2 : ℝ := (R - R1) / (R2 - R1)
    let w1 : ℝ := 1 - w2
    have hw2_nn : 0 ≤ w2 := div_nonneg (by linarith) hdiff.le
    have hw1_nn : 0 ≤ w1 := by dsimp [w1, w2]; rw [sub_nonneg, div_le_one hdiff]; linarith
    have hw_sum : w1 + w2 = 1 := by dsimp [w1]; ring
    have hR_conv : R = w1 * R1 + w2 * R2 := by dsimp [w1, w2]; field_simp [hdiff.ne']; ring
    have hL_conv : A + B * R = w1 * (A + B * R1) + w2 * (A + B * R2) := by
      rw [hR_conv]; nlinarith [hw_sum]
    have hC_conv : 1 - c * R = w1 * (1 - c * R1) + w2 * (1 - c * R2) := by
      rw [hR_conv]; nlinarith [hw_sum]
    have hL_ge : (A + B * R1) ^ w1 * (A + B * R2) ^ w2 ≤ A + B * R := by
      rw [hL_conv]; exact Real.geom_mean_le_arith_mean2_weighted hw1_nn hw2_nn hL1.le hL2.le hw_sum
    have hC_ge : (1 - c * R1) ^ w1 * (1 - c * R2) ^ w2 ≤ 1 - c * R := by
      rw [hC_conv]; exact Real.geom_mean_le_arith_mean2_weighted hw1_nn hw2_nn hC1.le hC2.le hw_sum
    have hC5_ge : ((1 - c * R1) ^ 5) ^ w1 * ((1 - c * R2) ^ 5) ^ w2 ≤ (1 - c * R) ^ 5 := by
      have h1 := pow_le_pow_left₀ (by positivity) hC_ge 5
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hC1.le,
        ← Real.rpow_mul hC2.le, mul_comm w1, mul_comm w2, Real.rpow_mul hC1.le,
        Real.rpow_mul hC2.le, Real.rpow_natCast, Real.rpow_natCast] at h1
      exact h1
    let f1 := (A + B * R1) * (1 - c * R1) ^ 5
    let f2 := (A + B * R2) * (1 - c * R2) ^ 5
    have hf1 : 0 < f1 := by positivity
    have hf2 : 0 < f2 := by positivity
    have hprod : f1 ^ w1 * f2 ^ w2 ≤ (A + B * R) * (1 - c * R) ^ 5 := by
      have hmul := mul_le_mul hL_ge hC5_ge (by positivity) (by linarith [hL_ge, show 0 ≤ (A + B * R1) ^ w1 * (A + B * R2) ^ w2 by positivity])
      dsimp [f1, f2]
      rw [Real.mul_rpow hL1.le (by positivity), Real.mul_rpow hL2.le (by positivity)]
      linarith
    have hmin_le : min f1 f2 ≤ f1 ^ w1 * f2 ^ w2 := by
      have hm_nn : 0 ≤ min f1 f2 := le_min hf1.le hf2.le
      calc min f1 f2 = (min f1 f2) ^ (w1 + w2) := by rw [hw_sum, Real.rpow_one]
        _ = (min f1 f2) ^ w1 * (min f1 f2) ^ w2 := Real.rpow_add (lt_min hf1 hf2) w1 w2
        _ ≤ f1 ^ w1 * f2 ^ w2 := mul_le_mul (Real.rpow_le_rpow hm_nn (min_le_left _ _) hw1_nn)
            (Real.rpow_le_rpow hm_nn (min_le_right _ _) hw2_nn) (by positivity) (by positivity)
    exact hmin_le.trans hprod

/-- Exact zero-subdivision Bernstein certificates for the 4 degree-7 endpoint polynomials of
    Theorem A3 (`q = 3` on `[1/3, 1/2]` and `q = 4` on `[1/4, 1/3]`). -/
private lemma schur_rhp_endpoint_bernstein_q3 {a : ℝ} (ha1 : 1 / 3 ≤ a) (ha2 : a ≤ 1 / 2) :
    let u_tau : ℝ := 13 / 50
    let K_num : ℝ := 24 * (2 * u_tau ^ 2 - 4 * u_tau ^ 4)
    let u_min : ℝ := 25 / 234
    let u_cap : ℝ := 3 / 5
    K_num * a ^ 7 ≤ (35 / 36 : ℝ) ^ 5 *
        (a ^ 2 * lhpSurplusCoeff 3 2 a + u_min * a * lhpSurplusCoeff 3 3 a +
          u_min ^ 2 * lhpSurplusCoeff 3 4 a) ∧
    K_num * a ^ 7 ≤ (1 - u_cap * u_tau) ^ 5 *
        (a ^ 2 * lhpSurplusCoeff 3 2 a + u_cap * a * lhpSurplusCoeff 3 3 a +
          u_cap * u_min * lhpSurplusCoeff 3 4 a) := by
  intro u_tau K_num u_min u_cap
  let u : ℝ := 3 - 6 * a
  let t : ℝ := 6 * a - 2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hc2 : lhpSurplusCoeff 3 2 a =
      12 * a ^ 5 - -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3) / 2 := by
    unfold lhpSurplusCoeff fredholmTaylorCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]; left; ring
  have hc3 : lhpSurplusCoeff 3 3 a =
      20 * a ^ 6 - -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4) / 6 := by
    unfold lhpSurplusCoeff fredholmTaylorCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]; left; ring
  have hc4 : lhpSurplusCoeff 3 4 a =
      30 * a ^ 7 - -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5) / 24 := by
    unfold lhpSurplusCoeff fredholmTaylorCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]; left; ring
  rw [hc2, hc3, hc4]
  constructor
  · have hbern : (35 / 36 : ℝ) ^ 5 *
        (a ^ 2 * (12 * a ^ 5 - -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3) / 2) +
          u_min * a * (20 * a ^ 6 - -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4) / 6) +
          u_min ^ 2 * (30 * a ^ 7 - -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5) / 24)) -
        K_num * a ^ 7 =
        (1391278173712562873 / 1414239753045600000000 : ℝ) * u ^ 7 +
        7 * (6969276147114251119 / 2828479506091200000000 : ℝ) * u ^ 6 * t +
        21 * (97055351248447212077 / 15085224032486400000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (24972030503688142117 / 1676136003609600000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (12779970941599117747 / 419034000902400000000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (251385024981357368327 / 4469696009625600000000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (565380242888740127279 / 5959594679500800000000 : ℝ) * u * t ^ 6 +
        (293772405596591743327 / 1986531559833600000000 : ℝ) * t ^ 7 := by
      dsimp [u, t, u_tau, K_num, u_min]; ring
    linarith [hbern, show 0 ≤
        (1391278173712562873 / 1414239753045600000000 : ℝ) * u ^ 7 +
        7 * (6969276147114251119 / 2828479506091200000000 : ℝ) * u ^ 6 * t +
        21 * (97055351248447212077 / 15085224032486400000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (24972030503688142117 / 1676136003609600000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (12779970941599117747 / 419034000902400000000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (251385024981357368327 / 4469696009625600000000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (565380242888740127279 / 5959594679500800000000 : ℝ) * u * t ^ 6 +
        (293772405596591743327 / 1986531559833600000000 : ℝ) * t ^ 7 by positivity]
  · have hbern : (1 - u_cap * u_tau) ^ 5 *
        (a ^ 2 * (12 * a ^ 5 - -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3) / 2) +
          u_cap * a * (20 * a ^ 6 - -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4) / 6) +
          u_cap * u_min * (30 * a ^ 7 - -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5) / 24)) -
        K_num * a ^ 7 =
        (19006824845621 / 8329394531250000 : ℝ) * u ^ 7 +
        7 * (54885611327623747 / 11661152343750000000 : ℝ) * u ^ 6 * t +
        21 * (297170850964787251 / 31096406250000000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (12568533686711557 / 691031250000000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (22251523887534787 / 691031250000000000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (70200441669558367 / 1316250000000000000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (1023951793738796569 / 12285000000000000000 : ℝ) * u * t ^ 6 +
        (14499134510882851 / 117000000000000000 : ℝ) * t ^ 7 := by
      dsimp [u, t, u_tau, K_num, u_min, u_cap]; ring
    linarith [hbern, show 0 ≤
        (19006824845621 / 8329394531250000 : ℝ) * u ^ 7 +
        7 * (54885611327623747 / 11661152343750000000 : ℝ) * u ^ 6 * t +
        21 * (297170850964787251 / 31096406250000000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (12568533686711557 / 691031250000000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (22251523887534787 / 691031250000000000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (70200441669558367 / 1316250000000000000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (1023951793738796569 / 12285000000000000000 : ℝ) * u * t ^ 6 +
        (14499134510882851 / 117000000000000000 : ℝ) * t ^ 7 by positivity]

private lemma schur_rhp_endpoint_bernstein_q4 {a : ℝ} (ha1 : 1 / 4 ≤ a) (ha2 : a ≤ 1 / 3) :
    let u_tau : ℝ := 13 / 50
    let K_num : ℝ := 24 * (2 * u_tau ^ 2 - 4 * u_tau ^ 4)
    let u_min : ℝ := 25 / 234
    let u_cap : ℝ := 2 / 3
    K_num * a ^ 7 ≤ (35 / 36 : ℝ) ^ 5 *
        (a ^ 2 * lhpSurplusCoeff 4 2 a + u_min * a * lhpSurplusCoeff 4 3 a +
          u_min ^ 2 * lhpSurplusCoeff 4 4 a) ∧
    K_num * a ^ 7 ≤ (1 - u_cap * u_tau) ^ 5 *
        (a ^ 2 * lhpSurplusCoeff 4 2 a + u_cap * a * lhpSurplusCoeff 4 3 a +
          u_cap * u_min * lhpSurplusCoeff 4 4 a) := by
  intro u_tau K_num u_min u_cap
  let u : ℝ := 4 - 12 * a
  let t : ℝ := 12 * a - 3
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hc2 : lhpSurplusCoeff 4 2 a =
      12 * a ^ 5 - -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3 - 10 * (1 - 3 * a) ^ 3) / 2 := by
    unfold lhpSurplusCoeff fredholmTaylorCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]; left; ring
  have hc3 : lhpSurplusCoeff 4 3 a =
      20 * a ^ 6 - -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4 - 20 * (1 - 3 * a) ^ 4) / 6 := by
    unfold lhpSurplusCoeff fredholmTaylorCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]; left; ring
  have hc4 : lhpSurplusCoeff 4 4 a =
      30 * a ^ 7 - -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5 - 35 * (1 - 3 * a) ^ 5) / 24 := by
    unfold lhpSurplusCoeff fredholmTaylorCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose, Nat.factorial]; left; ring
  rw [hc2, hc3, hc4]
  constructor
  · have hbern : (35 / 36 : ℝ) ^ 5 *
        (a ^ 2 * (12 * a ^ 5 - -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3 - 10 * (1 - 3 * a) ^ 3) / 2) +
          u_min * a * (20 * a ^ 6 - -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4 - 20 * (1 - 3 * a) ^ 4) / 6) +
          u_min ^ 2 * (30 * a ^ 7 - -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5 - 35 * (1 - 3 * a) ^ 5) / 24)) -
        K_num * a ^ 7 =
        (4266563600958656623 / 10594834985779200000000 : ℝ) * u ^ 7 +
        7 * (10698288239399407369 / 23838378718003200000000 : ℝ) * u ^ 6 * t +
        21 * (7078334432064881203 / 15892252478668800000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (127366409997120221 / 343822769971200000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (396248279361164249 / 1676136003609600000000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (844579913021912453 / 6704544014438400000000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (1378392895161126119 / 5656959012182400000000 : ℝ) * u * t ^ 6 +
        (1391278173712562873 / 1414239753045600000000 : ℝ) * t ^ 7 := by
      dsimp [u, t, u_tau, K_num, u_min]; ring
    linarith [hbern, show 0 ≤
        (4266563600958656623 / 10594834985779200000000 : ℝ) * u ^ 7 +
        7 * (10698288239399407369 / 23838378718003200000000 : ℝ) * u ^ 6 * t +
        21 * (7078334432064881203 / 15892252478668800000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (127366409997120221 / 343822769971200000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (396248279361164249 / 1676136003609600000000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (844579913021912453 / 6704544014438400000000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (1378392895161126119 / 5656959012182400000000 : ℝ) * u * t ^ 6 +
        (1391278173712562873 / 1414239753045600000000 : ℝ) * t ^ 7 by positivity]
  · have hbern : (1 - u_cap * u_tau) ^ 5 *
        (a ^ 2 * (12 * a ^ 5 - -(5 * a - 1) * (1 - 5 * (1 - a) ^ 3 + 10 * (1 - 2 * a) ^ 3 - 10 * (1 - 3 * a) ^ 3) / 2) +
          u_cap * a * (20 * a ^ 6 - -(6 * a - 1) * (1 - 6 * (1 - a) ^ 4 + 15 * (1 - 2 * a) ^ 4 - 20 * (1 - 3 * a) ^ 4) / 6) +
          u_cap * u_min * (30 * a ^ 7 - -(7 * a - 1) * (1 - 7 * (1 - a) ^ 5 + 21 * (1 - 2 * a) ^ 5 - 35 * (1 - 3 * a) ^ 5) / 24)) -
        K_num * a ^ 7 =
        (253651273469 / 1364688000000000 : ℝ) * u ^ 7 +
        7 * (19315543685437 / 107469180000000000 : ℝ) * u ^ 6 * t +
        21 * (1388745977681 / 8955765000000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (213336344507 / 1550036250000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (2932321524943 / 15112853437500000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (1662440661241 / 3778213359375000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (3804998135243 / 3643277167968750 : ℝ) * u * t ^ 6 +
        (4060041634306 / 1821638583984375 : ℝ) * t ^ 7 := by
      dsimp [u, t, u_tau, K_num, u_min, u_cap]; ring
    linarith [hbern, show 0 ≤
        (253651273469 / 1364688000000000 : ℝ) * u ^ 7 +
        7 * (19315543685437 / 107469180000000000 : ℝ) * u ^ 6 * t +
        21 * (1388745977681 / 8955765000000000 : ℝ) * u ^ 5 * t ^ 2 +
        35 * (213336344507 / 1550036250000000 : ℝ) * u ^ 4 * t ^ 3 +
        35 * (2932321524943 / 15112853437500000 : ℝ) * u ^ 3 * t ^ 4 +
        21 * (1662440661241 / 3778213359375000 : ℝ) * u ^ 2 * t ^ 5 +
        7 * (3804998135243 / 3643277167968750 : ℝ) * u * t ^ 6 +
        (4060041634306 / 1821638583984375 : ℝ) * t ^ 7 by positivity]

private lemma schur_rhp_zone2_psi_ge {q : ℕ} {a R : ℝ}
    (hq_cases : (q = 3 ∧ 1 / 3 ≤ a ∧ a ≤ 1 / 2 ∧ R ≤ 3 / (5 * a)) ∨
                (q = 4 ∧ 1 / 4 ≤ a ∧ a ≤ 1 / 3 ∧ R ≤ 2 / (3 * a)))
    (hR0 : 0 ≤ R) (ha_pos : 0 < a) (hRa_lt1 : R * a < 1)
    (hR_ge_min : (25 / 234 : ℝ) / a ≤ R)
    (hc4_nn : 0 ≤ lhpSurplusCoeff q 4 a) :
    (24 * (2 * (13 / 50 : ℝ) ^ 2 - 4 * (13 / 50 : ℝ) ^ 4)) * a ^ 5 ≤
      (lhpSurplusCoeff q 2 a + lhpSurplusCoeff q 3 a * R + lhpSurplusCoeff q 4 a * R ^ 2) *
        (1 - R * (13 / 50 : ℝ) * a) ^ 5 := by
  let u_tau : ℝ := 13 / 50
  let K_num : ℝ := 24 * (2 * u_tau ^ 2 - 4 * u_tau ^ 4)
  let u_min : ℝ := 25 / 234
  let R_min : ℝ := u_min / a
  have h1Ru_pos : 0 < 1 - R * u_tau * a := by
    have h1 : R * u_tau * a = u_tau * (R * a) := by ring
    have hRa_nn : 0 ≤ R * a := mul_nonneg hR0 ha_pos.le
    dsimp [u_tau] at h1 ⊢; linarith only [h1, hRa_lt1, hRa_nn]
  have hlin : lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R ≤
      lhpSurplusCoeff q 2 a + lhpSurplusCoeff q 3 a * R + lhpSurplusCoeff q 4 a * R ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_ge_min hc4_nn) hR0
    dsimp [R_min, u_min]; linarith only [h1]
  have hcheck_ucap : ∀ u_cap : ℝ, u_cap ≤ 2 / 3 → R ≤ u_cap / a →
      (K_num * a ^ 7 ≤ (35 / 36 : ℝ) ^ 5 *
        (a ^ 2 * lhpSurplusCoeff q 2 a + u_min * a * lhpSurplusCoeff q 3 a +
          u_min ^ 2 * lhpSurplusCoeff q 4 a)) →
      (K_num * a ^ 7 ≤ (1 - u_cap * u_tau) ^ 5 *
        (a ^ 2 * lhpSurplusCoeff q 2 a + u_cap * a * lhpSurplusCoeff q 3 a +
          u_cap * u_min * lhpSurplusCoeff q 4 a)) →
      K_num * a ^ 5 ≤
        (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R) *
          (1 - R * u_tau * a) ^ 5 := fun u_cap hucap_le hR_le hE1 hE2 => by
    let R_max : ℝ := u_cap / a
    have hC1 : 1 - (u_tau * a) * R_min = 35 / 36 := by
      dsimp [R_min, u_min, u_tau]; field_simp [ha_pos.ne']; ring
    have hC2 : 1 - (u_tau * a) * R_max = 1 - u_cap * u_tau := by
      dsimp [R_max]; field_simp [ha_pos.ne']
    have hC1_pos : 0 < 1 - (u_tau * a) * R_min := by rw [hC1]; norm_num
    have hC2_pos : 0 < 1 - (u_tau * a) * R_max := by rw [hC2]; dsimp [u_tau]; linarith only [hucap_le]
    have hK_pos : 0 < K_num * a ^ 5 := by dsimp [K_num, u_tau]; positivity
    have hL1_eq : (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_min) *
        (1 - (u_tau * a) * R_min) ^ 5 =
        ((35 / 36 : ℝ) ^ 5 * (a ^ 2 * lhpSurplusCoeff q 2 a + u_min * a * lhpSurplusCoeff q 3 a +
          u_min ^ 2 * lhpSurplusCoeff q 4 a)) / a ^ 2 := by
      rw [hC1]; dsimp [R_min]; field_simp [ha_pos.ne']; ring
    have hL2_eq : (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_max) *
        (1 - (u_tau * a) * R_max) ^ 5 =
        ((1 - u_cap * u_tau) ^ 5 * (a ^ 2 * lhpSurplusCoeff q 2 a + u_cap * a * lhpSurplusCoeff q 3 a +
          u_cap * u_min * lhpSurplusCoeff q 4 a)) / a ^ 2 := by
      rw [hC2]; dsimp [R_min, R_max]; field_simp [ha_pos.ne']; ring
    have hEnd1 : K_num * a ^ 5 ≤
        (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_min) *
          (1 - (u_tau * a) * R_min) ^ 5 := by
      rw [hL1_eq, le_div_iff₀ (sq_pos_of_pos ha_pos)]
      have hpow : K_num * a ^ 5 * a ^ 2 = K_num * a ^ 7 := by ring
      linarith only [hE1, hpow]
    have hEnd2 : K_num * a ^ 5 ≤
        (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_max) *
          (1 - (u_tau * a) * R_max) ^ 5 := by
      rw [hL2_eq, le_div_iff₀ (sq_pos_of_pos ha_pos)]
      have hpow : K_num * a ^ 5 * a ^ 2 = K_num * a ^ 7 := by ring
      linarith only [hE2, hpow]
    have hA1_pos : 0 < lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_min := by
      by_contra hle; push Not at hle
      have hneg : (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_min) *
          (1 - (u_tau * a) * R_min) ^ 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (pow_nonneg hC1_pos.le 5)
      linarith only [hEnd1, hK_pos, hneg]
    have hA2_pos : 0 < lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_max := by
      by_contra hle; push Not at hle
      have hneg : (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R_max) *
          (1 - (u_tau * a) * R_max) ^ 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (pow_nonneg hC2_pos.le 5)
      linarith only [hEnd2, hK_pos, hneg]
    have hmin := affine_pow5_min_at_endpoints hR_ge_min hR_le hA1_pos hA2_pos hC1_pos hC2_pos
    have hrewR : 1 - (u_tau * a) * R = 1 - R * u_tau * a := by ring
    rw [hrewR] at hmin
    exact (le_min hEnd1 hEnd2).trans hmin
  have hbase : K_num * a ^ 5 ≤
      (lhpSurplusCoeff q 2 a + (lhpSurplusCoeff q 3 a + lhpSurplusCoeff q 4 a * R_min) * R) *
        (1 - R * u_tau * a) ^ 5 := by
    rcases hq_cases with ⟨rfl, h1, h2, hR⟩ | ⟨rfl, h1, h2, hR⟩
    · have hb := schur_rhp_endpoint_bernstein_q3 h1 h2
      refine hcheck_ucap (3 / 5) (by norm_num) (by convert hR using 1; ring) hb.1 hb.2
    · have hb := schur_rhp_endpoint_bernstein_q4 h1 h2
      refine hcheck_ucap (2 / 3) le_rfl (by convert hR using 1; ring) hb.1 hb.2
  exact hbase.trans (mul_le_mul_of_nonneg_right hlin (pow_nonneg h1Ru_pos.le 5))

/-- **Theorem A3 (`V57` Track A) — Upgraded Schur + Constant-3 RHP Closure for `L09` (`q = 3`) & `L09-q4` (`q = 4`):**
    For any Schur non-Perron spectrum `{lam_k}` obeying the Split Schur budgets with parameter
    `Δ_SN ≥ 0` (`2 ∑ x_k² + Δ_SN ≤ a (1 - 2a)`, `2 ∑ y_k² + Δ_SN ≤ a`, conjugate pairing of nonreal
    RHP modes, `‖lam_k‖ ≤ a`), whenever
    `3 τ_im (a - Δ_SN) ≤ c_0^[q](a) + a Δ_SN`
    (with `q = 3, a ∈ [1/3, 1/2], R ∈ [0, 3/(5a)]` or `q = 4, a ∈ [1/4, 1/3], R ∈ [0, 2/(3a)]`),
    every partial sum `N ≥ 5` of the Fredholm resolvent-cubic benchmark `ℬ_q'''(R, a)` is dominated by
    `2 (a / (1 - R a))³ + 2 ∑_k Re((lam_k / (1 - R lam_k))³)`! -/
theorem schur_rhp_l09_q3_q4_closure {m q : ℕ} {a R Δ_SN τ_im : ℝ}
    (hq_cases : (q = 3 ∧ 1 / 3 ≤ a ∧ a ≤ 1 / 2 ∧ R ≤ 3 / (5 * a)) ∨
                (q = 4 ∧ 1 / 4 ≤ a ∧ a ≤ 1 / 3 ∧ R ≤ 2 / (3 * a)))
    (hR0 : 0 ≤ R) (_hΔ0 : 0 ≤ Δ_SN) (hτ0 : 0 ≤ τ_im)
    (lam : Fin m → ℂ)
    (hnorm : ∀ k : Fin m, (lam k).re ^ 2 + (lam k).im ^ 2 ≤ a ^ 2)
    (hsplit_re : 2 * (∑ k : Fin m, (lam k).re ^ 2) + Δ_SN ≤ a * (1 - 2 * a))
    (hsplit_im : 2 * (∑ k : Fin m, (lam k).im ^ 2) + Δ_SN ≤ a)
    (hτ_cap : 4 * τ_im ^ 2 + Δ_SN ≤ a * (1 - 2 * a))
    (hτ_im_bd : ∀ k : Fin m, 0 < (lam k).re → (lam k).im ≠ 0 → (lam k).re ≤ τ_im)
    (hτ_le : 3 * τ_im * (a - Δ_SN) ≤ lhpSurplusCoeff q 0 a + a * Δ_SN)
    {N : ℕ} (hN : 4 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), fredholmTaylorCoeff q (k + 3) a / (Nat.factorial k : ℝ) * R ^ k ≤
      2 * (a / (1 - R * a)) ^ 3 +
        2 * ∑ k : Fin m, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re := by
  have ha_pos : 0 < a := by rcases hq_cases with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> linarith
  have ha_le_half : a ≤ 1 / 2 := by rcases hq_cases with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ <;> linarith
  have hRa_lt1 : R * a < 1 := by
    rcases hq_cases with ⟨_, _, _, hR⟩ | ⟨_, _, _, hR⟩
    · have : R * a ≤ 3 / 5 := by
        have := mul_le_mul_of_nonneg_right hR ha_pos.le
        have hEq : 3 / (5 * a) * a = 3 / 5 := by field_simp [ha_pos.ne']
        linarith
      linarith
    · have : R * a ≤ 2 / 3 := by
        have := mul_le_mul_of_nonneg_right hR ha_pos.le
        have hEq : 2 / (3 * a) * a = 2 / 3 := by field_simp [ha_pos.ne']
        linarith
      linarith
  have hRa_nn : 0 ≤ R * a := mul_nonneg hR0 ha_pos.le
  have hc_nn : ∀ k : ℕ, 0 ≤ lhpSurplusCoeff q k a := fun k => by
    rcases hq_cases with ⟨rfl, h1, h2, _⟩ | ⟨rfl, h1, h2, _⟩
    · exact lhpSurplusCoeff_q3_nonneg k h1 h2
    · exact lhpSurplusCoeff_q4_nonneg k h1 h2
  have hc0_ub : lhpSurplusCoeff q 0 a + a ^ 2 * (1 - 2 * a) ≤ 2 * a ^ 3 := by
    rcases hq_cases with ⟨rfl, h1, h2, _⟩ | ⟨rfl, h1, h2, _⟩
    · unfold lhpSurplusCoeff fredholmTaylorCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.choose]
      have : 2 * a ^ 3 - (2 * a ^ 3 - a ^ 2 * (1 - 2 * a) -
            -(3 * a - 1) * (1 - 3 * (1 - a) + 3 * (1 - 2 * a)) + a ^ 2 * (1 - 2 * a)) =
          (3 * a - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (3 * a - 1)]
    · unfold lhpSurplusCoeff fredholmTaylorCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.choose]; ring_nf; exact le_rfl
  -- Step 1: Universal cubic cap `τ_im < (13 / 50) * a`.
  let u_tau : ℝ := 13 / 50
  have hτ_lt_cap : τ_im < u_tau * a := by
    by_contra hge; push Not at hge
    have hΔ_le : Δ_SN ≤ a * (1 - 2 * a) - 4 * τ_im ^ 2 := by linarith only [hτ_cap]
    have hstep1 : 3 * τ_im * (a - (a * (1 - 2 * a) - 4 * τ_im ^ 2)) ≤
        lhpSurplusCoeff q 0 a + a * (a * (1 - 2 * a) - 4 * τ_im ^ 2) := by
      have h1 : 3 * τ_im * (a - (a * (1 - 2 * a) - 4 * τ_im ^ 2)) ≤ 3 * τ_im * (a - Δ_SN) :=
        mul_le_mul_of_nonneg_left (by linarith only [hΔ_le]) (mul_nonneg (by norm_num) hτ0)
      have h2 : a * Δ_SN ≤ a * (a * (1 - 2 * a) - 4 * τ_im ^ 2) :=
        mul_le_mul_of_nonneg_left hΔ_le ha_pos.le
      linarith only [h1, h2, hτ_le]
    have hstep2 : 12 * τ_im ^ 3 + 4 * a * τ_im ^ 2 + 6 * a ^ 2 * τ_im ≤ 2 * a ^ 3 := by
      have hL : 3 * τ_im * (a - (a * (1 - 2 * a) - 4 * τ_im ^ 2)) = 6 * a ^ 2 * τ_im + 12 * τ_im ^ 3 := by ring
      have hR : a * (a * (1 - 2 * a) - 4 * τ_im ^ 2) = a ^ 2 * (1 - 2 * a) - 4 * a * τ_im ^ 2 := by ring
      linarith only [hstep1, hL, hR, hc0_ub]
    have hcub : 6 * (τ_im / a) ^ 3 + 2 * (τ_im / a) ^ 2 + 3 * (τ_im / a) ≤ 1 := by
      have hmul : (6 * (τ_im / a) ^ 3 + 2 * (τ_im / a) ^ 2 + 3 * (τ_im / a)) * (2 * a ^ 3) =
          12 * τ_im ^ 3 + 4 * a * τ_im ^ 2 + 6 * a ^ 2 * τ_im := by field_simp [ha_pos.ne']; ring
      have hpos2a3 : 0 < 2 * a ^ 3 := mul_pos (by norm_num) (pow_pos ha_pos 3)
      exact (mul_le_mul_iff_left₀ hpos2a3).mp (by linarith only [hmul, hstep2])
    have hu_ge : u_tau ≤ τ_im / a := (le_div_iff₀ ha_pos).mpr hge
    have hu_nn : 0 ≤ u_tau := by dsimp [u_tau]; norm_num
    have hmono : 6 * u_tau ^ 3 + 2 * u_tau ^ 2 + 3 * u_tau ≤
        6 * (τ_im / a) ^ 3 + 2 * (τ_im / a) ^ 2 + 3 * (τ_im / a) := by
      have h2 := pow_le_pow_left₀ hu_nn hu_ge 2
      have h3 := pow_le_pow_left₀ hu_nn hu_ge 3
      linarith only [hu_ge, h2, h3]
    have hval : (1 : ℝ) < 6 * u_tau ^ 3 + 2 * u_tau ^ 2 + 3 * u_tau := by dsimp [u_tau]; norm_num
    linarith only [hcub, hmono, hval]
  -- Step 2: Perron series floor + LHP Schur boost + dropping real RHP modes.
  have hPerron_le : ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * a ^ (k + 3) * R ^ k ≤
      2 * (a / (1 - R * a)) ^ 3 := by
    have hrew : ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * a ^ (k + 3) * R ^ k =
        a ^ 3 * ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * (R * a) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, pow_add]; ring
    rw [hrew]
    calc a ^ 3 * ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * (R * a) ^ k
        ≤ a ^ 3 * (2 / (1 - R * a) ^ 3) :=
          mul_le_mul_of_nonneg_left (perron_cubic_partial_sum_le hRa_nn hRa_lt1 N) (pow_nonneg ha_pos.le 3)
      _ = 2 * (a / (1 - R * a)) ^ 3 := by rw [div_pow]; ring
  have hsurp_eq : (∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * a ^ (k + 3) * R ^ k) -
        a ^ 2 * (1 - 2 * a) -
        (∑ k ∈ Finset.range (N + 1), fredholmTaylorCoeff q (k + 3) a / (Nat.factorial k : ℝ) * R ^ k) =
      ∑ k ∈ Finset.range (N + 1), lhpSurplusCoeff q k a * R ^ k := by
    have hsplit : ∑ k ∈ Finset.range (N + 1), lhpSurplusCoeff q k a * R ^ k =
        (∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) * (k + 2 : ℕ) : ℝ)) * a ^ (k + 3) * R ^ k) -
        (∑ k ∈ Finset.range (N + 1), (if k = 0 then a ^ 2 * (1 - 2 * a) else 0) * R ^ k) -
        (∑ k ∈ Finset.range (N + 1), fredholmTaylorCoeff q (k + 3) a / (Nat.factorial k : ℝ) * R ^ k) := by
      unfold lhpSurplusCoeff
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit]
    have h0term : ∑ k ∈ Finset.range (N + 1), (if k = 0 then a ^ 2 * (1 - 2 * a) else 0) * R ^ k =
        a ^ 2 * (1 - 2 * a) := by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      simp
    rw [h0term]
  have hsurp_ge : lhpSurplusCoeff q 0 a + lhpSurplusCoeff q 2 a * R ^ 2 +
        lhpSurplusCoeff q 3 a * R ^ 3 + lhpSurplusCoeff q 4 a * R ^ 4 ≤
      ∑ k ∈ Finset.range (N + 1), lhpSurplusCoeff q k a * R ^ k := by
    have hsub : ({0, 2, 3, 4} : Finset ℕ) ⊆ Finset.range (N + 1) := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact Finset.mem_range.mpr (by rcases hk with rfl | rfl | rfl | rfl <;> omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (hc_nn k) (pow_nonneg hR0 k)
    have h4 : ∑ k ∈ ({0, 2, 3, 4} : Finset ℕ), lhpSurplusCoeff q k a * R ^ k =
        lhpSurplusCoeff q 0 a + lhpSurplusCoeff q 2 a * R ^ 2 +
        lhpSurplusCoeff q 3 a * R ^ 3 + lhpSurplusCoeff q 4 a * R ^ 4 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; simp; ring
    linarith
  -- Split eigenvalues into `R_im := {k | 0 < Re(lam k) ∧ Im(lam k) ≠ 0}` vs the rest.
  let Rim : Finset (Fin m) := Finset.univ.filter fun k => 0 < (lam k).re ∧ (lam k).im ≠ 0
  have hnorm_R : ∀ k : Fin m, R ^ 2 * ((lam k).re ^ 2 + (lam k).im ^ 2) < 1 := fun k => by
    have h1 : R ^ 2 * ((lam k).re ^ 2 + (lam k).im ^ 2) ≤ (R * a) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hnorm k) (sq_nonneg R)
    have h2 : (R * a) ^ 2 < 1 := by nlinarith only [hRa_nn, hRa_lt1]
    linarith only [h1, h2]
  have hnon_Rim : ∀ k : Fin m, k ∉ Rim → -a * (lam k).re ^ 2 ≤ ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re :=
    fun k hk => by
      have hcond : (lam k).re ≤ 0 ∨ (lam k).im = 0 := by
        simp only [Rim, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases hre : 0 < (lam k).re
        · right; by_contra hne; exact hk ⟨hre, hne⟩
        · left; linarith only [hre]
      rcases hcond with hre_le | him0
      · let x := -(lam k).re
        have hx0 : 0 ≤ x := by dsimp [x]; linarith only [hre_le]
        have hx_le_a : x ≤ a := by
          have hsq : x ^ 2 ≤ a ^ 2 := by
            have h1 := hnorm k
            have h2 := sq_nonneg (lam k).im
            have h3 : x ^ 2 = (lam k).re ^ 2 := by dsimp [x]; ring
            linarith only [h1, h2, h3]
          nlinarith only [hsq, hx0, ha_pos]
        have hlam_eq : lam k = ⟨-x, (lam k).im⟩ := by apply Complex.ext <;> simp [x]
        have hlb : -x ^ 3 / (1 + R * x) ^ 3 ≤ ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re := by
          by_cases hR_eq : R = 0
          · subst hR_eq
            have h3 : ((lam k) ^ 3).re = (lam k).re ^ 3 - 3 * (lam k).re * (lam k).im ^ 2 := by
              have : lam k ^ 3 = lam k * lam k * lam k := by ring
              rw [this]; simp [Complex.mul_re, Complex.mul_im]; ring
            simp only [Complex.ofReal_zero, zero_mul, sub_zero, div_one, add_zero, one_pow]
            rw [h3]
            have h4 : (lam k).re ^ 3 = -x ^ 3 := by dsimp [x]; ring
            have h5 : 0 ≤ -(3 * (lam k).re * (lam k).im ^ 2) := by
              have : -(3 * (lam k).re * (lam k).im ^ 2) = 3 * x * (lam k).im ^ 2 := by dsimp [x]; ring
              rw [this]; exact mul_nonneg (mul_nonneg (by norm_num) hx0) (sq_nonneg _)
            linarith only [h4, h5]
          · have hR_pos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR_eq)
            have h1 := lhp_mobius_cubic_nonneg (x := x) (y := (lam k).im) hx0 hR_pos (by
              have : (-x) ^ 2 = x ^ 2 := neg_sq x
              have := hnorm_R k; rw [hlam_eq] at this; simpa [this] using this)
            rw [← hlam_eq] at h1; dsimp only at h1; rw [neg_div]; linarith only [h1]
        have hden : 1 ≤ (1 + R * x) ^ 3 := one_le_pow₀ (by linarith only [mul_nonneg hR0 hx0])
        have hfrac : -x ^ 3 ≤ -x ^ 3 / (1 + R * x) ^ 3 := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_self (pow_nonneg hx0 3) hden
        have hcube_a : -a * (lam k).re ^ 2 ≤ -x ^ 3 := by
          have h1 : (lam k).re ^ 2 = x ^ 2 := by dsimp [x]; ring
          have h2 : x ^ 3 ≤ a * x ^ 2 := by
            rw [show x ^ 3 = x * x ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hx_le_a (sq_nonneg x)
          linarith only [h1, h2]
        linarith only [hcube_a, hfrac, hlb]
      · -- Real eigenvalue `(lam k).im = 0`:
        have hlam_eq : lam k = ((lam k).re : ℂ) := by apply Complex.ext <;> simp [him0]
        have h1R : 1 - R * (lam k).re > 0 := by
          have hre_le_a : (lam k).re ≤ a := by
            have hn := hnorm k; rw [him0] at hn
            nlinarith only [hn, ha_pos]
          have hmul := mul_le_mul_of_nonneg_left hre_le_a hR0
          linarith only [hmul, hRa_lt1]
        have hval : ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re = ((lam k).re / (1 - R * (lam k).re)) ^ 3 := by
          conv_lhs => rw [hlam_eq]
          have : (((lam k).re : ℂ) / (1 - (R : ℂ) * ((lam k).re : ℂ))) ^ 3 =
              ((((lam k).re / (1 - R * (lam k).re)) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [hval]
        by_cases hre0 : 0 ≤ (lam k).re
        · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_pos.le) (sq_nonneg _)).trans
            (pow_nonneg (div_nonneg hre0 h1R.le) 3)
        · push Not at hre0
          let x := -(lam k).re
          have hx0 : 0 ≤ x := by dsimp [x]; linarith
          have hx_le_a : x ≤ a := by
            have h1 : x ^ 2 ≤ a ^ 2 := by
              have hn := hnorm k; rw [him0] at hn; dsimp [x]
              linarith only [hn, show (-(lam k).re) ^ 2 = (lam k).re ^ 2 by ring, show (0 : ℝ) ^ 2 = 0 by ring]
            nlinarith only [h1, hx0, ha_pos]
          have hden : 1 ≤ (1 + R * x) ^ 3 := one_le_pow₀ (by linarith only [mul_nonneg hR0 hx0])
          have hrew : ((lam k).re / (1 - R * (lam k).re)) ^ 3 = -(x ^ 3 / (1 + R * x) ^ 3) := by
            dsimp [x]; rw [div_pow]; ring
          rw [hrew]
          have h1 : x ^ 3 / (1 + R * x) ^ 3 ≤ x ^ 3 := div_le_self (pow_nonneg hx0 3) hden
          have h2 : x ^ 3 ≤ a * (lam k).re ^ 2 := by
            have : (lam k).re ^ 2 = x ^ 2 := by dsimp [x]; ring
            rw [this, show x ^ 3 = x * x ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right hx_le_a (sq_nonneg x)
          linarith only [h1, h2]
  have hsum_non_Rim : -(a ^ 2 * (1 - 2 * a)) + a * Δ_SN ≤
      2 * ∑ k ∈ Finset.univ \ Rim, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re := by
    have h1 : ∑ k ∈ Finset.univ \ Rim, (-a * (lam k).re ^ 2) ≤
        ∑ k ∈ Finset.univ \ Rim, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re :=
      Finset.sum_le_sum fun k hk => hnon_Rim k (Finset.mem_sdiff.mp hk).2
    have h2 : ∑ k ∈ Finset.univ \ Rim, (lam k).re ^ 2 ≤ ∑ k : Fin m, (lam k).re ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ => sq_nonneg _
    have h3 : ∑ k ∈ Finset.univ \ Rim, (-a * (lam k).re ^ 2) =
        -a * ∑ k ∈ Finset.univ \ Rim, (lam k).re ^ 2 := by rw [← Finset.mul_sum]
    have h4 : 2 * ∑ k ∈ Finset.univ \ Rim, (lam k).re ^ 2 ≤ a * (1 - 2 * a) - Δ_SN := by
      linarith only [h2, hsplit_re]
    have h5 := mul_le_mul_of_nonneg_left h4 ha_pos.le
    linarith only [h1, h3, h5]
  have hsplit_sum : ∑ k : Fin m, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re =
      (∑ k ∈ Finset.univ \ Rim, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re) +
      (∑ k ∈ Rim, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re) := by
    rw [Finset.sum_sdiff (Finset.subset_univ Rim)]
  have hRim_y2 : 2 * ∑ k ∈ Rim, (lam k).im ^ 2 ≤ a - Δ_SN := by
    have h1 : ∑ k ∈ Rim, (lam k).im ^ 2 ≤ ∑ k : Fin m, (lam k).im ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Rim) fun _ _ _ => sq_nonneg _
    linarith only [h1, hsplit_im]
  have hRτ_lt1 : R * τ_im < 1 := by
    have h1 : R * τ_im ≤ R * (u_tau * a) := mul_le_mul_of_nonneg_left hτ_lt_cap.le hR0
    have h2 : R * (u_tau * a) = u_tau * (R * a) := by ring
    dsimp [u_tau] at h1 h2; linarith only [h1, h2, hRa_lt1, hRa_nn]
  -- Step 3: Split into Zone I (`R * τ_im ≤ 1 / 36`) and Zone II (`1 / 36 < R * τ_im`).
  have hRim_bound : -(lhpSurplusCoeff q 0 a + a * Δ_SN + lhpSurplusCoeff q 2 a * R ^ 2 +
        lhpSurplusCoeff q 3 a * R ^ 3 + lhpSurplusCoeff q 4 a * R ^ 4) ≤
      2 * ∑ k ∈ Rim, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re := by
    by_cases hZone1 : R * τ_im ≤ 1 / 36
    · have hpt : ∀ k ∈ Rim, -3 * τ_im * (lam k).im ^ 2 ≤ ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re :=
        fun k hk => by
          obtain ⟨hx_pos, hy_ne⟩ := (Finset.mem_filter.mp hk).2
          have hx_le := hτ_im_bd k hx_pos hy_ne
          have hRx_le : R * (lam k).re ≤ 1 / 36 := (mul_le_mul_of_nonneg_left hx_le hR0).trans hZone1
          have h1 := (rhp_mobius_cubic_constant_three_bound hx_pos.le hR0 (by linarith only [hRx_le]) (hnorm_R k)).1 hRx_le
          have hlam_eq : (⟨(lam k).re, (lam k).im⟩ : ℂ) = lam k := Complex.eta (lam k)
          rw [hlam_eq] at h1
          have h2 : -3 * τ_im * (lam k).im ^ 2 ≤ -3 * (lam k).re * (lam k).im ^ 2 := by
            have := mul_le_mul_of_nonneg_right hx_le (sq_nonneg (lam k).im)
            linarith only [this]
          exact h2.trans h1
      have hsum := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hsum
      have htail : 0 ≤ lhpSurplusCoeff q 2 a * R ^ 2 + lhpSurplusCoeff q 3 a * R ^ 3 +
          lhpSurplusCoeff q 4 a * R ^ 4 :=
        add_nonneg (add_nonneg (mul_nonneg (hc_nn 2) (sq_nonneg R)) (mul_nonneg (hc_nn 3) (pow_nonneg hR0 3)))
          (mul_nonneg (hc_nn 4) (pow_nonneg hR0 4))
      have hmul := mul_le_mul_of_nonneg_left hRim_y2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hτ0)
      linarith only [hsum, hmul, hτ_le, htail]
    · push Not at hZone1
      have hτ_pos : 0 < τ_im := by
        by_contra h0; have : τ_im = 0 := le_antisymm (not_lt.mp h0) hτ0
        rw [this, mul_zero] at hZone1; linarith only [hZone1]
      have hR_pos : 0 < R := by
        by_contra h0; have : R = 0 := le_antisymm (not_lt.mp h0) hR0
        rw [this, zero_mul] at hZone1; linarith only [hZone1]
      have hpt : ∀ k ∈ Rim,
          -3 * τ_im * (lam k).im ^ 2 * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5) ≤
            ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re := fun k hk => by
        obtain ⟨hx_pos, hy_ne⟩ := (Finset.mem_filter.mp hk).2
        have hx_le := hτ_im_bd k hx_pos hy_ne
        have hRx_le : R * (lam k).re ≤ R * τ_im := mul_le_mul_of_nonneg_left hx_le hR0
        have h1 := (rhp_mobius_cubic_constant_three_bound hx_pos.le hR0 (by linarith only [hRx_le, hRτ_lt1]) (hnorm_R k)).2
        have hlam_eq : (⟨(lam k).re, (lam k).im⟩ : ℂ) = lam k := Complex.eta (lam k)
        rw [hlam_eq] at h1
        have hmono : (R * (lam k).re) ^ 2 / (1 - R * (lam k).re) ^ 5 ≤
            (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5 := by
          have hnum : (R * (lam k).re) ^ 2 ≤ (R * τ_im) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hR0 hx_pos.le) hRx_le 2
          have hden : (1 - R * τ_im) ^ 5 ≤ (1 - R * (lam k).re) ^ 5 :=
            pow_le_pow_left₀ (by linarith only [hRτ_lt1]) (by linarith only [hRx_le]) 5
          exact (div_le_div_of_nonneg_right hnum (pow_nonneg (by linarith only [hRx_le, hRτ_lt1]) 5)).trans
            (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (by linarith only [hRτ_lt1]) 5) hden)
        have h3a : 3 * (lam k).re * (lam k).im ^ 2 ≤ 3 * τ_im * (lam k).im ^ 2 := by
          have := mul_le_mul_of_nonneg_right hx_le (sq_nonneg (lam k).im)
          linarith only [this]
        have h3b : 1 + 24 * (R * (lam k).re) ^ 2 / (1 - R * (lam k).re) ^ 5 ≤
            1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5 := by
          have hm := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 24)
          rw [← mul_div_assoc, ← mul_div_assoc] at hm
          linarith only [hm]
        have h3 : 3 * (lam k).re * (lam k).im ^ 2 * (1 + 24 * (R * (lam k).re) ^ 2 / (1 - R * (lam k).re) ^ 5) ≤
            3 * τ_im * (lam k).im ^ 2 * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5) :=
          mul_le_mul h3a h3b
            (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith only [hRx_le, hRτ_lt1]) 5)))
            (mul_nonneg (mul_nonneg (by norm_num) hτ0) (sq_nonneg _))
        linarith only [h1, h3]
      have hsum := Finset.sum_le_sum hpt
      have hsum_rew : ∑ k ∈ Rim, -3 * τ_im * (lam k).im ^ 2 * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5) =
          (-3 * τ_im * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5)) * ∑ k ∈ Rim, (lam k).im ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_rew] at hsum
      have hfac_nn : 0 ≤ 3 * τ_im * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5) :=
        mul_nonneg (mul_nonneg (by norm_num) hτ0)
          (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith only [hRτ_lt1]) 5)))
      have h2sum : -3 * τ_im * (a - Δ_SN) * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5) ≤
          2 * ∑ k ∈ Rim, ((lam k / (1 - (R : ℂ) * lam k)) ^ 3).re := by
        have hmul := mul_le_mul_of_nonneg_left hRim_y2 hfac_nn
        linarith only [hsum, hmul]
      -- Bound `72 * τ_im³ * (a - Δ_SN) ≤ K_num * a⁵`!
      let K_num : ℝ := 24 * (2 * u_tau ^ 2 - 4 * u_tau ^ 4)
      have hK_bd : 24 * (3 * τ_im ^ 3 * (a - Δ_SN)) ≤ K_num * a ^ 5 := by
        have h1 : 3 * τ_im * (a - Δ_SN) ≤ 2 * a ^ 3 - 4 * a * τ_im ^ 2 := by
          have hΔ_le : Δ_SN ≤ a * (1 - 2 * a) - 4 * τ_im ^ 2 := by linarith only [hτ_cap]
          have hmul := mul_le_mul_of_nonneg_left hΔ_le ha_pos.le
          linarith only [hτ_le, hc0_ub, hmul]
        have h2 : 3 * τ_im ^ 3 * (a - Δ_SN) ≤ τ_im ^ 2 * (2 * a ^ 3 - 4 * a * τ_im ^ 2) := by
          have : 3 * τ_im ^ 3 * (a - Δ_SN) = τ_im ^ 2 * (3 * τ_im * (a - Δ_SN)) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg τ_im)
        have h3 : (2 * (τ_im / a) ^ 2 - 4 * (τ_im / a) ^ 4) ≤ 2 * u_tau ^ 2 - 4 * u_tau ^ 4 := by
          have hu_le : (τ_im / a) ^ 2 ≤ u_tau ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hτ0 ha_pos.le) ((div_le_iff₀ ha_pos).mpr hτ_lt_cap.le) 2
          have hsum_lt : (τ_im / a) ^ 2 + u_tau ^ 2 ≤ 1 / 2 := by
            have hu2 : u_tau ^ 2 = 169 / 2500 := by dsimp [u_tau]; norm_num
            linarith only [hu_le, hu2]
          have hdiff : (2 * u_tau ^ 2 - 4 * u_tau ^ 4) - (2 * (τ_im / a) ^ 2 - 4 * (τ_im / a) ^ 4) =
              (u_tau ^ 2 - (τ_im / a) ^ 2) * (2 - 4 * ((τ_im / a) ^ 2 + u_tau ^ 2)) := by ring
          have hprod : 0 ≤ (u_tau ^ 2 - (τ_im / a) ^ 2) * (2 - 4 * ((τ_im / a) ^ 2 + u_tau ^ 2)) :=
            mul_nonneg (by linarith only [hu_le]) (by linarith only [hsum_lt])
          linarith only [hdiff, hprod]
        have h4 : τ_im ^ 2 * (2 * a ^ 3 - 4 * a * τ_im ^ 2) =
            (2 * (τ_im / a) ^ 2 - 4 * (τ_im / a) ^ 4) * a ^ 5 := by field_simp [ha_pos.ne']
        have h5 := mul_le_mul_of_nonneg_right h3 (pow_nonneg ha_pos.le 5)
        have h6 := mul_le_mul_of_nonneg_left (h2.trans (h4 ▸ h5)) (by norm_num : (0 : ℝ) ≤ 24)
        dsimp [K_num]
        linarith only [h6, show 24 * ((2 * u_tau ^ 2 - 4 * u_tau ^ 4) * a ^ 5) =
          24 * (2 * u_tau ^ 2 - 4 * u_tau ^ 4) * a ^ 5 by ring]
      -- Verify `K_num * a⁵ ≤ (c_2 + c_3 R + c_4 R²) * (1 - R u_tau a)⁵` on `R ∈ [R_min, R_max]`!
      let u_min : ℝ := 25 / 234
      let R_min : ℝ := u_min / a
      have hR_ge_min : R_min ≤ R := by
        have h1 : 1 / 36 < R * (u_tau * a) := lt_of_lt_of_le hZone1 (mul_le_mul_of_nonneg_left hτ_lt_cap.le hR0)
        dsimp [R_min, u_min, u_tau] at h1 ⊢
        rw [div_le_iff₀ ha_pos]; linarith only [h1]
      have h1Ru_pos : 0 < 1 - R * u_tau * a := by
        have h1 : R * u_tau * a = u_tau * (R * a) := by ring
        dsimp [u_tau] at h1 ⊢; linarith only [h1, hRa_lt1, hRa_nn]
      have h1Ru_le : 1 - R * u_tau * a ≤ 1 - R * τ_im := by
        have h1 := mul_le_mul_of_nonneg_left hτ_lt_cap.le hR0
        linarith only [h1]
      have hpsi_ge : K_num * a ^ 5 ≤
          (lhpSurplusCoeff q 2 a + lhpSurplusCoeff q 3 a * R + lhpSurplusCoeff q 4 a * R ^ 2) *
            (1 - R * u_tau * a) ^ 5 :=
        schur_rhp_zone2_psi_ge hq_cases hR0 ha_pos hRa_lt1 hR_ge_min (hc_nn 4)
      have hdiv_bd : 24 * (3 * τ_im ^ 3 * (a - Δ_SN)) / (1 - R * τ_im) ^ 5 ≤
          lhpSurplusCoeff q 2 a + lhpSurplusCoeff q 3 a * R + lhpSurplusCoeff q 4 a * R ^ 2 := by
        have h1 : 24 * (3 * τ_im ^ 3 * (a - Δ_SN)) / (1 - R * τ_im) ^ 5 ≤
            K_num * a ^ 5 / (1 - R * u_tau * a) ^ 5 := by
          have hden : (1 - R * u_tau * a) ^ 5 ≤ (1 - R * τ_im) ^ 5 :=
            pow_le_pow_left₀ h1Ru_pos.le h1Ru_le 5
          exact (div_le_div_of_nonneg_right hK_bd (pow_nonneg (by linarith only [hRτ_lt1]) 5)).trans
            (div_le_div_of_nonneg_left (by dsimp [K_num, u_tau]; positivity) (pow_pos h1Ru_pos 5) hden)
        exact h1.trans ((div_le_iff₀ (pow_pos h1Ru_pos 5)).mpr hpsi_ge)
      have hR2_mul := mul_le_mul_of_nonneg_right hdiv_bd (sq_nonneg R)
      have hR2_rew : 3 * τ_im * (a - Δ_SN) * (1 + 24 * (R * τ_im) ^ 2 / (1 - R * τ_im) ^ 5) =
          3 * τ_im * (a - Δ_SN) + 24 * (3 * τ_im ^ 3 * (a - Δ_SN)) / (1 - R * τ_im) ^ 5 * R ^ 2 := by
        ring
      have hpoly_rew : (lhpSurplusCoeff q 2 a + lhpSurplusCoeff q 3 a * R + lhpSurplusCoeff q 4 a * R ^ 2) * R ^ 2 =
          lhpSurplusCoeff q 2 a * R ^ 2 + lhpSurplusCoeff q 3 a * R ^ 3 + lhpSurplusCoeff q 4 a * R ^ 4 := by ring
      linarith only [h2sum, hR2_rew, hR2_mul, hpoly_rew, hτ_le]
  linarith only [hPerron_le, hsurp_eq, hsurp_ge, hsum_non_Rim, hsplit_sum, hRim_bound]

/-! ### Section 2.4 — Four-Sector Binary Resolvent Separation (`R4e`) & All-`R` Orientation Congruence (`R4f`) -/

/-- **Theorem A5(1) (`R4e`, `V57` Track A) — Four-Sector Binary `QFree(3)` Resolvent Separation:**
    For ANY `QFree(3)` oriented digraph `D`, ANY nonnegative weight vector `x`, `M = X^{1/2} A X^{1/2}`,
    `R ≥ 0`, and ANY entrywise upper bound `M_R ≥ M + R M²` (`M_R ≥ 0`), partitioning `[n]²` into
    diagonal `ℐ`, forward arcs `𝒜`, backward arcs `𝒜ᵀ`, and non-adjacent pairs `𝒢` yields:
    1. `2 tr(M_R³) = s_ℐ + s_𝒜 + s_{𝒜ᵀ} + s_𝒢` with all four sectors `≥ 0`,
    2. `s_𝒜 ≥ 2 tr(M M_R²)`,
    3. `s_𝒜 + s_𝒢 ≥ 2 tr(M M_R²) + 2 R tr(M² M_R²)` (using `QFree(3)` so `supp(M²) ⊆ 𝒜 ∪ 𝒢`). -/
theorem four_sector_binary_separation_R4e {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (x : Fin n → ℝ) (_hx_nn : ∀ i : Fin n, 0 ≤ x i) {R : ℝ} (hR : 0 ≤ R)
    (MR : Matrix (Fin n) (Fin n) ℝ)
    (hMR_ge : ∀ i j : Fin n,
      (Real.sqrt (x i) * D.adjMat i j * Real.sqrt (x j)) +
        R * ((Matrix.of fun u v => Real.sqrt (x u) * D.adjMat u v * Real.sqrt (x v)) ^ 2) i j ≤
        MR i j) :
    let Mt : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => Real.sqrt (x i) * D.adjMat i j * Real.sqrt (x j)
    let P : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ
    let sI : ℝ := 2 * ∑ p ∈ P.filter (fun p => p.1 = p.2), (MR ^ 2) p.2 p.1 * MR p.1 p.2
    let sA : ℝ := 2 * ∑ p ∈ P.filter (fun p => D.adj p.1 p.2 = true), (MR ^ 2) p.2 p.1 * MR p.1 p.2
    let sAt : ℝ := 2 * ∑ p ∈ P.filter (fun p => D.adj p.2 p.1 = true), (MR ^ 2) p.2 p.1 * MR p.1 p.2
    let sG : ℝ := 2 * ∑ p ∈ P.filter (fun p => p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false),
      (MR ^ 2) p.2 p.1 * MR p.1 p.2
    (2 * Matrix.trace (MR ^ 3) = sI + sA + sAt + sG) ∧
    (0 ≤ sI ∧ 0 ≤ sA ∧ 0 ≤ sAt ∧ 0 ≤ sG) ∧
    (2 * Matrix.trace (Mt * MR ^ 2) ≤ sA) ∧
    (2 * Matrix.trace (Mt * MR ^ 2) + 2 * R * Matrix.trace (Mt ^ 2 * MR ^ 2) ≤ sA + sG) := by
  intro Mt P sI sA sAt sG
  have hMt_nn : ∀ i j : Fin n, 0 ≤ Mt i j := fun i j =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (D.adjMat_nonneg i j)) (Real.sqrt_nonneg _)
  have hMt2_nn : ∀ i j : Fin n, 0 ≤ (Mt ^ 2) i j := fun i j => by
    rw [sq, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hMt_nn i k) (hMt_nn k j)
  have hMR_nn : ∀ i j : Fin n, 0 ≤ MR i j := fun i j =>
    (add_nonneg (hMt_nn i j) (mul_nonneg hR (hMt2_nn i j))).trans (hMR_ge i j)
  have hMR2_nn : ∀ i j : Fin n, 0 ≤ (MR ^ 2) i j := fun i j => by
    rw [sq, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hMR_nn i k) (hMR_nn k j)
  -- `QFree(3)` support inclusion: `(Mt^2) i j ≠ 0 → i ≠ j ∧ D.adj j i = false`.
  have hMt2_supp : ∀ i j : Fin n, (Mt ^ 2) i j ≠ 0 → i ≠ j ∧ D.adj j i = false := fun i j hne => by
    rw [sq, Matrix.mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : Mt i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : Mt k j ≠ 0 := right_ne_zero_of_mul hk
    have hik : D.adj i k = true := by
      simp only [Mt, OrientedDigraph.adjMat, Matrix.of_apply] at h1
      by_contra h; simp [h] at h1
    have hkj : D.adj k j = true := by
      simp only [Mt, OrientedDigraph.adjMat, Matrix.of_apply] at h2
      by_contra h; simp [h] at h2
    refine ⟨fun hij => ?_, Bool.eq_false_iff.mpr fun hji => ?_⟩
    · subst hij; exact hfree ⟨2, by omega, by omega, i, k, hik, i, hkj, rfl⟩
    · exact hfree ⟨3, by omega, by omega, i, k, hik, j, hkj, i, hji, rfl⟩
  let SI := P.filter fun p => p.1 = p.2
  let SA := P.filter fun p => D.adj p.1 p.2 = true
  let SAt := P.filter fun p => D.adj p.2 p.1 = true
  let SG := P.filter fun p => p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false
  have hdisj_IA : Disjoint SI SA := Finset.disjoint_left.mpr fun p h1 h2 => by
    have heq := (Finset.mem_filter.mp h1).2
    have ha := (Finset.mem_filter.mp h2).2
    rw [heq, D.irrefl] at ha; cases ha
  have hdisj_IAAt : Disjoint (SI ∪ SA) SAt := Finset.disjoint_left.mpr fun p h1 h2 => by
    have ha := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hI | hA
    · have heq := (Finset.mem_filter.mp hI).2; rw [heq, D.irrefl] at ha; cases ha
    · have ha1 := (Finset.mem_filter.mp hA).2; rw [D.antisymm _ _ ha1] at ha; cases ha
  have hdisj_all : Disjoint (SI ∪ SA ∪ SAt) SG := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨hne, hf1, hf2⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hIA | hAt
    · rcases Finset.mem_union.mp hIA with hI | hA
      · exact hne (Finset.mem_filter.mp hI).2
      · rw [(Finset.mem_filter.mp hA).2] at hf1; cases hf1
    · rw [(Finset.mem_filter.mp hAt).2] at hf2; cases hf2
  have hpart : SI ∪ SA ∪ SAt ∪ SG = P := by
    ext p
    simp only [SI, SA, SAt, SG, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hp
      by_cases h1 : p.1 = p.2
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
      · by_cases h2 : D.adj p.1 p.2 = true
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
        · by_cases h3 : D.adj p.2 p.1 = true
          · exact Or.inl (Or.inr ⟨hp, h3⟩)
          · exact Or.inr ⟨hp, h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3⟩
  have htr_prod : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace (X * MR ^ 2) = ∑ p ∈ P, (MR ^ 2) p.2 p.1 * X p.1 p.2 := fun X => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P]
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have htr3 : Matrix.trace (MR ^ 3) = ∑ p ∈ P, (MR ^ 2) p.2 p.1 * MR p.1 p.2 := by
    rw [pow_succ' MR 2, htr_prod MR]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [htr3]
    have hsplit : ∑ p ∈ P, (MR ^ 2) p.2 p.1 * MR p.1 p.2 =
        (∑ p ∈ SI, (MR ^ 2) p.2 p.1 * MR p.1 p.2) + (∑ p ∈ SA, (MR ^ 2) p.2 p.1 * MR p.1 p.2) +
        (∑ p ∈ SAt, (MR ^ 2) p.2 p.1 * MR p.1 p.2) + (∑ p ∈ SG, (MR ^ 2) p.2 p.1 * MR p.1 p.2) := by
      rw [← hpart, Finset.sum_union hdisj_all, Finset.sum_union hdisj_IAAt, Finset.sum_union hdisj_IA]
    dsimp [sI, sA, sAt, sG]; linarith
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (hMR2_nn p.2 p.1) (hMR_nn p.1 p.2))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (hMR2_nn p.2 p.1) (hMR_nn p.1 p.2))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (hMR2_nn p.2 p.1) (hMR_nn p.1 p.2))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (hMR2_nn p.2 p.1) (hMR_nn p.1 p.2))
  · rw [htr_prod Mt]
    have hMt_sub : ∑ p ∈ P, (MR ^ 2) p.2 p.1 * Mt p.1 p.2 =
        ∑ p ∈ SA, (MR ^ 2) p.2 p.1 * Mt p.1 p.2 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => by
        have hf : D.adj p.1 p.2 ≠ true := fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩)
        simp [Mt, OrientedDigraph.adjMat, hf]).symm
    rw [hMt_sub]
    dsimp [sA]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
    have hle : Mt p.1 p.2 ≤ MR p.1 p.2 := by
      have h1 := hMR_ge p.1 p.2
      have h2 : 0 ≤ R * (Mt ^ 2) p.1 p.2 := mul_nonneg hR (hMt2_nn p.1 p.2)
      dsimp only [Mt] at h2 ⊢; rw [Matrix.of_apply]; linarith only [h1, h2]
    exact mul_le_mul_of_nonneg_left hle (hMR2_nn p.2 p.1)
  · rw [htr_prod Mt, htr_prod (Mt ^ 2)]
    have hdisj_AG : Disjoint SA SG := Finset.disjoint_left.mpr fun p h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      have hf := (Finset.mem_filter.mp h2).2.2.1
      rw [ha] at hf; cases hf
    have hMt_AG : ∑ p ∈ P, (MR ^ 2) p.2 p.1 * Mt p.1 p.2 =
        ∑ p ∈ SA ∪ SG, (MR ^ 2) p.2 p.1 * Mt p.1 p.2 :=
      (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun p hp hn => by
          have hf : D.adj p.1 p.2 ≠ true := fun h =>
            hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩))
          simp [Mt, OrientedDigraph.adjMat, hf]).symm
    have hMt2_AG : ∑ p ∈ P, (MR ^ 2) p.2 p.1 * (Mt ^ 2) p.1 p.2 =
        ∑ p ∈ SA ∪ SG, (MR ^ 2) p.2 p.1 * (Mt ^ 2) p.1 p.2 :=
      (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun p hp hn => by
          have h0 : (Mt ^ 2) p.1 p.2 = 0 := by
            by_contra hne0
            obtain ⟨hne, hji⟩ := hMt2_supp p.1 p.2 hne0
            by_cases hij : D.adj p.1 p.2 = true
            · exact hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hij⟩))
            · exact hn (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hp, hne, Bool.eq_false_iff.mpr hij, hji⟩))
          rw [h0, mul_zero]).symm
    rw [hMt_AG, hMt2_AG]
    have hsAG : sA + sG = 2 * ∑ p ∈ SA ∪ SG, (MR ^ 2) p.2 p.1 * MR p.1 p.2 := by
      dsimp [sA, sG]; rw [Finset.sum_union hdisj_AG]; ring
    rw [hsAG]
    have hsum_le : ∑ p ∈ SA ∪ SG, (MR ^ 2) p.2 p.1 * Mt p.1 p.2 +
          R * ∑ p ∈ SA ∪ SG, (MR ^ 2) p.2 p.1 * (Mt ^ 2) p.1 p.2 ≤
        ∑ p ∈ SA ∪ SG, (MR ^ 2) p.2 p.1 * MR p.1 p.2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have h1 : (MR ^ 2) p.2 p.1 * Mt p.1 p.2 + R * ((MR ^ 2) p.2 p.1 * (Mt ^ 2) p.1 p.2) =
          (MR ^ 2) p.2 p.1 * (Mt p.1 p.2 + R * (Mt ^ 2) p.1 p.2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hMR_ge p.1 p.2) (hMR2_nn p.2 p.1)
    linarith

/-- **Theorem A5(2) (`R4f`, `V57` Track A) — Universal All-`R` Skew Orientation Congruence:**
    For ANY real matrix `M`, scalar `R`, and inverse `Inv` of `1 - R • M`, the resolvent
    `M_R = M * Inv` satisfies the exact skew congruence
    `M_R - M_Rᵀ = Inv * (M - Mᵀ) * Invᵀ`! -/
theorem resolvent_skew_congruence_allR {n : ℕ}
    (M Inv : Matrix (Fin n) (Fin n) ℝ) (R : ℝ)
    (hL : Inv * (1 - R • M) = 1) (hR : (1 - R • M) * Inv = 1) :
    let MR : Matrix (Fin n) (Fin n) ℝ := M * Inv
    MR - MR.transpose = Inv * (M - M.transpose) * Inv.transpose := by
  intro MR
  have hLt : (1 - R • M).transpose * Inv.transpose = 1 := by
    have h := congrArg Matrix.transpose hL
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using h
  have hcomm_M : (1 - R • M) * M = M * (1 - R • M) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  have hInv_M : Inv * M = M * Inv := by
    calc Inv * M = Inv * M * ((1 - R • M) * Inv) := by rw [hR, Matrix.mul_one]
      _ = Inv * (M * (1 - R • M)) * Inv := by simp only [Matrix.mul_assoc]
      _ = Inv * ((1 - R • M) * M) * Inv := by rw [hcomm_M]
      _ = (Inv * (1 - R • M)) * M * Inv := by simp only [Matrix.mul_assoc]
      _ = M * Inv := by rw [hL, Matrix.one_mul]
  have hInv_Mt : M.transpose * Inv.transpose = Inv.transpose * M.transpose := by
    have h := congrArg Matrix.transpose hInv_M
    simpa only [Matrix.transpose_mul] using h
  have hmid : M - M.transpose =
      M * (1 - R • M).transpose - (1 - R • M) * M.transpose := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    abel
  rw [hmid, Matrix.mul_sub, Matrix.sub_mul]
  calc MR - MR.transpose
      = (Inv * M) * 1 - 1 * (M.transpose * Inv.transpose) := by
          dsimp [MR]; rw [Matrix.transpose_mul, hInv_M, hInv_Mt, Matrix.mul_one, Matrix.one_mul]
    _ = (Inv * M) * ((1 - R • M).transpose * Inv.transpose) -
          (Inv * (1 - R • M)) * (M.transpose * Inv.transpose) := by rw [hLt, hL]
    _ = Inv * (M * (1 - R • M).transpose) * Inv.transpose -
          Inv * ((1 - R • M) * M.transpose) * Inv.transpose := by simp only [Matrix.mul_assoc]

end DATG.Capstone
