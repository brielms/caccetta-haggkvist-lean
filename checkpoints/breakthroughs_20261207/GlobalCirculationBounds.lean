import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Global Circulation, Walk Ball-Quadratic, Shortcut-Free All-`q` CH, and Bellman Theorems

Self-contained, zero-table, scale-invariant global theorems (strictly standard axioms):

1. **Stationary Existence (`exists_stationary_of_row_stochastic`)**:
   Every row-stochastic transition matrix `P` on a nonempty finite type `V` admits a
   stationary probability distribution `μ` (`IsStationary P μ`), proved directly via
   Cesàro averaging and compactness of `[0, 1]^V`.
2. **Exact Finite-Algebraic `χ²` Walk Ball-Quadratic Law (`chiSq_walk_ball_quadratic_step`,
   `walk_quad_A_ge_rho`, `ball_quadratic_implies_CH3`, `shortcut_free_all_q_CH`)**:
   For ANY finite digraph `A`, `w ∈ Δ(V)` with `Aw ≥ ρ 1` (`ρ > 0`), stationary `μ` of
   `P x y = A_{xy} w_y / (Aw)_x`, and EVERY `j ≥ 1`:
     `ρ ≤ ρ * ∑_{w_z > 0} μ_z^2 / w_z ≤ μ^T W^(j) μ`.
   Immediately sharpens the Cesàro bound `μ^T A μ ≥ ρ` (zero limits, zero irreducibility),
   gives the 4-line `3`-free Ball-Quadratic reduction to `CH(3, ∀r)`, and unconditionally
   proves **All-`q`, All-`r` Caccetta–Häggkvist (`q * r < |V|`)** for every `q`-free digraph
   that is shortcut-free up to `q - 1` (`shortcut_free_all_q_CH`).
3. **All-`k` Shortcut-Free Circulation–Entropy & Simultaneous `INREG-SD_{k+2}` Closure
   (`all_k_shortcut_free_circulation_entropy`, `all_k_shortcut_free_inreg_sd`,
   `ball_in_weight_ge_k_implies_all_q_CH`)**:
   For every finite nonempty `k`-free shortcut-free digraph and every `w ≥ 0` with `Aw ≥ 1`,
   ONE single stationary circulation `μ` simultaneously satisfies `μ^T L_j^T w ≥ 1` for all
   `1 ≤ j ≤ k` and `μ^T B_{≤k}^T w ≥ k`; for `k ≥ 2`, `μ ∈ Σ_2(A)`, unconditionally closing
   both per-shell `L_j σ ≥ A^T y` and simultaneous `INREG-SD_{k+2}` (without `Δ^- ≤ 2` or
   `r`-in-regularity!). Also formalizes the 5-line all-`q` reduction
   `μ^T B_{≤q-1}^T w ≥ q - 1 ⟹ CH(q, ∀r)`.
4. **Universal `I_loc ↔ Idea 4` Stationary Identity & Bellman Positivity
   (`stationary_coboundary_zero`, `I_loc_idea4_identity`, `bellman_positivity`)**:
   Unifies the unweighted and weighted stationary conservation identities
   `E_μ[e + P e + c (P t - t)] = 2 E_μ[e]` and pointwise Bellman positivity.
5. **1-Bit Bellman Proofs of Idea 4 (`idea4_oriented_r3`, `idea4_threefree_r4`) and
   Unconditional Seymour-Free `CH(3, 4)` (`ch_3_4_seymour_free`)**:
   Pointwise 1-bit potential `ψ = 1_{C*}` proves `E_μ[d^{++}] ≥ 3` for all oriented
   `3`-out-regular digraphs and `E_μ[d^{++}] ≥ 4` for all `3`-free `4`-out-regular digraphs,
   combining with `T1` (`E_μ[d^-] ≥ 4`) to close `CH(3, 4)` (`13 ≤ |V|`) without Seymour.
6. **Universal `3`-Free `r = 5` Second-Degree Lower Bound (`threefree_r5_second_deg_ge_four`)**:
   Every vertex in any `3`-free `5`-out-regular oriented digraph satisfies `4 ≤ d^{++}(x)`
   (i.e. `e_2(x) ≥ -1` universally).
-/

namespace LeanCH.Breakthroughs20261207.GlobalCirculationBounds

open scoped BigOperators
open Finset Classical Filter Topology

noncomputable section

variable {V : Type*} [Fintype V]

/-! ## Section 1: Basic Digraph Definitions & Walk Powers -/

/-- Oriented graph: loopless and asymmetric. -/
def IsOriented (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y → ¬ A y x)

/-- Transitive-triangle-free: no `x → y → z` with `x → z`. -/
def TransTriFree (A : V → V → Prop) : Prop :=
  ∀ x y z, A x y → A y z → ¬ A x z

/-- Existence of a directed walk of exact length `j` from `x` to `z`. -/
def WalkRel (A : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, z => x = z
  | j + 1, x, z => ∃ y, WalkRel A j x y ∧ A y z

/-- `k`-free digraph: no directed closed walk of length `j` with `1 ≤ j ≤ k`. -/
def IsKFree (A : V → V → Prop) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∀ x, ¬ WalkRel A j x x

/-- Shortcut-free up to length `k`: no pair `(x, z)` is joined by walks of two distinct
lengths `1 ≤ i < j ≤ k`. -/
def NoShortcutsUpTo (A : V → V → Prop) (k : ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ k → ∀ x z, WalkRel A i x z → ¬ WalkRel A j x z

/-- Reachability within `1..k` steps: `∃ j ∈ [1..k], WalkRel A j x z`. -/
def BallRel (A : V → V → Prop) (k : ℕ) (x z : V) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ k ∧ WalkRel A j x z

/-- Strict second out-neighborhood relation `z ∈ N^{++}(x)`. -/
def Second (A : V → V → Prop) (x z : V) : Prop :=
  x ≠ z ∧ ¬ A x z ∧ ∃ y, A x y ∧ A y z

/-- Out-neighborhood finset `N^+(x)`. -/
def outN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => A x y)

/-- In-neighborhood finset `N^-(x)`. -/
def inN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => A y x)

/-- Strict second out-neighborhood finset `N^{++}(x)`. -/
def secondOutN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun z => Second A x z)

/-- Out-neighborhood weight `(Aw)_x`. -/
def outWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ univ.filter (fun y => A x y), w y

/-- In-neighborhood weight `(A^T w)_z`. -/
def inWeight (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ univ.filter (fun x => A x z), w x

/-- Second out-neighborhood weight `(B u)_x`. -/
def secondOutWeight (A : V → V → Prop) (u : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => Second A x z), u z

/-- Second in-neighborhood weight `(B^T w)_z`. -/
def secondInWeight (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ univ.filter (fun x => Second A x z), w x

/-- Length-`j` walk in-neighborhood weight `(W^(j)^T w)_z`. -/
def walkInWeight (A : V → V → Prop) (j : ℕ) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ univ.filter (fun x => WalkRel A j x z), w x

/-- Cumulative `1..k` ball in-neighborhood weight `(B_{≤k}^T w)_z`. -/
def ballInWeight (A : V → V → Prop) (k : ℕ) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ univ.filter (fun x => BallRel A k x z), w x

/-- Unit circulation `f` supported on arcs of `A` with vertex marginals `σ`. -/
structure UnitCirculation (A : V → V → Prop) (f : V → V → ℝ) (σ : V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ f x y
  supp : ∀ x y, f x y ≠ 0 → A x y
  out_eq : ∀ x, ∑ y, f x y = σ x
  in_eq : ∀ y, ∑ x, f x y = σ y
  sum_one : ∑ x, σ x = 1

/-- Membership in the Seymour dual polytope `Σ_2(A)`. -/
def InSeymourDual (A : V → V → Prop) (σ : V → ℝ) : Prop :=
  (∀ x, 0 ≤ σ x) ∧ (∑ x, σ x = 1) ∧ ∀ y, inWeight A σ y ≤ secondInWeight A σ y

/-- `w`-weighted forward random-walk kernel `P x y = A_{xy} w_y / (Aw)_x`. -/
def wWalk (A : V → V → Prop) (w : V → ℝ) (x y : V) : ℝ :=
  if A x y then w y / outWeight A w x else 0

/-- Uniform forward random-walk kernel `P x y = A_{xy} / r`. -/
def unifWalk (A : V → V → Prop) (r : ℕ) (x y : V) : ℝ :=
  if A x y then (1 : ℝ) / (r : ℝ) else 0

/-- Stationary probability distribution `μ` of a transition kernel `P`. -/
structure IsStationary (P : V → V → ℝ) (μ : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1
  balance : ∀ y, ∑ x, μ x * P x y = μ y

/-- Matrix power `P^k` of a kernel `P : V → V → ℝ`. -/
def matPow (P : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, z => ∑ y, matPow P k x y * P y z

omit [Fintype V] in
lemma walkRel_one_iff (A : V → V → Prop) (x z : V) : WalkRel A 1 x z ↔ A x z := by
  constructor
  · rintro ⟨y, rfl, hyz⟩; exact hyz
  · intro hxz; exact ⟨x, rfl, hxz⟩

omit [Fintype V] in
lemma walkRel_two_iff (A : V → V → Prop) (x z : V) :
    WalkRel A 2 x z ↔ ∃ y, A x y ∧ A y z := by
  constructor
  · rintro ⟨y, ⟨w, rfl, hwy⟩, hyz⟩; exact ⟨y, hwy, hyz⟩
  · rintro ⟨y, hxy, hyz⟩; exact ⟨y, ⟨x, rfl, hxy⟩, hyz⟩

omit [Fintype V] in
lemma isOriented_of_isKFree_two {A : V → V → Prop} {k : ℕ} (hk : 2 ≤ k)
    (hkf : IsKFree A k) : IsOriented A := by
  refine ⟨fun x hxx => hkf 1 le_rfl (by omega) x ((walkRel_one_iff A x x).mpr hxx),
    fun x y hxy hyx => hkf 2 (by omega) hk x ((walkRel_two_iff A x x).mpr ⟨y, hxy, hyx⟩)⟩

omit [Fintype V] in
lemma transTriFree_of_noShortcuts_two {A : V → V → Prop} {k : ℕ} (hk : 2 ≤ k)
    (hns : NoShortcutsUpTo A k) : TransTriFree A := by
  intro x y z hxy hyz hxz
  exact hns 1 2 le_rfl (by omega) hk x z ((walkRel_one_iff A x z).mpr hxz)
    ((walkRel_two_iff A x z).mpr ⟨y, hxy, hyz⟩)

omit [Fintype V] in
lemma second_iff_walkRel_two {A : V → V → Prop} (hori : IsOriented A)
    (httf : TransTriFree A) (x z : V) : Second A x z ↔ WalkRel A 2 x z := by
  rw [walkRel_two_iff]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · rintro ⟨y, hxy, hyz⟩
    refine ⟨?_, httf x y z hxy hyz, ⟨y, hxy, hyz⟩⟩
    rintro rfl
    exact hori.2 x y hxy hyz

lemma matPow_nonneg {P : V → V → ℝ} (hPnn : ∀ x y, 0 ≤ P x y) :
    ∀ k x y, 0 ≤ matPow P k x y
  | 0, x, y => by simp only [matPow]; split <;> linarith
  | k + 1, x, z => sum_nonneg (fun y _ => mul_nonneg (matPow_nonneg hPnn k x y) (hPnn y z))

lemma matPow_row_sum {P : V → V → ℝ} (hProw : ∀ x, ∑ y, P x y = 1) :
    ∀ k x, ∑ y, matPow P k x y = 1
  | 0, x => by simp [matPow]
  | k + 1, x => by
      simp only [matPow]
      rw [sum_comm]
      calc
        ∑ y, ∑ z, matPow P k x y * P y z
            = ∑ y, matPow P k x y * ∑ z, P y z :=
              sum_congr rfl (fun y _ => (mul_sum _ _ _).symm)
        _ = ∑ y, matPow P k x y * 1 := sum_congr rfl (fun y _ => by rw [hProw y])
        _ = 1 := by simp only [mul_one]; exact matPow_row_sum hProw k x

lemma matPow_le_one {P : V → V → ℝ} (hPnn : ∀ x y, 0 ≤ P x y)
    (hProw : ∀ x, ∑ y, P x y = 1) (k : ℕ) (x y : V) : matPow P k x y ≤ 1 := by
  have h1 : matPow P k x y ≤ ∑ z, matPow P k x z :=
    single_le_sum (fun z _ => matPow_nonneg hPnn k x z) (mem_univ y)
  linarith [matPow_row_sum hProw k x]

lemma stationary_matPow_balance {P : V → V → ℝ} {μ : V → ℝ} (hstat : IsStationary P μ) :
    ∀ k z, ∑ x, μ x * matPow P k x z = μ z
  | 0, z => by simp [matPow]
  | k + 1, z => by
      simp only [matPow]
      calc
        ∑ x, μ x * ∑ y, matPow P k x y * P y z
            = ∑ x, ∑ y, (μ x * matPow P k x y) * P y z :=
              sum_congr rfl (fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun y _ => by ring))
        _ = ∑ y, (∑ x, μ x * matPow P k x y) * P y z := by
              rw [sum_comm]; exact sum_congr rfl (fun y _ => (sum_mul _ _ _).symm)
        _ = ∑ y, μ y * P y z :=
              sum_congr rfl (fun y _ => by rw [stationary_matPow_balance hstat k y])
        _ = μ z := hstat.balance z

/-! ## Section 2: Unconditional Existence of Stationary Distributions -/

/-- **Theorem 1 (`exists_stationary_of_row_stochastic`):**
Every row-stochastic transition kernel `P` on a finite nonempty type `V` admits a stationary
probability distribution `μ`, proved via Cesàro averaging and compactness of `[0, 1]^V`. -/
theorem exists_stationary_of_row_stochastic [Nonempty V] (P : V → V → ℝ)
    (hPnn : ∀ x y, 0 ≤ P x y) (hProw : ∀ x, ∑ y, P x y = 1) :
    ∃ μ : V → ℝ, IsStationary P μ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let K : Set (V → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let ν : ℕ → V → ℝ := fun T y =>
    (∑ t ∈ range (T + 1), matPow P t v₀ y) / ((T : ℝ) + 1)
  have hν_mem : ∀ T, ν T ∈ K := by
    intro T y _
    have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (sum_nonneg (fun t _ => matPow_nonneg hPnn t v₀ y)) hpos.le
    · rw [div_le_one hpos]
      have hle : ∑ t ∈ range (T + 1), matPow P t v₀ y ≤ ∑ _t ∈ range (T + 1), (1 : ℝ) :=
        sum_le_sum (fun t _ => matPow_le_one hPnn hProw t v₀ y)
      simpa using hle
  obtain ⟨μ, hμK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hν_mem
  have hcoord : ∀ y : V, Tendsto (fun k => ν (φ k) y) atTop (nhds (μ y)) := fun y =>
    (continuous_apply y).continuousAt.tendsto.comp hφ_lim
  have hν_sum : ∀ T, ∑ y, ν T y = 1 := by
    intro T
    have hpos : ((T : ℝ) + 1) ≠ 0 := by positivity
    simp only [ν]
    rw [← sum_div, sum_comm]
    have hinner : ∑ t ∈ range (T + 1), ∑ y, matPow P t v₀ y = (T : ℝ) + 1 := by
      simp_rw [matPow_row_sum hProw]
      simp
    rw [hinner, div_self hpos]
  have hμ_sum : ∑ y, μ y = 1 := by
    have hlim_sum : Tendsto (fun k => ∑ y, ν (φ k) y) atTop (nhds (∑ y, μ y)) :=
      tendsto_finsetSum univ (fun y _ => hcoord y)
    have hconst : (fun k => ∑ y, ν (φ k) y) = fun _ => (1 : ℝ) := funext (fun k => hν_sum (φ k))
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hν_bal : ∀ T y,
      (∑ x, ν T x * P x y) - ν T y =
        (matPow P (T + 1) v₀ y - matPow P 0 v₀ y) / ((T : ℝ) + 1) := by
    intro T y
    simp only [ν]
    have hsum1 : ∑ x, ((∑ t ∈ range (T + 1), matPow P t v₀ x) / ((T : ℝ) + 1)) * P x y =
        (∑ t ∈ range (T + 1), matPow P (t + 1) v₀ y) / ((T : ℝ) + 1) := by
      simp_rw [div_mul_eq_mul_div, ← sum_div]
      congr 1
      calc
        ∑ x, (∑ t ∈ range (T + 1), matPow P t v₀ x) * P x y
            = ∑ x, ∑ t ∈ range (T + 1), matPow P t v₀ x * P x y :=
              sum_congr rfl (fun x _ => sum_mul _ _ _)
        _ = ∑ t ∈ range (T + 1), ∑ x, matPow P t v₀ x * P x y := sum_comm
        _ = ∑ t ∈ range (T + 1), matPow P (t + 1) v₀ y := rfl
    rw [hsum1, ← sub_div]
    congr 1
    have htele : ∑ t ∈ range (T + 1), (matPow P (t + 1) v₀ y - matPow P t v₀ y) =
        matPow P (T + 1) v₀ y - matPow P 0 v₀ y :=
      sum_range_sub (fun t => matPow P t v₀ y) (T + 1)
    rw [sum_sub_distrib] at htele
    exact htele
  have hμ_bal : ∀ y, ∑ x, μ x * P x y = μ y := by
    intro y
    have hlim_lhs : Tendsto (fun k => (∑ x, ν (φ k) x * P x y) - ν (φ k) y) atTop
        (nhds ((∑ x, μ x * P x y) - μ y)) :=
      (tendsto_finsetSum univ (fun x _ => (hcoord x).mul_const (P x y))).sub (hcoord y)
    have hlim_zero : Tendsto (fun k => (∑ x, ν (φ k) x * P x y) - ν (φ k) y) atTop (nhds 0) := by
      simp_rw [hν_bal]
      have hinv : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.comp hφ_mono.tendsto_atTop
      have hneg : Tendsto (fun k => -((1 : ℝ) / ((φ k : ℝ) + 1))) atTop (nhds 0) := by
        simpa using hinv.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hinv (fun k => ?_) (fun k => ?_)
      · have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
        have hlo : -1 ≤ matPow P (φ k + 1) v₀ y - matPow P 0 v₀ y := by
          linarith [matPow_nonneg hPnn (φ k + 1) v₀ y, matPow_le_one hPnn hProw 0 v₀ y]
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hlo hpos.le
      · have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
        have hhi : matPow P (φ k + 1) v₀ y - matPow P 0 v₀ y ≤ 1 := by
          linarith [matPow_le_one hPnn hProw (φ k + 1) v₀ y, matPow_nonneg hPnn 0 v₀ y]
        exact div_le_div_of_nonneg_right hhi hpos.le
    have heq : (∑ x, μ x * P x y) - μ y = 0 := tendsto_nhds_unique hlim_lhs hlim_zero
    linarith
  exact ⟨μ, ⟨fun x => (hμK x (Set.mem_univ x)).1, hμ_sum, hμ_bal⟩⟩

/-! ## Section 3: Helper Properties of `wWalk` and `matPow (wWalk A w)` -/

private lemma wWalk_nonneg (A : V → V → Prop) {w : V → ℝ} {ρ : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x) (x y : V) :
    0 ≤ wWalk A w x y := by
  unfold wWalk
  split
  · exact div_nonneg (hw y) (by linarith [hc x])
  · exact le_rfl

private lemma wWalk_row_sum (A : V → V → Prop) {w : V → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x) (x : V) :
    ∑ y, wWalk A w x y = 1 := by
  unfold wWalk
  rw [← sum_filter, ← sum_div]
  have hcpos : 0 < outWeight A w x := by linarith [hc x]
  exact div_self hcpos.ne'

private lemma matPow_wWalk_le_w_div_rho (A : V → V → Prop) {w : V → ℝ} {ρ : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x) :
    ∀ j, 1 ≤ j → ∀ x z, matPow (wWalk A w) j x z ≤ w z / ρ
  | 0, hj, _, _ => by omega
  | 1, _, x, z => by
      have hmat : matPow (wWalk A w) 1 x z = wWalk A w x z := by
        simp [matPow]
      rw [hmat]
      unfold wWalk
      split
      · exact div_le_div_of_nonneg_left (hw z) hρ (hc x)
      · exact div_nonneg (hw z) hρ.le
  | j + 2, _, x, z => by
      simp only [matPow]
      have hPnn := wWalk_nonneg A hw hρ hc
      have hProw := wWalk_row_sum A hρ hc
      have hstep : ∀ y, wWalk A w y z ≤ w z / ρ := fun y => by
        unfold wWalk
        split
        · exact div_le_div_of_nonneg_left (hw z) hρ (hc y)
        · exact div_nonneg (hw z) hρ.le
      calc
        ∑ y, matPow (wWalk A w) (j + 1) x y * wWalk A w y z
            ≤ ∑ y, matPow (wWalk A w) (j + 1) x y * (w z / ρ) :=
              sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hstep y)
                (matPow_nonneg hPnn (j + 1) x y))
        _ = (∑ y, matPow (wWalk A w) (j + 1) x y) * (w z / ρ) := (sum_mul _ _ _).symm
        _ = w z / ρ := by rw [matPow_row_sum hProw (j + 1) x, one_mul]

private lemma matPow_wWalk_supp (A : V → V → Prop) {w : V → ℝ} {ρ : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x) :
    ∀ j x z, 0 < matPow (wWalk A w) j x z → WalkRel A j x z
  | 0, x, z, hpos => by
      simp only [matPow] at hpos
      by_contra hne
      simp only [WalkRel] at hne
      rw [ite_eq_right hne] at hpos
      linarith
  | j + 1, x, z, hpos => by
      simp only [matPow] at hpos
      have hPnn := wWalk_nonneg A hw hρ hc
      have hex : ∃ y ∈ univ, 0 < matPow (wWalk A w) j x y * wWalk A w y z := by
        by_contra! hall
        have hle : ∑ y, matPow (wWalk A w) j x y * wWalk A w y z ≤ 0 :=
          sum_nonpos (fun y hy => hall y hy)
        linarith
      obtain ⟨y, _, hypos⟩ := hex
      have h1 : 0 < matPow (wWalk A w) j x y := by
        by_contra! hle
        have h0 : matPow (wWalk A w) j x y = 0 :=
          le_antisymm hle (matPow_nonneg hPnn j x y)
        simp [h0] at hypos
      have h2 : 0 < wWalk A w y z := by
        by_contra! hle
        have h0 : wWalk A w y z = 0 := le_antisymm hle (hPnn y z)
        simp [h0] at hypos
      have hyz : A y z := by
        by_contra hnot
        unfold wWalk at h2
        simp [hnot] at h2
      exact ⟨y, matPow_wWalk_supp A hw hρ hc j x y h1, hyz⟩

private lemma stationary_supp_w_pos {A : V → V → Prop} {w μ : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hstat : IsStationary (wWalk A w) μ) {y : V}
    (hμy : 0 < μ y) : 0 < w y := by
  by_contra! hle
  have hwy0 : w y = 0 := le_antisymm hle (hw y)
  have hzero : ∑ x, μ x * wWalk A w x y = 0 := sum_eq_zero (fun x _ => by
    unfold wWalk; split <;> simp [hwy0])
  linarith [hstat.balance y]

/-! ## Section 4: Exact Finite-Algebraic `χ²` Walk Ball-Quadratic Law & Shortcut-Free All-`q` CH -/

/-- Elementary `χ²`-divergence lower bound (2 lines of pure algebra, zero logs/roots):
for `w, μ ∈ Δ(V)` with `μ_z > 0 → w_z > 0`, `1 ≤ ∑_{w_z > 0} μ_z^2 / w_z`. -/
lemma chiSq_ge_one (w μ : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hwsum : ∑ z, w z = 1)
    (hμ : ∀ z, 0 ≤ μ z) (hμsum : ∑ z, μ z = 1)
    (hsupp : ∀ z, 0 < μ z → 0 < w z) :
    1 ≤ ∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z := by
  have hpt : ∀ z : V, 2 * μ z - w z ≤ if 0 < w z then (μ z) ^ 2 / w z else 0 := by
    intro z
    by_cases hwz : 0 < w z
    · rw [ite_eq_left hwz]
      have hsq : 0 ≤ (μ z - w z) ^ 2 / w z := div_nonneg (sq_nonneg _) hwz.le
      have hid : (μ z) ^ 2 / w z - (2 * μ z - w z) = (μ z - w z) ^ 2 / w z := by
        field_simp [hwz.ne']
        ring
      linarith
    · rw [ite_eq_right hwz]
      have hw0 : w z = 0 := le_antisymm (not_lt.mp hwz) (hw z)
      have hμ0 : μ z = 0 := by
        by_contra hne
        have hpos : 0 < μ z := lt_of_le_of_ne (hμ z) (Ne.symm hne)
        exact hwz (hsupp z hpos)
      simp [hw0, hμ0]
  have hsum : ∑ z, (2 * μ z - w z) ≤ ∑ z, if 0 < w z then (μ z) ^ 2 / w z else 0 :=
    sum_le_sum (fun z _ => hpt z)
  rw [sum_sub_distrib, ← mul_sum, hμsum, hwsum, ← sum_filter] at hsum
  linarith

/-- **Theorem 2 (`chiSq_walk_ball_quadratic_step` — Exact Finite-Algebraic `χ²` Walk Law):**
For EVERY finite digraph `A`, EVERY `w ∈ Δ(V)` with `Aw ≥ ρ 1` (`0 < ρ`), EVERY stationary
distribution `μ` of `wWalk A w`, and EVERY step count `j ≥ 1`:
  `ρ ≤ ρ * ∑_{w_z > 0} μ_z^2 / w_z ≤ μ^T W^(j) μ`. -/
theorem chiSq_walk_ball_quadratic_step (A : V → V → Prop) (w μ : V → ℝ) (ρ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) (j : ℕ) (hj : 1 ≤ j) :
    ρ ≤ ρ * (∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z) ∧
      ρ * (∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z) ≤
        ∑ x, ∑ z, if WalkRel A j x z then μ x * μ z else 0 := by
  have hPnn := wWalk_nonneg A hw hρ hc
  have hchi : 1 ≤ ∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z :=
    chiSq_ge_one w μ hw hwsum hstat.nonneg hstat.sum_one (fun z h => stationary_supp_w_pos hw hstat h)
  constructor
  · nlinarith
  · -- Pointwise bound for every z with w z > 0: ρ * μ z ^ 2 / w z ≤ μ z * ∑_{WalkRel j x z} μ x
    have hpt : ∀ z ∈ univ.filter (fun z => 0 < w z),
        ρ * ((μ z) ^ 2 / w z) ≤ ∑ x, if WalkRel A j x z then μ x * μ z else 0 := by
      intro z hz
      have hwz : 0 < w z := (mem_filter.mp hz).2
      have hbal : μ z = ∑ x, μ x * matPow (wWalk A w) j x z :=
        (stationary_matPow_balance hstat j z).symm
      have hle_mu : μ z ≤ (w z / ρ) * ∑ x, if WalkRel A j x z then μ x else 0 := by
        rw [hbal, mul_sum]
        refine sum_le_sum (fun x _ => ?_)
        by_cases hpos : 0 < matPow (wWalk A w) j x z
        · have hrel : WalkRel A j x z := matPow_wWalk_supp A hw hρ hc j x z hpos
          rw [ite_eq_left hrel]
          have hbound := matPow_wWalk_le_w_div_rho A hw hρ hc j hj x z
          have := mul_le_mul_of_nonneg_left hbound (hstat.nonneg x)
          linarith
        · have h0 : matPow (wWalk A w) j x z = 0 :=
            le_antisymm (not_lt.mp hpos) (matPow_nonneg hPnn j x z)
          rw [h0, mul_zero]
          split
          · exact mul_nonneg (div_nonneg hwz.le hρ.le) (hstat.nonneg x)
          · exact mul_nonneg (div_nonneg hwz.le hρ.le) le_rfl
      have hmul := mul_le_mul_of_nonneg_left hle_mu (div_nonneg (mul_nonneg hρ.le (hstat.nonneg z)) hwz.le)
      have hlhs : (ρ * μ z / w z) * μ z = ρ * ((μ z) ^ 2 / w z) := by
        field_simp [hwz.ne']
      have hrhs : (ρ * μ z / w z) * ((w z / ρ) * ∑ x, if WalkRel A j x z then μ x else 0) =
          ∑ x, if WalkRel A j x z then μ x * μ z else 0 := by
        have hcoeff : (ρ * μ z / w z) * (w z / ρ) = μ z := by
          field_simp [hwz.ne', hρ.ne']
        rw [← mul_assoc, hcoeff, mul_sum]
        refine sum_congr rfl (fun x _ => ?_)
        split <;> ring
      linarith
    calc
      ρ * (∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z)
          = ∑ z ∈ univ.filter (fun z => 0 < w z), ρ * ((μ z) ^ 2 / w z) := mul_sum _ _ _
      _ ≤ ∑ z ∈ univ.filter (fun z => 0 < w z), ∑ x, if WalkRel A j x z then μ x * μ z else 0 :=
          sum_le_sum hpt
      _ ≤ ∑ z, ∑ x, if WalkRel A j x z then μ x * μ z else 0 := by
          refine sum_le_univ_sum_of_nonneg (fun z => sum_nonneg (fun x _ => ?_))
          split
          · exact mul_nonneg (hstat.nonneg x) (hstat.nonneg z)
          · exact le_rfl
      _ = ∑ x, ∑ z, if WalkRel A j x z then μ x * μ z else 0 := sum_comm

/-- **Corollary 2a (`walk_quad_A_ge_rho` — Finite-Algebraic Cesàro Walk Bound):**
For EVERY finite digraph `A`, `w ∈ Δ(V)` with `Aw ≥ ρ 1` (`ρ > 0`), and stationary `μ` of
`wWalk A w`, `ρ ≤ μ^T A μ` (with zero limits and zero irreducibility assumptions). -/
theorem walk_quad_A_ge_rho (A : V → V → Prop) (w μ : V → ℝ) (ρ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    ρ ≤ ∑ x, ∑ y, if A x y then μ x * μ y else 0 := by
  obtain ⟨h1, h2⟩ := chiSq_walk_ball_quadratic_step A w μ ρ hw hwsum hρ hc hstat 1 le_rfl
  have heq : (∑ x, ∑ y, if WalkRel A 1 x y then μ x * μ y else 0) =
      ∑ x, ∑ y, if A x y then μ x * μ y else 0 :=
    sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp [walkRel_one_iff]))
  linarith

/-- Sum of squares of any probability vector on a nonempty finite set is strictly positive. -/
private lemma sum_sq_pos_of_prob [Nonempty V] {μ : V → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) : 0 < ∑ x, (μ x) ^ 2 := by
  have hex : ∃ x₀ : V, 0 < μ x₀ := by
    by_contra! hall
    have h0 : ∑ x, μ x = 0 := sum_eq_zero (fun x _ => le_antisymm (hall x) (hnn x))
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  have hle : (μ x₀) ^ 2 ≤ ∑ x, (μ x) ^ 2 :=
    single_le_sum (fun x _ => sq_nonneg (μ x)) (mem_univ x₀)
  have hpos : 0 < (μ x₀) ^ 2 := sq_pos_of_pos hx₀
  linarith

/-- **Corollary 2b (`ball_quadratic_implies_CH3` — 4-Line `3`-Free Ball-Quadratic Reduction):**
On any `3`-free oriented graph `A`, if a probability vector `μ` satisfies
`3 * ρ ≤ 2 * (μ^T A μ) + (μ^T B μ)`, then `ρ < 1 / 3`. -/
theorem ball_quadratic_implies_CH3 [Nonempty V] (A : V → V → Prop) (h3f : IsKFree A 3)
    (μ : V → ℝ) (hμnn : ∀ x, 0 ≤ μ x) (hμsum : ∑ x, μ x = 1) (ρ : ℝ)
    (hbq : 3 * ρ ≤
      2 * (∑ x, ∑ y, if A x y then μ x * μ y else 0) +
        (∑ x, ∑ y, if Second A x y then μ x * μ y else 0)) :
    ρ < 1 / 3 := by
  have hori : IsOriented A := isOriented_of_isKFree_two (by omega) h3f
  -- Pairwise disjointness of I, A, A^T, Second on any 3-free digraph:
  have hpt : ∀ x y : V,
      (if x = y then μ x * μ y else 0) +
      (if A x y then μ x * μ y else 0) +
      (if A y x then μ x * μ y else 0) +
      (if Second A x y then μ x * μ y else 0) ≤ μ x * μ y := by
    intro x y
    have hnn : 0 ≤ μ x * μ y := mul_nonneg (hμnn x) (hμnn y)
    by_cases hxy_eq : x = y
    · subst hxy_eq
      have h1 : ¬ A x x := hori.1 x
      have h2 : ¬ Second A x x := fun h => h.1 rfl
      simp [h1, h2]
    · by_cases hA : A x y
      · have hAT : ¬ A y x := hori.2 x y hA
        have hS : ¬ Second A x y := fun h => h.2.1 hA
        simp [hxy_eq, hA, hAT, hS]
      · by_cases hAT : A y x
        · have hS : ¬ Second A x y := by
            rintro ⟨_, _, z, hxz, hzy⟩
            have h3 : WalkRel A 3 x x := ⟨y, ⟨z, ⟨x, rfl, hxz⟩, hzy⟩, hAT⟩
            exact h3f 3 (by omega) le_rfl x h3
          simp [hxy_eq, hA, hAT, hS]
        · by_cases hS : Second A x y
          · simp [hxy_eq, hA, hAT, hS]
          · simp [hxy_eq, hA, hAT, hS, hnn]
  have hsum_le :
      (∑ x, (μ x) ^ 2) +
      (∑ x, ∑ y, if A x y then μ x * μ y else 0) +
      (∑ x, ∑ y, if A y x then μ x * μ y else 0) +
      (∑ x, ∑ y, if Second A x y then μ x * μ y else 0) ≤ 1 := by
    have hdiag : (∑ x, ∑ y, if x = y then μ x * μ y else 0) = ∑ x, (μ x) ^ 2 :=
      sum_congr rfl (fun x _ => by simp [sq])
    have htot : (∑ x, ∑ y, μ x * μ y) = 1 := by
      simp_rw [← mul_sum, hμsum, mul_one, hμsum]
    have hle :
        ∑ x, ∑ y,
          ((if x = y then μ x * μ y else 0) +
           (if A x y then μ x * μ y else 0) +
           (if A y x then μ x * μ y else 0) +
           (if Second A x y then μ x * μ y else 0)) ≤
        ∑ x, ∑ y, μ x * μ y :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => hpt x y))
    simp only [sum_add_distrib] at hle
    rw [hdiag, htot] at hle
    exact hle
  have hsym : (∑ x, ∑ y, if A y x then μ x * μ y else 0) =
      ∑ x, ∑ y, if A x y then μ x * μ y else 0 := by
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    split <;> ring
  have hsq_pos : 0 < ∑ x, (μ x) ^ 2 := sum_sq_pos_of_prob hμnn hμsum
  linarith

/-- **Theorem 3 (`shortcut_free_all_q_CH` — Unconditional All-`q`, All-`r` Shortcut-Free CH):**
On EVERY finite nonempty `q`-free (`q ≥ 2`) digraph `A` that is shortcut-free up to `q - 1`:
1. For EVERY `w ∈ Δ(V)` with `Aw ≥ ρ 1` (`0 < ρ`), `ρ < 1 / q`.
2. In particular, if every vertex has out-degree `≥ r` (`r ≥ 1`), then **`q * r < |V|`**! -/
theorem shortcut_free_all_q_CH [Nonempty V] (A : V → V → Prop) (q : ℕ) (hq : 2 ≤ q)
    (hqf : IsKFree A q) (hns : NoShortcutsUpTo A (q - 1)) :
    (∀ (w : V → ℝ) (ρ : ℝ), (∀ x, 0 ≤ w x) → (∑ x, w x = 1) → 0 < ρ →
      (∀ x, ρ ≤ outWeight A w x) → ρ < 1 / (q : ℝ)) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ x, r ≤ (outN A x).card) → q * r < Fintype.card V) := by
  have hfrac : ∀ (w : V → ℝ) (ρ : ℝ), (∀ x, 0 ≤ w x) → (∑ x, w x = 1) → 0 < ρ →
      (∀ x, ρ ≤ outWeight A w x) → ρ < 1 / (q : ℝ) := by
    intro w ρ hw hwsum hρ hc
    obtain ⟨μ, hstat⟩ := exists_stationary_of_row_stochastic (wWalk A w)
      (wWalk_nonneg A hw hρ hc) (wWalk_row_sum A hρ hc)
    -- Pointwise disjointness of I, A^T, WalkRel 1, ..., WalkRel (q - 1):
    have hpt : ∀ x z : V,
        (if x = z then μ x * μ z else 0) +
        (if A z x then μ x * μ z else 0) +
        (∑ j ∈ Icc 1 (q - 1), if WalkRel A j x z then μ x * μ z else 0) ≤ μ x * μ z := by
      intro x z
      have hnn : 0 ≤ μ x * μ z := mul_nonneg (hstat.nonneg x) (hstat.nonneg z)
      have hhori : IsOriented A := isOriented_of_isKFree_two hq hqf
      by_cases hxz : x = z
      · subst hxz
        have hAT : ¬ A x x := hhori.1 x
        have hW : ∑ j ∈ Icc 1 (q - 1), (if WalkRel A j x x then μ x * μ x else 0) = 0 :=
          sum_eq_zero (fun j hj => by
            have hj1 := (mem_Icc.mp hj).1
            have hj2 := (mem_Icc.mp hj).2
            rw [ite_eq_right (hqf j hj1 (by omega) x)])
        simp [hAT, hW]
      · by_cases hAT : A z x
        · have hW : ∑ j ∈ Icc 1 (q - 1), (if WalkRel A j x z then μ x * μ z else 0) = 0 :=
            sum_eq_zero (fun j hj => by
              have hj1 := (mem_Icc.mp hj).1
              have hj2 := (mem_Icc.mp hj).2
              have hnot : ¬ WalkRel A j x z := fun hwj =>
                hqf (j + 1) (by omega) (by omega) x ⟨z, hwj, hAT⟩
              rw [ite_eq_right hnot])
          simp [hxz, hAT, hW]
        · rw [ite_eq_right hxz, ite_eq_right hAT, zero_add, zero_add]
          by_cases hex : ∃ j ∈ Icc 1 (q - 1), WalkRel A j x z
          · obtain ⟨j₀, hj₀, hrel₀⟩ := hex
            have hsingle : ∑ j ∈ Icc 1 (q - 1), (if WalkRel A j x z then μ x * μ z else 0) =
                μ x * μ z := by
              rw [sum_eq_single j₀]
              · exact ite_eq_left hrel₀
              · intro j hj hne
                have hnot : ¬ WalkRel A j x z := by
                  intro hrel
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · exact hns j j₀ (mem_Icc.mp hj).1 hlt (mem_Icc.mp hj₀).2 x z hrel hrel₀
                  · exact hns j₀ j (mem_Icc.mp hj₀).1 hgt (mem_Icc.mp hj).2 x z hrel₀ hrel
                exact ite_eq_right hnot
              · intro hnot; exact absurd hj₀ hnot
            linarith
          · push Not at hex
            have hzero : ∑ j ∈ Icc 1 (q - 1), (if WalkRel A j x z then μ x * μ z else 0) = 0 :=
              sum_eq_zero (fun j hj => ite_eq_right (hex j hj))
            linarith
    have hsum_le :
        (∑ x, (μ x) ^ 2) +
        (∑ x, ∑ z, if A z x then μ x * μ z else 0) +
        (∑ j ∈ Icc 1 (q - 1), ∑ x, ∑ z, if WalkRel A j x z then μ x * μ z else 0) ≤ 1 := by
      have hle :
          ∑ x, ∑ z,
            ((if x = z then μ x * μ z else 0) +
             (if A z x then μ x * μ z else 0) +
             (∑ j ∈ Icc 1 (q - 1), if WalkRel A j x z then μ x * μ z else 0)) ≤
          ∑ x, ∑ z, μ x * μ z :=
        sum_le_sum (fun x _ => sum_le_sum (fun z _ => hpt x z))
      simp only [sum_add_distrib] at hle
      have hdiag : (∑ x, ∑ z, if x = z then μ x * μ z else 0) = ∑ x, (μ x) ^ 2 :=
        sum_congr rfl (fun x _ => by simp [sq])
      have htot : (∑ x, ∑ z, μ x * μ z) = 1 := by
        simp_rw [← mul_sum, hstat.sum_one, mul_one, hstat.sum_one]
      have hswap : (∑ x, ∑ z, ∑ j ∈ Icc 1 (q - 1), if WalkRel A j x z then μ x * μ z else 0) =
          ∑ j ∈ Icc 1 (q - 1), ∑ x, ∑ z, if WalkRel A j x z then μ x * μ z else 0 := by
        calc
          ∑ x, ∑ z, ∑ j ∈ Icc 1 (q - 1), (if WalkRel A j x z then μ x * μ z else 0)
              = ∑ x, ∑ j ∈ Icc 1 (q - 1), ∑ z, (if WalkRel A j x z then μ x * μ z else 0) :=
                sum_congr rfl (fun x _ => sum_comm)
          _ = ∑ j ∈ Icc 1 (q - 1), ∑ x, ∑ z, (if WalkRel A j x z then μ x * μ z else 0) := sum_comm
      rw [hdiag, htot, hswap] at hle
      exact hle
    have hAT_ge : ρ ≤ ∑ x, ∑ z, if A z x then μ x * μ z else 0 := by
      have hsym : (∑ x, ∑ z, if A z x then μ x * μ z else 0) =
          ∑ x, ∑ z, if A x z then μ x * μ z else 0 := by
        rw [sum_comm]; exact sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => by split <;> ring))
      rw [hsym]
      exact walk_quad_A_ge_rho A w μ ρ hw hwsum hρ hc hstat
    have hW_ge : ((q - 1 : ℕ) : ℝ) * ρ ≤
        ∑ j ∈ Icc 1 (q - 1), ∑ x, ∑ z, if WalkRel A j x z then μ x * μ z else 0 := by
      have hterm : ∀ j ∈ Icc 1 (q - 1),
          ρ ≤ ∑ x, ∑ z, if WalkRel A j x z then μ x * μ z else 0 := by
        intro j hj
        obtain ⟨h1, h2⟩ := chiSq_walk_ball_quadratic_step A w μ ρ hw hwsum hρ hc hstat j (mem_Icc.mp hj).1
        linarith
      have hle := sum_le_sum hterm
      have hcard : (Icc 1 (q - 1)).card = q - 1 := by simp
      rw [sum_const, hcard, nsmul_eq_mul] at hle
      exact hle
    have hqcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
      have : q - 1 + 1 = q := by omega
      exact_mod_cast this
    have hsq_pos : 0 < ∑ x, (μ x) ^ 2 := sum_sq_pos_of_prob hstat.nonneg hstat.sum_one
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hlt : (q : ℝ) * ρ < 1 := by nlinarith
    rw [lt_div_iff₀ hq_pos]
    linarith
  refine ⟨hfrac, fun r hr hdeg => ?_⟩
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
  have hw : ∀ x, 0 ≤ w x := fun _ => div_nonneg zero_le_one hnpos.le
  have hwsum : ∑ x, w x = 1 := by
    simp [w, hnpos.ne']
  have hρ : 0 < (r : ℝ) / (Fintype.card V : ℝ) := div_pos (by positivity) hnpos
  have hc : ∀ x, (r : ℝ) / (Fintype.card V : ℝ) ≤ outWeight A w x := by
    intro x
    unfold outWeight
    simp only [w, sum_const, nsmul_eq_mul, mul_one_div]
    have hcard : (r : ℝ) ≤ ((univ.filter (fun y => A x y)).card : ℝ) := by
      exact_mod_cast hdeg x
    exact div_le_div_of_nonneg_right hcard hnpos.le
  have hlt := hfrac w ((r : ℝ) / (Fintype.card V : ℝ)) hw hwsum hρ hc
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_div_iff₀ hnpos hq_pos, one_mul] at hlt
  have hcast : ((q * r : ℕ) : ℝ) < (Fintype.card V : ℝ) := by push_cast; linarith
  exact_mod_cast hcast

/-! ## Section 5: All-`k` Shortcut-Free Circulation–Entropy & Simultaneous `INREG-SD_{k+2}` -/

/-- Elementary telescoping entropy lemma (`Real.add_one_le_exp`). -/
private lemma circulation_entropy_core (F : V → V → ℝ) (μ w : V → ℝ)
    (hFnn : ∀ x y, 0 ≤ F x y)
    (hrow : ∀ x, ∑ y, F x y = μ x)
    (hcol : ∀ y, ∑ x, F x y = μ y)
    (hsum : ∑ x, μ x = 1)
    (hpos : ∀ x y, 0 < F x y → 0 < μ x ∧ 0 < μ y ∧ 0 < w x ∧ 0 < w y) :
    1 ≤ ∑ x, ∑ y, if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0 := by
  let φ : V → ℝ := fun x => if 0 < μ x ∧ 0 < w x then Real.log (μ x / w x) else 0
  have hpoint : ∀ x y : V,
      F x y + F x y * φ y - F x y * φ x ≤
        if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0 := by
    intro x y
    by_cases hF : 0 < F x y
    · rw [ite_eq_left hF]
      obtain ⟨hμx, hμy, hwx, hwy⟩ := hpos x y hF
      have hφx : φ x = Real.log (μ x / w x) := ite_eq_left ⟨hμx, hwx⟩
      have hφy : φ y = Real.log (μ y / w y) := ite_eq_left ⟨hμy, hwy⟩
      have hratio_pos : 0 < (μ y * w x) / (μ x * w y) := by positivity
      have hlog_eq : Real.log ((μ y * w x) / (μ x * w y)) =
          Real.log (μ y / w y) - Real.log (μ x / w x) := by
        have hdiv : (μ y * w x) / (μ x * w y) = (μ y / w y) / (μ x / w x) := by
          field_simp [hμx.ne', hwy.ne', hwx.ne']
        rw [hdiv, Real.log_div (div_pos hμy hwy).ne' (div_pos hμx hwx).ne']
      have hexp := Real.add_one_le_exp (Real.log ((μ y * w x) / (μ x * w y)))
      rw [Real.exp_log hratio_pos, hlog_eq] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp hF.le
      rw [hφx, hφy]
      linarith
    · rw [ite_eq_right hF]
      have hF0 : F x y = 0 := le_antisymm (not_lt.mp hF) (hFnn x y)
      simp [hF0]
  have hsum_le :
      ∑ x, ∑ y, (F x y + F x y * φ y - F x y * φ x) ≤
        ∑ x, ∑ y, if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0 :=
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => hpoint x y))
  have hlhs : ∑ x, ∑ y, (F x y + F x y * φ y - F x y * φ x) = 1 := by
    simp only [sum_sub_distrib, sum_add_distrib]
    have h1 : ∑ x, ∑ y, F x y = 1 := by simp_rw [hrow]; exact hsum
    have h2 : ∑ x, ∑ y, F x y * φ y = ∑ y, μ y * φ y := by
      rw [sum_comm]; exact sum_congr rfl (fun y _ => by rw [← sum_mul, hcol y])
    have h3 : ∑ x, ∑ y, F x y * φ x = ∑ x, μ x * φ x :=
      sum_congr rfl (fun x _ => by rw [← sum_mul, hrow x])
    rw [h1, h2, h3]; ring
  linarith

/-- Universal `j`-step walk-entropy theorem: for ANY digraph `A`, `w ≥ 0` with `Aw ≥ 1`,
stationary `μ` of `wWalk A w`, and EVERY `j ≥ 1`: `1 ≤ ∑ z, μ z * walkInWeight A j w z`. -/
theorem circulation_entropy_walk_step (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ ∑ z, μ z * walkInWeight A j w z := by
  let P := wWalk A w
  let F : V → V → ℝ := fun x z => μ x * matPow P j x z
  have hPnn := wWalk_nonneg A hw zero_lt_one hc
  have hProw := wWalk_row_sum A zero_lt_one hc
  have hFnn : ∀ x z, 0 ≤ F x z := fun x z =>
    mul_nonneg (hstat.nonneg x) (matPow_nonneg hPnn j x z)
  have hrow : ∀ x, ∑ z, F x z = μ x := fun x => by
    dsimp only [F]
    rw [← mul_sum, matPow_row_sum hProw j x, mul_one]
  have hcol : ∀ z, ∑ x, F x z = μ z := fun z => stationary_matPow_balance hstat j z
  have hpos : ∀ x z, 0 < F x z → 0 < μ x ∧ 0 < μ z ∧ 0 < w x ∧ 0 < w z := by
    intro x z hF
    have hμx : 0 < μ x := by
      by_contra! hle
      have h0 : μ x = 0 := le_antisymm hle (hstat.nonneg x)
      simp [F, h0] at hF
    have hμz : 0 < μ z := by
      have hle : F x z ≤ ∑ u, F u z := single_le_sum (fun u _ => hFnn u z) (mem_univ x)
      rw [hcol z] at hle; linarith
    exact ⟨hμx, hμz, stationary_supp_w_pos hw hstat hμx, stationary_supp_w_pos hw hstat hμz⟩
  have hcore := circulation_entropy_core F μ w hFnn hrow hcol hstat.sum_one hpos
  have hpt : ∀ x z : V,
      (if 0 < F x z then F x z * ((μ z * w x) / (μ x * w z)) else 0) ≤
        if WalkRel A j x z then μ z * w x else 0 := by
    intro x z
    by_cases hF : 0 < F x z
    · rw [ite_eq_left hF]
      obtain ⟨hμx, hμz, hwx, hwy⟩ := hpos x z hF
      have hPj_pos : 0 < matPow P j x z := by
        by_contra! hle
        have h0 : matPow P j x z = 0 := le_antisymm hle (matPow_nonneg hPnn j x z)
        simp [F, h0] at hF
      have hrel : WalkRel A j x z := matPow_wWalk_supp A hw zero_lt_one hc j x z hPj_pos
      rw [ite_eq_left hrel]
      have hbound : matPow P j x z ≤ w z := by
        simpa using matPow_wWalk_le_w_div_rho A hw zero_lt_one hc j hj x z
      have hsim : F x z * ((μ z * w x) / (μ x * w z)) = (matPow P j x z / w z) * (μ z * w x) := by
        simp only [F]; field_simp [hμx.ne', hwy.ne']
      rw [hsim]
      have hdiv : matPow P j x z / w z ≤ 1 := (div_le_one hwy).mpr hbound
      nlinarith [mul_nonneg hμz.le hwx.le]
    · rw [ite_eq_right hF]
      split
      · exact mul_nonneg (hstat.nonneg z) (hw x)
      · exact le_rfl
  have hle :
      ∑ x, ∑ z, (if 0 < F x z then F x z * ((μ z * w x) / (μ x * w z)) else 0) ≤
        ∑ x, ∑ z, if WalkRel A j x z then μ z * w x else 0 :=
    sum_le_sum (fun x _ => sum_le_sum (fun z _ => hpt x z))
  have hrhs : (∑ x, ∑ z, if WalkRel A j x z then μ z * w x else 0) =
      ∑ z, μ z * walkInWeight A j w z := by
    rw [sum_comm]
    refine sum_congr rfl (fun z _ => ?_)
    unfold walkInWeight
    rw [mul_sum, ← sum_filter]
  linarith

/-- Circulation inclusion `C(A) ⊆ Σ_2(A)` on every oriented transitive-triangle-free graph. -/
private lemma circulation_subset_seymour_of_ttf {A : V → V → Prop} (hori : IsOriented A)
    (httf : TransTriFree A) {f : V → V → ℝ} {σ : V → ℝ}
    (hcirc : UnitCirculation A f σ) : InSeymourDual A σ := by
  refine ⟨fun x => by rw [← hcirc.out_eq x]; exact sum_nonneg (fun z _ => hcirc.nonneg x z),
    hcirc.sum_one, fun y => ?_⟩
  have hsub : ∀ a : V, A a y → ∀ u : V, A u a → Second A u y := by
    intro a hay u hua
    exact ⟨by rintro rfl; exact hori.2 a u hay hua, httf u a y hua hay, a, hua, hay⟩
  let Ny := univ.filter (fun x => A x y)
  have hpt : ∀ u : V, ∑ a ∈ Ny, f u a ≤ if Second A u y then σ u else 0 := by
    intro u
    by_cases hsec : Second A u y
    · rw [ite_eq_left hsec, ← hcirc.out_eq u]
      exact sum_le_univ_sum_of_nonneg (fun z => hcirc.nonneg u z)
    · rw [ite_eq_right hsec]
      have h0 : ∑ a ∈ Ny, f u a = 0 := sum_eq_zero (fun a ha => by
        by_contra hne
        exact hsec (hsub a (mem_filter.mp ha).2 u (hcirc.supp u a hne)))
      linarith
  calc
    inWeight A σ y = ∑ a ∈ Ny, σ a := rfl
    _ = ∑ a ∈ Ny, ∑ u, f u a := sum_congr rfl (fun a _ => (hcirc.in_eq a).symm)
    _ = ∑ u, ∑ a ∈ Ny, f u a := sum_comm
    _ ≤ ∑ u, if Second A u y then σ u else 0 := sum_le_sum (fun u _ => hpt u)
    _ = secondInWeight A σ y := by unfold secondInWeight; rw [sum_filter]

/-- **Theorem 4 (`all_k_shortcut_free_inreg_sd` — Unconditional All-`k` Shortcut-Free
Circulation–Entropy & Simultaneous `INREG-SD_{k+2}` Closure):**
For EVERY finite nonempty `k`-free (`k ≥ 2`) digraph `A` with `NoShortcutsUpTo A k` and EVERY
`w ≥ 0` with `outWeight A w x ≥ 1` everywhere, there exists ONE single stationary circulation
`μ ∈ Σ_2(A)` simultaneously certifying:
1. Per-shell entropy bound: `∀ j ∈ [1..k], 1 ≤ ∑ z, μ z * walkInWeight A j w z`,
2. Cumulative ball bound: `(k : ℝ) ≤ ∑ z, μ z * ballInWeight A k w z`,
3. Pointwise primal `INREG-SD_{k+2}` and per-shell `L_j` closure for EVERY `u ≥ 0`!
(Holds WITHOUT requiring `Δ^-(A) ≤ 2` or `r`-in-regularity!) -/
theorem all_k_shortcut_free_inreg_sd [Nonempty V] (A : V → V → Prop) (k : ℕ) (hk : 2 ≤ k)
    (hkf : IsKFree A k) (hns : NoShortcutsUpTo A k)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) :
    ∃ μ : V → ℝ,
      UnitCirculation A (fun x y => μ x * wWalk A w x y) μ ∧
      InSeymourDual A μ ∧
      (∀ j, 1 ≤ j → j ≤ k → 1 ≤ ∑ z, μ z * walkInWeight A j w z) ∧
      ((k : ℝ) ≤ ∑ z, μ z * ballInWeight A k w z) ∧
      (∀ u : V → ℝ, (∀ y, 0 ≤ u y) →
        (∀ j, 1 ≤ j → j ≤ k →
          ∃ x, 1 ≤ walkInWeight A j w x + secondOutWeight A u x - outWeight A u x) ∧
        (∃ x, (k : ℝ) ≤ ballInWeight A k w x + secondOutWeight A u x - outWeight A u x)) := by
  have hori := isOriented_of_isKFree_two hk hkf
  have httf := transTriFree_of_noShortcuts_two hk hns
  obtain ⟨μ, hstat⟩ := exists_stationary_of_row_stochastic (wWalk A w)
    (wWalk_nonneg A hw zero_lt_one hc) (wWalk_row_sum A zero_lt_one hc)
  have hcirc : UnitCirculation A (fun x y => μ x * wWalk A w x y) μ :=
    { nonneg := fun x y => mul_nonneg (hstat.nonneg x) (wWalk_nonneg A hw zero_lt_one hc x y)
      supp := fun x y hne => by
        by_contra hnot; unfold wWalk at hne; simp [hnot] at hne
      out_eq := fun x => by rw [← mul_sum, wWalk_row_sum A zero_lt_one hc x, mul_one]
      in_eq := hstat.balance
      sum_one := hstat.sum_one }
  have hSey : InSeymourDual A μ := circulation_subset_seymour_of_ttf hori httf hcirc
  have hshell : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ ∑ z, μ z * walkInWeight A j w z :=
    fun j hj _ => circulation_entropy_walk_step A w μ hw hc hstat j hj
  -- Under NoShortcutsUpTo A k, walkInWeight j are pairwise disjoint inside ballInWeight k:
  have hball_eq : ∀ z : V, ∑ j ∈ Icc 1 k, walkInWeight A j w z = ballInWeight A k w z := by
    intro z
    unfold walkInWeight ballInWeight
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases hball : BallRel A k x z
    · rw [ite_eq_left hball]
      obtain ⟨j₀, hj₀1, hj₀2, hrel₀⟩ := hball
      rw [sum_eq_single j₀]
      · exact ite_eq_left hrel₀
      · intro j hj hne
        have hnot : ¬ WalkRel A j x z := fun hrel => by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hns j j₀ (mem_Icc.mp hj).1 hlt hj₀2 x z hrel hrel₀
          · exact hns j₀ j hj₀1 hgt (mem_Icc.mp hj).2 x z hrel₀ hrel
        exact ite_eq_right hnot
      · intro hnot; exact absurd (mem_Icc.mpr ⟨hj₀1, hj₀2⟩) hnot
    · rw [ite_eq_right hball]
      exact sum_eq_zero (fun j hj => by
        have hnot : ¬ WalkRel A j x z := fun hrel =>
          hball ⟨j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, hrel⟩
        exact ite_eq_right hnot)
  have hball : (k : ℝ) ≤ ∑ z, μ z * ballInWeight A k w z := by
    have hsum_shells : (k : ℝ) ≤ ∑ j ∈ Icc 1 k, ∑ z, μ z * walkInWeight A j w z := by
      have hle := sum_le_sum (fun j hj => hshell j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
      have hcard : (Icc 1 k).card = k := by simp
      simpa [hcard] using hle
    have heq : (∑ j ∈ Icc 1 k, ∑ z, μ z * walkInWeight A j w z) =
        ∑ z, μ z * ballInWeight A k w z := by
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      rw [← mul_sum, hball_eq z]
    linarith
  refine ⟨μ, hcirc, hSey, hshell, hball, fun u hu => ?_⟩
  have hswap_out : ∑ x, μ x * outWeight A u x = ∑ y, u y * inWeight A μ y := by
    calc
      ∑ x, μ x * outWeight A u x = ∑ x, ∑ y, if A x y then μ x * u y else 0 :=
        sum_congr rfl (fun x _ => by unfold outWeight; rw [mul_sum, ← sum_filter])
      _ = ∑ y, ∑ x, if A x y then μ x * u y else 0 := sum_comm
      _ = ∑ y, u y * inWeight A μ y :=
        sum_congr rfl (fun y _ => by
          unfold inWeight; rw [mul_sum, ← sum_filter]; exact sum_congr rfl (fun x _ => by ring))
  have hswap_sec : ∑ x, μ x * secondOutWeight A u x = ∑ y, u y * secondInWeight A μ y := by
    calc
      ∑ x, μ x * secondOutWeight A u x = ∑ x, ∑ y, if Second A x y then μ x * u y else 0 :=
        sum_congr rfl (fun x _ => by unfold secondOutWeight; rw [mul_sum, ← sum_filter])
      _ = ∑ y, ∑ x, if Second A x y then μ x * u y else 0 := sum_comm
      _ = ∑ y, u y * secondInWeight A μ y :=
        sum_congr rfl (fun y _ => by
          unfold secondInWeight; rw [mul_sum, ← sum_filter]; exact sum_congr rfl (fun x _ => by ring))
  have hsey_u : ∑ x, μ x * outWeight A u x ≤ ∑ x, μ x * secondOutWeight A u x := by
    rw [hswap_out, hswap_sec]
    exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hSey.2.2 y) (hu y))
  have exists_ge_of_avg : ∀ (g : V → ℝ) (c : ℝ), c ≤ ∑ x, μ x * g x → ∃ x, c ≤ g x := by
    intro g c havg
    by_contra! hlt
    have hex : ∃ x₀ : V, 0 < μ x₀ := by
      by_contra! hall
      have h0 : ∑ x, μ x = 0 := sum_eq_zero (fun x _ => le_antisymm (hall x) (hstat.nonneg x))
      linarith [hstat.sum_one]
    obtain ⟨x₀, hx₀⟩ := hex
    have hlt_sum : ∑ x, μ x * g x < ∑ x, μ x * c :=
      sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hlt x).le (hstat.nonneg x))
        ⟨x₀, mem_univ x₀, mul_lt_mul_of_pos_left (hlt x₀) hx₀⟩
    rw [← sum_mul, hstat.sum_one, one_mul] at hlt_sum
    linarith
  constructor
  · intro j hj1 hj2
    apply exists_ge_of_avg _ 1
    have hexp : ∑ x, μ x * (walkInWeight A j w x + secondOutWeight A u x - outWeight A u x) =
        (∑ x, μ x * walkInWeight A j w x) + (∑ x, μ x * secondOutWeight A u x) -
          (∑ x, μ x * outWeight A u x) := by
      simp_rw [mul_sub, mul_add]; rw [sum_sub_distrib, sum_add_distrib]
    linarith [hshell j hj1 hj2]
  · apply exists_ge_of_avg _ (k : ℝ)
    have hexp : ∑ x, μ x * (ballInWeight A k w x + secondOutWeight A u x - outWeight A u x) =
        (∑ x, μ x * ballInWeight A k w x) + (∑ x, μ x * secondOutWeight A u x) -
          (∑ x, μ x * outWeight A u x) := by
      simp_rw [mul_sub, mul_add]; rw [sum_sub_distrib, sum_add_distrib]
    linarith

/-- **Theorem 5 (`ball_in_weight_ge_k_implies_all_q_CH` — 5-Line All-`q` Global Reduction):**
On ANY finite `q`-free (`q ≥ 2`), `r`-out-regular (`r ≥ 1`) digraph `A` with stationary `μ`
of the uniform walk `wWalk A (fun _ => 1 / r)`: if `μ^T B_{≤q-1}^T w ≥ q - 1`, then
**`q * r < |V|`**! (Notice: for `q = 3`, this is `μ^T (A + B)^T w ≥ 2`, implied by
`T1` + `μ^T B^T w ≥ 1`!) -/
theorem ball_in_weight_ge_k_implies_all_q_CH (A : V → V → Prop) (q r : ℕ)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hqf : IsKFree A q)
    (hreg : ∀ x, (outN A x).card = r) (μ : V → ℝ)
    (hμnn : ∀ x, 0 ≤ μ x) (hμsum : ∑ x, μ x = 1)
    (hball : ((q - 1 : ℕ) : ℝ) ≤ ∑ z, μ z * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z) :
    q * r < Fintype.card V := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  -- For every z, {z}, outN A z, and BallIn (q - 1) z are pairwise disjoint in V!
  have hpt : ∀ z : V, (1 : ℝ) + (r : ℝ) +
      (r : ℝ) * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z ≤ (Fintype.card V : ℝ) := by
    intro z
    let Bz := univ.filter (fun x => BallRel A (q - 1) x z)
    have hball_card : (r : ℝ) * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z = (Bz.card : ℝ) := by
      unfold ballInWeight
      simp only [Bz, sum_const, nsmul_eq_mul]
      field_simp [hr_pos.ne']
    rw [hball_card]
    have hz_not_out : z ∉ outN A z := by
      simp only [outN, mem_filter, mem_univ, true_and]
      exact fun h => hqf 1 le_rfl (by omega) z ((walkRel_one_iff A z z).mpr h)
    have hz_not_B : z ∉ Bz := by
      simp only [Bz, mem_filter, mem_univ, true_and]
      rintro ⟨j, hj1, hj2, hrel⟩
      exact hqf j hj1 (by omega) z hrel
    have hdisj_oB : Disjoint (outN A z) Bz := by
      rw [disjoint_left]
      intro x hx1 hx2
      have hzx : A z x := (mem_filter.mp hx1).2
      obtain ⟨j, hj1, hj2, hxz⟩ := (mem_filter.mp hx2).2
      have hprep : ∀ s (a b c : V), A a b → WalkRel A s b c → WalkRel A (s + 1) a c := by
        intro s
        induction s with
        | zero =>
            intro a b c hab hbc
            cases hbc
            exact ⟨a, rfl, hab⟩
        | succ s ih =>
            intro a b c hab ⟨d, hbd, hdc⟩
            exact ⟨d, ih a b d hab hbd, hdc⟩
      exact hqf (j + 1) (by omega) (by omega) z (hprep j z x z hzx hxz)
    have hdisj1 : Disjoint ({z} : Finset V) (outN A z ∪ Bz) := by
      rw [disjoint_singleton_left, mem_union]
      exact not_or.mpr ⟨hz_not_out, hz_not_B⟩
    have hcard_le : ({z} ∪ (outN A z ∪ Bz)).card ≤ Fintype.card V := card_le_univ _
    rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj_oB, card_singleton, hreg z] at hcard_le
    have hnat : 1 + r + Bz.card ≤ Fintype.card V := by omega
    have hcast : ((1 + r + Bz.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have havg : ∑ z, μ z * ((1 : ℝ) + (r : ℝ) +
      (r : ℝ) * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z) ≤ (Fintype.card V : ℝ) := by
    calc
      ∑ z, μ z * ((1 : ℝ) + (r : ℝ) +
          (r : ℝ) * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z)
          ≤ ∑ z, μ z * (Fintype.card V : ℝ) :=
            sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hμnn z))
      _ = (Fintype.card V : ℝ) := by rw [← sum_mul, hμsum, one_mul]
  have hexp : ∑ z, μ z * ((1 : ℝ) + (r : ℝ) +
      (r : ℝ) * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z) =
      1 + (r : ℝ) + (r : ℝ) * ∑ z, μ z * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z := by
    have h1 : ∀ z, μ z * ((1 : ℝ) + (r : ℝ) +
        (r : ℝ) * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z) =
        μ z * (1 + (r : ℝ)) + (r : ℝ) * (μ z * ballInWeight A (q - 1) (fun _ => 1 / (r : ℝ)) z) :=
      fun z => by ring
    simp_rw [h1]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, hμsum, one_mul]
  have hqcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
    have : q - 1 + 1 = q := by omega
    exact_mod_cast this
  have hstrict : ((q * r : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hstrict

/-! ## Section 6: Universal `I_loc ↔ Idea 4` Stationary Identity & Bellman Positivity -/

/-- Exact stationary coboundary vanishing: `E_μ[P ψ - ψ] = 0` for any stationary `μ` of `P`. -/
theorem stationary_coboundary_zero (P : V → V → ℝ) (μ ψ : V → ℝ)
    (hstat : IsStationary P μ) :
    ∑ x, μ x * ((∑ y, P x y * ψ y) - ψ x) = 0 := by
  have h1 : ∑ x, μ x * (∑ y, P x y * ψ y) = ∑ y, μ y * ψ y := by
    calc
      ∑ x, μ x * (∑ y, P x y * ψ y)
          = ∑ x, ∑ y, (μ x * P x y) * ψ y :=
            sum_congr rfl (fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun y _ => by ring))
      _ = ∑ y, (∑ x, μ x * P x y) * ψ y := by
            rw [sum_comm]; exact sum_congr rfl (fun y _ => (sum_mul _ _ _).symm)
      _ = ∑ y, μ y * ψ y := sum_congr rfl (fun y _ => by rw [hstat.balance y])
  simp_rw [mul_sub]
  rw [sum_sub_distrib, h1, sub_self]

/-- **Theorem 6 (`I_loc_idea4_identity` — Universal `I_loc ↔ Idea 4` Conservation Identity):**
For ANY kernel `P`, stationary `μ`, functions `e, t : V → ℝ`, and scalar `c : ℝ`:
  `E_μ[e + P e + c (P t - t)] = 2 E_μ[e]`.
Unifies both the unweighted `r`-out-regular (`e = d^{++} - r`, `t = |E(L_1, L_1)| / r`) and
weighted (`e = w(L_2) - ρ`, `t = t_w`) stationary conservation identities. -/
theorem I_loc_idea4_identity (P : V → V → ℝ) (μ e t : V → ℝ) (c : ℝ)
    (hstat : IsStationary P μ) :
    ∑ x, μ x * (e x + (∑ y, P x y * e y) + c * ((∑ y, P x y * t y) - t x)) =
      2 * ∑ x, μ x * e x := by
  have hce := stationary_coboundary_zero P μ e hstat
  have hct := stationary_coboundary_zero P μ t hstat
  have hsplit : ∀ x, μ x * (e x + (∑ y, P x y * e y) + c * ((∑ y, P x y * t y) - t x)) =
      2 * (μ x * e x) + μ x * ((∑ y, P x y * e y) - e x) +
        c * (μ x * ((∑ y, P x y * t y) - t x)) := fun x => by ring
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hce, hct]
  ring

/-- **Pointwise Bellman Positivity Principle:**
If `0 ≤ e x + (P ψ) x - ψ x` for every `x`, then `0 ≤ E_μ[e]`. -/
theorem bellman_positivity (P : V → V → ℝ) (μ e ψ : V → ℝ)
    (hstat : IsStationary P μ)
    (hbell : ∀ x, 0 ≤ e x + (∑ y, P x y * ψ y) - ψ x) :
    0 ≤ ∑ x, μ x * e x := by
  have hsum : 0 ≤ ∑ x, μ x * (e x + (∑ y, P x y * ψ y) - ψ x) :=
    sum_nonneg (fun x _ => mul_nonneg (hstat.nonneg x) (hbell x))
  have hexp : ∑ x, μ x * (e x + (∑ y, P x y * ψ y) - ψ x) =
      (∑ x, μ x * e x) + ∑ x, μ x * ((∑ y, P x y * ψ y) - ψ x) := by
    have h1 : ∀ x, μ x * (e x + (∑ y, P x y * ψ y) - ψ x) =
        μ x * e x + μ x * ((∑ y, P x y * ψ y) - ψ x) := fun x => by ring
    simp_rw [h1]
    exact sum_add_distrib
  rw [hexp, stationary_coboundary_zero P μ ψ hstat, add_zero] at hsum
  exact hsum

/-! ## Section 7: 1-Bit Bellman Proofs of Idea 4 (`r = 3` & `3`-Free `r = 4`) & Seymour-Free `CH(3, 4)` -/

/-- If `u ∈ N^+(x)` has no out-neighbors inside `N^+(x)` (a sink of `D[N^+(x)]`),
then `N^+(u) ⊆ N^{++}(x)` in any oriented graph. -/
private lemma outN_subset_secondOutN_of_sink {A : V → V → Prop} (hori : IsOriented A)
    {x u : V} (hxu : A x u) (hsink : ∀ v ∈ outN A x, ¬ A u v) :
    outN A u ⊆ secondOutN A x := by
  intro z hz
  have huz : A u z := (mem_filter.mp hz).2
  have hxz_ne : x ≠ z := by rintro rfl; exact hori.2 x u hxu huz
  have hnot_xz : ¬ A x z := fun hxz => hsink z (mem_filter.mpr ⟨mem_univ z, hxz⟩) huz
  exact mem_filter.mpr ⟨mem_univ z, hxz_ne, hnot_xz, u, hxu, huz⟩

/-- Any acyclic finite nonempty set `T` in an oriented graph contains a sink in `T`. -/
private lemma exists_sink_of_no_cycle_le_three {A : V → V → Prop} (h3f : IsKFree A 3)
    {T : Finset V} (hTne : T.Nonempty) (hTcard : T.card ≤ 3) :
    ∃ t ∈ T, ∀ t' ∈ T, ¬ A t t' := by
  have hori := isOriented_of_isKFree_two (by omega) h3f
  by_contra! hnosink
  obtain ⟨t₀, ht₀⟩ := hTne
  obtain ⟨t₁, ht₁, h01⟩ := hnosink t₀ ht₀
  obtain ⟨t₂, ht₂, h12⟩ := hnosink t₁ ht₁
  obtain ⟨t₃, ht₃, h23⟩ := hnosink t₂ ht₂
  have hne01 : t₀ ≠ t₁ := by rintro rfl; exact hori.1 t₀ h01
  have hne12 : t₁ ≠ t₂ := by rintro rfl; exact hori.1 t₁ h12
  have hne02 : t₀ ≠ t₂ := by rintro rfl; exact hori.2 t₀ t₁ h01 h12
  have hne23 : t₂ ≠ t₃ := by rintro rfl; exact hori.1 t₂ h23
  have hne13 : t₁ ≠ t₃ := by rintro rfl; exact hori.2 t₁ t₂ h12 h23
  have hne03 : t₀ ≠ t₃ := by
    rintro rfl
    exact h3f 3 (by omega) le_rfl t₀ ⟨t₂, ⟨t₁, ⟨t₀, rfl, h01⟩, h12⟩, h23⟩
  have hsub : ({t₀, t₁, t₂, t₃} : Finset V) ⊆ T := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({t₀, t₁, t₂, t₃} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]
  have hle := card_le_card hsub
  omega

/-- **Theorem 7 (`idea4_oriented_r3` — 1-Bit Bellman Proof of Idea 4 for Oriented `r = 3`):**
On EVERY finite oriented `3`-out-regular digraph `A`, the 1-bit potential `ψ(z) = 1_{z ∈ C*}`
(where `C* = {u | ∃ x, d^{++}(x) < 3 ∧ A x u}`) satisfies the pointwise Bellman inequality
`0 ≤ (d^{++}(x) - 3) + (P ψ)(x) - ψ(x)` at EVERY vertex `x`, proving `3 ≤ E_μ[d^{++}]` for
EVERY stationary distribution `μ` of `unifWalk A 3`. -/
theorem idea4_oriented_r3 (A : V → V → Prop) (hori : IsOriented A)
    (hreg : ∀ x, (outN A x).card = 3) :
    let Xbad : V → Prop := fun x => (secondOutN A x).card < 3
    let Cstar : V → Prop := fun u => ∃ x, Xbad x ∧ A x u
    let ψ : V → ℝ := fun z => if Cstar z then 1 else 0
    (∀ x, 0 ≤ ((secondOutN A x).card : ℝ) - 3 +
        (∑ y, unifWalk A 3 x y * ψ y) - ψ x) ∧
    (∀ μ, IsStationary (unifWalk A 3) μ →
        (3 : ℝ) ≤ ∑ x, μ x * ((secondOutN A x).card : ℝ)) := by
  intro Xbad Cstar ψ
  -- Step 1: Every x has d^{++}(x) ≥ 2; if x ∈ Xbad then d^{++}(x) = 2 and D[N^+(x)] is a C_3.
  -- Moreover, every u ∈ Cstar has d^{++}(u) ≥ 4!
  have hCstar_ge4 : ∀ u, Cstar u → 4 ≤ (secondOutN A u).card := by
    rintro u ⟨x, hxbad, hxu⟩
    have hS_card : (outN A x).card = 3 := hreg x
    -- Every v ∈ outN A x must have an out-neighbor in outN A x (otherwise d^{++}(x) ≥ 3!)
    have hnosink : ∀ v ∈ outN A x, ∃ w ∈ outN A x, A v w := by
      intro v hv
      by_contra! hs
      have hsub := outN_subset_secondOutN_of_sink hori (mem_filter.mp hv).2 hs
      have h3 : 3 ≤ (secondOutN A x).card := by
        rw [← hreg v]; exact card_le_card hsub
      exact absurd h3 (not_le.mpr hxbad)
    obtain ⟨v, hv, huv⟩ := hnosink u (mem_filter.mpr ⟨mem_univ u, hxu⟩)
    obtain ⟨w, hw, hvw⟩ := hnosink v hv
    have hne_uv : u ≠ v := by rintro rfl; exact hori.1 u huv
    have hne_vw : v ≠ w := by rintro rfl; exact hori.1 v hvw
    have hne_uw : u ≠ w := by rintro rfl; exact hori.2 u v huv hvw
    have hS_eq : outN A x = {u, v, w} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with hzu | hzv | hzw
        · rw [hzu]; exact mem_filter.mpr ⟨mem_univ u, hxu⟩
        · rw [hzv]; exact hv
        · rw [hzw]; exact hw
      · rw [hS_card, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne_vw]
        · simp [hne_uv, hne_uw]
    -- w must have an out-neighbor in {u, v, w}; by orientation it must be u!
    obtain ⟨w', hw', hww'⟩ := hnosink w hw
    rw [hS_eq] at hw'
    have hwu : A w u := by
      simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with h1 | h2 | h3
      · rw [h1] at hww'; exact hww'
      · rw [h2] at hww'; exact absurd hww' (hori.2 v w hvw)
      · rw [h3] at hww'; exact absurd hww' (hori.1 w)
    -- Every vertex of {u, v, w} has outN z \ outN x ⊆ secondOutN x of size ≥ 2; since |secondOutN x| ≤ 2,
    -- ALL THREE share the exact same 2-element external out-neighborhood T = secondOutN A x!
    have hext_sub : ∀ z ∈ outN A x, outN A z \ outN A x ⊆ secondOutN A x := by
      intro z hz t ht
      obtain ⟨hzt, htn⟩ := mem_sdiff.mp ht
      have hztA : A z t := (mem_filter.mp hzt).2
      have hxzA : A x z := (mem_filter.mp hz).2
      have hnot_xt : ¬ A x t := fun h => htn (mem_filter.mpr ⟨mem_univ t, h⟩)
      have hne_xt : x ≠ t := fun h => by rw [← h] at hztA; exact hori.2 x z hxzA hztA
      exact mem_filter.mpr ⟨mem_univ t, hne_xt, hnot_xt, z, hxzA, hztA⟩
    -- For each z ∈ {u, v, w}, |outN z ∩ outN x| ≤ 1 (since z beats 1 in C_3, beaten by 1, ≠ z)
    have hint_le1 : ∀ z ∈ outN A x, (outN A z ∩ outN A x).card ≤ 1 := by
      intro z hz
      rw [hS_eq] at hz ⊢
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with hzu | hzv | hzw
      · rw [hzu]
        have hsub : outN A u ∩ ({u, v, w} : Finset V) ⊆ {v} := by
          intro t ht
          obtain ⟨hut, htS⟩ := mem_inter.mp ht
          have hutA : A u t := (mem_filter.mp hut).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with h1 | h2 | h3
          · rw [h1] at hutA; exact absurd hutA (hori.1 u)
          · exact h2
          · rw [h3] at hutA; exact absurd hutA (hori.2 w u hwu)
        exact (card_le_card hsub).trans (by simp)
      · rw [hzv]
        have hsub : outN A v ∩ ({u, v, w} : Finset V) ⊆ {w} := by
          intro t ht
          obtain ⟨hvt, htS⟩ := mem_inter.mp ht
          have hvtA : A v t := (mem_filter.mp hvt).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with h1 | h2 | h3
          · rw [h1] at hvtA; exact absurd hvtA (hori.2 u v huv)
          · rw [h2] at hvtA; exact absurd hvtA (hori.1 v)
          · exact h3
        exact (card_le_card hsub).trans (by simp)
      · rw [hzw]
        have hsub : outN A w ∩ ({u, v, w} : Finset V) ⊆ {u} := by
          intro t ht
          obtain ⟨hwt, htS⟩ := mem_inter.mp ht
          have hwtA : A w t := (mem_filter.mp hwt).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with h1 | h2 | h3
          · exact h1
          · rw [h2] at hwtA; exact absurd hwtA (hori.2 v w hvw)
          · rw [h3] at hwtA; exact absurd hwtA (hori.1 w)
        exact (card_le_card hsub).trans (by simp)
    have hext_eq : ∀ z ∈ outN A x, outN A z \ outN A x = secondOutN A x := by
      intro z hz
      have hsplit : (outN A z ∩ outN A x).card + (outN A z \ outN A x).card = 3 := by
        rw [card_inter_add_card_sdiff, hreg z]
      have hge2 : 2 ≤ (outN A z \ outN A x).card := by linarith [hint_le1 z hz]
      exact eq_of_subset_of_card_le (hext_sub z hz) (by omega)
    have hT_card : (secondOutN A x).card = 2 := by
      have hsplit : (outN A u ∩ outN A x).card + (outN A u \ outN A x).card = 3 := by
        rw [card_inter_add_card_sdiff, hreg u]
      have hge2 : 2 ≤ (outN A u \ outN A x).card := by linarith [hint_le1 u (mem_filter.mpr ⟨mem_univ u, hxu⟩)]
      have hle2 : (outN A u \ outN A x).card ≤ (secondOutN A x).card :=
        card_le_card (hext_sub u (mem_filter.mpr ⟨mem_univ u, hxu⟩))
      omega
    -- All of {u, v, w} beat every t ∈ T = secondOutN A x!
    have hall_beat_T : ∀ z ∈ outN A x, ∀ t ∈ secondOutN A x, A z t := by
      intro z hz t ht
      rw [← hext_eq z hz] at ht
      exact (mem_filter.mp (mem_sdiff.mp ht).1).2
    -- Since |T| = 2 and A is oriented, T has a sink t* ∈ T!
    have hex_sink_T : ∃ t ∈ secondOutN A x, ∀ t' ∈ secondOutN A x, ¬ A t t' := by
      obtain ⟨t₁, t₂, hne12, hTeq⟩ := card_eq_two.mp hT_card
      by_cases h12 : A t₁ t₂
      · refine ⟨t₂, by rw [hTeq]; simp, fun t' ht' => ?_⟩
        rw [hTeq] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with h1 | h2
        · rw [h1]; exact hori.2 t₁ t₂ h12
        · rw [h2]; exact hori.1 t₂
      · refine ⟨t₁, by rw [hTeq]; simp, fun t' ht' => ?_⟩
        rw [hTeq] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with h1 | h2
        · rw [h1]; exact hori.1 t₁
        · rw [h2]; exact h12
    obtain ⟨t, htT, htsink⟩ := hex_sink_T
    -- t is a sink of outN A u = {v} ∪ T!
    have hut : A u t := hall_beat_T u (mem_filter.mpr ⟨mem_univ u, hxu⟩) t htT
    have ht_sink_Nu : ∀ y ∈ outN A u, ¬ A t y := by
      intro y hy hty
      by_cases hyS : y ∈ outN A x
      · exact hori.2 y t (hall_beat_T y hyS t htT) hty
      · have hyT : y ∈ secondOutN A x := by
          rw [← hext_eq u (mem_filter.mpr ⟨mem_univ u, hxu⟩)]
          exact mem_sdiff.mpr ⟨hy, hyS⟩
        exact htsink y hyT hty
    have hsub_t : outN A t ⊆ secondOutN A u := outN_subset_secondOutN_of_sink hori hut ht_sink_Nu
    -- Also w ∈ secondOutN A u AND w ∉ outN A t (since w → t)!
    have hw_in_sec : w ∈ secondOutN A u :=
      mem_filter.mpr ⟨mem_univ w, hne_uw, hori.2 w u hwu, v, huv, hvw⟩
    have hw_not_t : w ∉ outN A t := fun h =>
      hori.2 w t (hall_beat_T w hw t htT) (mem_filter.mp h).2
    have hsub_ins : insert w (outN A t) ⊆ secondOutN A u := insert_subset hw_in_sec hsub_t
    have hcard_ins : (insert w (outN A t)).card = 4 := by
      rw [card_insert_of_notMem hw_not_t, hreg t]
    exact hcard_ins ▸ card_le_card hsub_ins
  -- Step 2: Every x has d^{++}(x) ≥ 2 (if x ∈ Xbad, then d^{++}(x) = 2!)
  have hdpp_ge2 : ∀ x, 2 ≤ (secondOutN A x).card := by
    intro x
    by_cases hbad : Xbad x
    · have hex_le1 : ∃ u ∈ outN A x, (outN A u ∩ outN A x).card ≤ 1 := by
        have h2sum : 2 * (∑ u ∈ outN A x, (outN A u ∩ outN A x).card) ≤ 6 := by
          have hpair : ∑ u ∈ outN A x, ∑ v ∈ outN A x,
              ((if A u v then 1 else 0) + (if A v u then 1 else 0)) ≤
              ∑ u ∈ outN A x, ∑ v ∈ outN A x, if u ≠ v then 1 else 0 := by
            refine sum_le_sum (fun u _ => sum_le_sum (fun v _ => ?_))
            by_cases heq : u = v
            · subst heq; simp [hori.1 u]
            · rw [ite_eq_left heq]
              by_cases h1 : A u v
              · simp [h1, hori.2 u v h1]
              · by_cases h2 : A v u <;> simp [h1, h2]
          have hlhs : ∑ u ∈ outN A x, ∑ v ∈ outN A x,
              ((if A u v then 1 else 0) + (if A v u then 1 else 0)) =
              2 * ∑ u ∈ outN A x, (outN A u ∩ outN A x).card := by
            simp_rw [sum_add_distrib]
            have h1 : ∀ u, ∑ v ∈ outN A x, (if A u v then 1 else 0) = (outN A u ∩ outN A x).card := by
              intro u
              rw [← card_filter]
              congr 1; ext v; simp [outN, and_comm]
            have h2 : ∑ u ∈ outN A x, ∑ v ∈ outN A x, (if A v u then 1 else 0) =
                ∑ u ∈ outN A x, (outN A u ∩ outN A x).card := by
              rw [sum_comm]; exact sum_congr rfl (fun u _ => h1 u)
            simp_rw [h1]
            omega
          have hrhs : ∑ u ∈ outN A x, ∑ v ∈ outN A x, (if u ≠ v then 1 else 0) = 6 := by
            have hinner : ∀ u ∈ outN A x, ∑ v ∈ outN A x, (if u ≠ v then 1 else 0) = 2 := by
              intro u hu
              rw [← card_filter]
              have heq : (outN A x).filter (fun v => u ≠ v) = (outN A x).erase u := by
                ext v; simp [ne_comm, and_comm]
              rw [heq, card_erase_of_mem hu, hreg x]
            rw [sum_congr rfl hinner, sum_const, hreg x]
            rfl
          omega
        by_contra! hall
        have hge : 6 ≤ ∑ u ∈ outN A x, (outN A u ∩ outN A x).card := by
          have hle : ∑ _u ∈ outN A x, 2 ≤ ∑ u ∈ outN A x, (outN A u ∩ outN A x).card :=
            sum_le_sum (fun u hu => Nat.succ_le_of_lt (hall u hu))
          simp [hreg x] at hle
          omega
        omega
      obtain ⟨u, hu, hle1⟩ := hex_le1
      have hsplit : (outN A u ∩ outN A x).card + (outN A u \ outN A x).card = 3 := by
        rw [card_inter_add_card_sdiff, hreg u]
      have hsub : outN A u \ outN A x ⊆ secondOutN A x := by
        intro z hz
        obtain ⟨huz, hzn⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_univ z, fun h => by rw [← h] at huz; exact hori.2 x u (mem_filter.mp hu).2 (mem_filter.mp huz).2,
          fun h => hzn (mem_filter.mpr ⟨mem_univ z, h⟩), u, (mem_filter.mp hu).2, (mem_filter.mp huz).2⟩
      have hle := card_le_card hsub
      omega
    · have : 3 ≤ (secondOutN A x).card := not_lt.mp hbad
      omega
  -- Step 3: Pointwise 1-bit Bellman verification!
  have hbell : ∀ x, 0 ≤ ((secondOutN A x).card : ℝ) - 3 +
      (∑ y, unifWalk A 3 x y * ψ y) - ψ x := by
    intro x
    have hPψ_nn : 0 ≤ ∑ y, unifWalk A 3 x y * ψ y := by
      refine sum_nonneg (fun y _ => mul_nonneg ?_ ?_)
      · unfold unifWalk; split <;> positivity
      · dsimp only [ψ]; split <;> linarith
    by_cases hxbad : Xbad x
    · have hnotC : ¬ Cstar x := fun hC => by
        have h4 := hCstar_ge4 x hC
        exact absurd h4 (by omega)
      have hψx : ψ x = 0 := ite_eq_right hnotC
      have hPψ_eq : ∑ y, unifWalk A 3 x y * ψ y = 1 := by
        have hpt : ∀ y, unifWalk A 3 x y * ψ y = unifWalk A 3 x y := by
          intro y
          unfold unifWalk
          split
          · rename_i hxy
            have hCy : Cstar y := ⟨x, hxbad, hxy⟩
            dsimp only [ψ]; rw [ite_eq_left hCy, mul_one]
          · ring
        simp_rw [hpt]
        unfold unifWalk
        rw [← sum_filter, sum_const]
        have hc : (univ.filter (fun y => A x y)).card = 3 := hreg x
        rw [hc, nsmul_eq_mul]; norm_num
      have h2 : (2 : ℝ) ≤ ((secondOutN A x).card : ℝ) := by exact_mod_cast hdpp_ge2 x
      rw [hψx, hPψ_eq]
      linarith
    · by_cases hxC : Cstar x
      · have hψx : ψ x = 1 := ite_eq_left hxC
        have h4 : (4 : ℝ) ≤ ((secondOutN A x).card : ℝ) := by exact_mod_cast hCstar_ge4 x hxC
        rw [hψx]
        linarith
      · have hψx : ψ x = 0 := ite_eq_right hxC
        have h3 : (3 : ℝ) ≤ ((secondOutN A x).card : ℝ) := by exact_mod_cast (not_lt.mp hxbad)
        rw [hψx]
        linarith
  refine ⟨hbell, fun μ hstat => ?_⟩
  have hpos := bellman_positivity (unifWalk A 3) μ
    (fun x => ((secondOutN A x).card : ℝ) - 3) ψ hstat hbell
  have hexp : ∑ x, μ x * (((secondOutN A x).card : ℝ) - 3) =
      (∑ x, μ x * ((secondOutN A x).card : ℝ)) - 3 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hstat.sum_one, one_mul]
  linarith

/-- **Theorem 8 (`idea4_threefree_r4` — 1-Bit Bellman Proof of Idea 4 for `3`-Free `r = 4`):**
On EVERY finite `3`-free `4`-out-regular digraph `A`, the 1-bit potential `ψ(z) = 1_{z ∈ C*}`
(where `C* = {u | ∃ x, d^{++}(x) < 4 ∧ A x u}`) satisfies the pointwise Bellman inequality
`0 ≤ (d^{++}(x) - 4) + (P ψ)(x) - ψ(x)` at EVERY vertex `x`, proving `4 ≤ E_μ[d^{++}]` for
EVERY stationary distribution `μ` of `unifWalk A 4`. -/
theorem idea4_threefree_r4 (A : V → V → Prop) (h3f : IsKFree A 3)
    (hreg : ∀ x, (outN A x).card = 4) :
    let Xbad : V → Prop := fun x => (secondOutN A x).card < 4
    let Cstar : V → Prop := fun u => ∃ x, Xbad x ∧ A x u
    let ψ : V → ℝ := fun z => if Cstar z then 1 else 0
    (∀ x, 0 ≤ ((secondOutN A x).card : ℝ) - 4 +
        (∑ y, unifWalk A 4 x y * ψ y) - ψ x) ∧
    (∀ μ, IsStationary (unifWalk A 4) μ →
        (4 : ℝ) ≤ ∑ x, μ x * ((secondOutN A x).card : ℝ)) := by
  intro Xbad Cstar ψ
  have hori := isOriented_of_isKFree_two (by omega) h3f
  -- Helper: in any 3-free 4-vertex set S, every vertex has internal out-degree ≤ 1 if S is sinkless
  -- (in fact, any sinkless 3-free 4-vertex subgraph IS an induced directed C_4!).
  have hC4_of_nosink : ∀ (x : V) (hnosink : ∀ v ∈ outN A x, ∃ w ∈ outN A x, A v w)
      (u : V) (hu : u ∈ outN A x),
      ∃ u₁ u₂ u₃, u₁ ∈ outN A x ∧ u₂ ∈ outN A x ∧ u₃ ∈ outN A x ∧
        A u u₁ ∧ A u₁ u₂ ∧ A u₂ u₃ ∧ A u₃ u ∧
        u ≠ u₂ ∧ ¬ A u u₂ ∧
        outN A x = {u, u₁, u₂, u₃} ∧
        (∀ z ∈ outN A x, (outN A z ∩ outN A x).card ≤ 1) := by
    intro x hnosink u hu
    obtain ⟨u₁, hu₁, h01⟩ := hnosink u hu
    obtain ⟨u₂, hu₂, h12⟩ := hnosink u₁ hu₁
    obtain ⟨u₃, hu₃, h23⟩ := hnosink u₂ hu₂
    have hne01 : u ≠ u₁ := by rintro rfl; exact hori.1 u h01
    have hne12 : u₁ ≠ u₂ := by rintro rfl; exact hori.1 u₁ h12
    have hne02 : u ≠ u₂ := by rintro rfl; exact hori.2 u u₁ h01 h12
    have hne23 : u₂ ≠ u₃ := by rintro rfl; exact hori.1 u₂ h23
    have hne13 : u₁ ≠ u₃ := by rintro rfl; exact hori.2 u₁ u₂ h12 h23
    have hne03 : u ≠ u₃ := by
      rintro rfl
      exact h3f 3 (by omega) le_rfl u ⟨u₂, ⟨u₁, ⟨u, rfl, h01⟩, h12⟩, h23⟩
    have hS_eq : outN A x = {u, u₁, u₂, u₃} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h0 | h1 | h2 | h3
        · rw [h0]; exact hu
        · rw [h1]; exact hu₁
        · rw [h2]; exact hu₂
        · rw [h3]; exact hu₃
      · rw [hreg x, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne23]
        · simp [hne12, hne13]
        · simp [hne01, hne02, hne03]
    obtain ⟨u₄, hu₄, h34⟩ := hnosink u₃ hu₃
    rw [hS_eq] at hu₄
    have h30 : A u₃ u := by
      simp only [mem_insert, mem_singleton] at hu₄
      rcases hu₄ with h0 | h1 | h2 | h3
      · rw [h0] at h34; exact h34
      · rw [h1] at h34
        exact absurd (⟨u₃, ⟨u₂, ⟨u₁, rfl, h12⟩, h23⟩, h34⟩ : WalkRel A 3 u₁ u₁)
          (h3f 3 (by omega) le_rfl u₁)
      · rw [h2] at h34; exact absurd h34 (hori.2 u₂ u₃ h23)
      · rw [h3] at h34; exact absurd h34 (hori.1 u₃)
    -- No diagonals in C_4 (by 3-freeness!):
    have hnot02 : ¬ A u u₂ := fun h =>
      h3f 3 (by omega) le_rfl u ⟨u₃, ⟨u₂, ⟨u, rfl, h⟩, h23⟩, h30⟩
    have hnot20 : ¬ A u₂ u := fun h =>
      h3f 3 (by omega) le_rfl u ⟨u₂, ⟨u₁, ⟨u, rfl, h01⟩, h12⟩, h⟩
    have hnot13 : ¬ A u₁ u₃ := fun h =>
      h3f 3 (by omega) le_rfl u₁ ⟨u, ⟨u₃, ⟨u₁, rfl, h⟩, h30⟩, h01⟩
    have hnot31 : ¬ A u₃ u₁ := fun h =>
      h3f 3 (by omega) le_rfl u₁ ⟨u₃, ⟨u₂, ⟨u₁, rfl, h12⟩, h23⟩, h⟩
    have hint_le1 : ∀ z ∈ outN A x, (outN A z ∩ outN A x).card ≤ 1 := by
      intro z hz
      rw [hS_eq] at hz ⊢
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h0 | h1 | h2 | h3
      · rw [h0]
        have hsub : outN A u ∩ ({u, u₁, u₂, u₃} : Finset V) ⊆ {u₁} := by
          intro t ht
          have htA : A u t := (mem_filter.mp (mem_inter.mp ht).1).2
          have htS := (mem_inter.mp ht).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with ha | hb | hc | hd
          · rw [ha] at htA; exact absurd htA (hori.1 u)
          · exact hb
          · rw [hc] at htA; exact absurd htA hnot02
          · rw [hd] at htA; exact absurd htA (hori.2 u₃ u h30)
        exact (card_le_card hsub).trans (by simp)
      · rw [h1]
        have hsub : outN A u₁ ∩ ({u, u₁, u₂, u₃} : Finset V) ⊆ {u₂} := by
          intro t ht
          have htA : A u₁ t := (mem_filter.mp (mem_inter.mp ht).1).2
          have htS := (mem_inter.mp ht).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with ha | hb | hc | hd
          · rw [ha] at htA; exact absurd htA (hori.2 u u₁ h01)
          · rw [hb] at htA; exact absurd htA (hori.1 u₁)
          · exact hc
          · rw [hd] at htA; exact absurd htA hnot13
        exact (card_le_card hsub).trans (by simp)
      · rw [h2]
        have hsub : outN A u₂ ∩ ({u, u₁, u₂, u₃} : Finset V) ⊆ {u₃} := by
          intro t ht
          have htA : A u₂ t := (mem_filter.mp (mem_inter.mp ht).1).2
          have htS := (mem_inter.mp ht).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with ha | hb | hc | hd
          · rw [ha] at htA; exact absurd htA hnot20
          · rw [hb] at htA; exact absurd htA (hori.2 u₁ u₂ h12)
          · rw [hc] at htA; exact absurd htA (hori.1 u₂)
          · exact hd
        exact (card_le_card hsub).trans (by simp)
      · rw [h3]
        have hsub : outN A u₃ ∩ ({u, u₁, u₂, u₃} : Finset V) ⊆ {u} := by
          intro t ht
          have htA : A u₃ t := (mem_filter.mp (mem_inter.mp ht).1).2
          have htS := (mem_inter.mp ht).2
          simp only [mem_insert, mem_singleton] at htS
          rw [mem_singleton]
          rcases htS with ha | hb | hc | hd
          · exact ha
          · rw [hb] at htA; exact absurd htA hnot31
          · rw [hc] at htA; exact absurd htA (hori.2 u₂ u₃ h23)
          · rw [hd] at htA; exact absurd htA (hori.1 u₃)
        exact (card_le_card hsub).trans (by simp)
    exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h01, h12, h23, h30, hne02, hnot02, hS_eq, hint_le1⟩
  -- Step 1: Every x has d^{++}(x) ≥ 3!
  have hdpp_ge3 : ∀ x, 3 ≤ (secondOutN A x).card := by
    intro x
    by_cases hbad : Xbad x
    · have hnosink : ∀ v ∈ outN A x, ∃ w ∈ outN A x, A v w := by
        intro v hv
        by_contra! hs
        have hsub := outN_subset_secondOutN_of_sink hori (mem_filter.mp hv).2 hs
        have h4 : 4 ≤ (secondOutN A x).card := by rw [← hreg v]; exact card_le_card hsub
        exact absurd h4 (not_le.mpr hbad)
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [hreg x]; omega : 0 < (outN A x).card)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hint_le1⟩ := hC4_of_nosink x hnosink u hu
      have hsplit : (outN A u ∩ outN A x).card + (outN A u \ outN A x).card = 4 := by
        rw [card_inter_add_card_sdiff, hreg u]
      have hsub : outN A u \ outN A x ⊆ secondOutN A x := by
        intro z hz
        obtain ⟨huz, hzn⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_univ z,
          by rintro rfl; exact hori.2 x u (mem_filter.mp hu).2 (mem_filter.mp huz).2,
          fun h => hzn (mem_filter.mpr ⟨mem_univ z, h⟩),
          u, (mem_filter.mp hu).2, (mem_filter.mp huz).2⟩
      have hle := card_le_card hsub
      have := hint_le1 u hu
      omega
    · have : 4 ≤ (secondOutN A x).card := not_lt.mp hbad
      omega
  -- Step 2: Every u ∈ Cstar has d^{++}(u) ≥ 5!
  have hCstar_ge5 : ∀ u, Cstar u → 5 ≤ (secondOutN A u).card := by
    rintro u ⟨x, hxbad, hxu⟩
    have hu : u ∈ outN A x := mem_filter.mpr ⟨mem_univ u, hxu⟩
    have hnosink : ∀ v ∈ outN A x, ∃ w ∈ outN A x, A v w := by
      intro v hv
      by_contra! hs
      have hsub := outN_subset_secondOutN_of_sink hori (mem_filter.mp hv).2 hs
      have h4 : 4 ≤ (secondOutN A x).card := by rw [← hreg v]; exact card_le_card hsub
      exact absurd h4 (not_le.mpr hxbad)
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h01, h12, _, _, hne02, hnot02, _, hint_le1⟩ :=
      hC4_of_nosink x hnosink u hu
    have hext_sub : ∀ z ∈ outN A x, outN A z \ outN A x ⊆ secondOutN A x := by
      intro z hz t ht
      obtain ⟨hzt, htn⟩ := mem_sdiff.mp ht
      exact mem_filter.mpr ⟨mem_univ t,
        by rintro rfl; exact hori.2 x z (mem_filter.mp hz).2 (mem_filter.mp hzt).2,
        fun h => htn (mem_filter.mpr ⟨mem_univ t, h⟩),
        z, (mem_filter.mp hz).2, (mem_filter.mp hzt).2⟩
    have hext_eq : ∀ z ∈ outN A x, outN A z \ outN A x = secondOutN A x := by
      intro z hz
      have hsplit : (outN A z ∩ outN A x).card + (outN A z \ outN A x).card = 4 := by
        rw [card_inter_add_card_sdiff, hreg z]
      have hge3 : 3 ≤ (outN A z \ outN A x).card := by linarith [hint_le1 z hz]
      exact eq_of_subset_of_card_le (hext_sub z hz) (by omega)
    have hT_card : (secondOutN A x).card = 3 := by
      have hge3 := hdpp_ge3 x
      omega
    have hall_beat_T : ∀ z ∈ outN A x, ∀ t ∈ secondOutN A x, A z t := by
      intro z hz t ht
      rw [← hext_eq z hz] at ht
      exact (mem_filter.mp (mem_sdiff.mp ht).1).2
    -- Since |T| = 3 and A is 3-free, D[T] has a sink t ∈ T!
    obtain ⟨t, htT, htsink⟩ := exists_sink_of_no_cycle_le_three h3f
      (card_pos.mp (by omega : 0 < (secondOutN A x).card)) (by omega)
    have hut : A u t := hall_beat_T u hu t htT
    have ht_sink_Nu : ∀ y ∈ outN A u, ¬ A t y := by
      intro y hy hty
      by_cases hyS : y ∈ outN A x
      · exact hori.2 y t (hall_beat_T y hyS t htT) hty
      · have hyT : y ∈ secondOutN A x := by
          rw [← hext_eq u hu]
          exact mem_sdiff.mpr ⟨hy, hyS⟩
        exact htsink y hyT hty
    have hsub_t : outN A t ⊆ secondOutN A u := outN_subset_secondOutN_of_sink hori hut ht_sink_Nu
    have hu2_in_sec : u₂ ∈ secondOutN A u :=
      mem_filter.mpr ⟨mem_univ u₂, hne02, hnot02, u₁, h01, h12⟩
    have hu2_not_t : u₂ ∉ outN A t := fun h =>
      hori.2 u₂ t (hall_beat_T u₂ hu₂ t htT) (mem_filter.mp h).2
    have hsub_ins : insert u₂ (outN A t) ⊆ secondOutN A u := insert_subset hu2_in_sec hsub_t
    have hcard_ins : (insert u₂ (outN A t)).card = 5 := by
      rw [card_insert_of_notMem hu2_not_t, hreg t]
    exact hcard_ins ▸ card_le_card hsub_ins
  -- Step 3: Pointwise 1-bit Bellman check!
  have hbell : ∀ x, 0 ≤ ((secondOutN A x).card : ℝ) - 4 +
      (∑ y, unifWalk A 4 x y * ψ y) - ψ x := by
    intro x
    have hPψ_nn : 0 ≤ ∑ y, unifWalk A 4 x y * ψ y := by
      refine sum_nonneg (fun y _ => mul_nonneg ?_ ?_)
      · unfold unifWalk; split <;> positivity
      · dsimp only [ψ]; split <;> linarith
    by_cases hxbad : Xbad x
    · have hnotC : ¬ Cstar x := fun hC => absurd (hCstar_ge5 x hC) (by omega)
      have hψx : ψ x = 0 := ite_eq_right hnotC
      have hPψ_eq : ∑ y, unifWalk A 4 x y * ψ y = 1 := by
        have hpt : ∀ y, unifWalk A 4 x y * ψ y = unifWalk A 4 x y := by
          intro y; unfold unifWalk; split
          · rename_i hxy
            have hCy : Cstar y := ⟨x, hxbad, hxy⟩
            dsimp only [ψ]; rw [ite_eq_left hCy, mul_one]
          · ring
        simp_rw [hpt]; unfold unifWalk; rw [← sum_filter, sum_const]
        have hc : (univ.filter (fun y => A x y)).card = 4 := hreg x
        rw [hc, nsmul_eq_mul]; norm_num
      have h3 : (3 : ℝ) ≤ ((secondOutN A x).card : ℝ) := by exact_mod_cast hdpp_ge3 x
      rw [hψx, hPψ_eq]; linarith
    · by_cases hxC : Cstar x
      · have hψx : ψ x = 1 := ite_eq_left hxC
        have h5 : (5 : ℝ) ≤ ((secondOutN A x).card : ℝ) := by exact_mod_cast hCstar_ge5 x hxC
        rw [hψx]; linarith
      · have hψx : ψ x = 0 := ite_eq_right hxC
        have h4 : (4 : ℝ) ≤ ((secondOutN A x).card : ℝ) := by exact_mod_cast (not_lt.mp hxbad)
        rw [hψx]; linarith
  refine ⟨hbell, fun μ hstat => ?_⟩
  have hpos := bellman_positivity (unifWalk A 4) μ
    (fun x => ((secondOutN A x).card : ℝ) - 4) ψ hstat hbell
  have hexp : ∑ x, μ x * (((secondOutN A x).card : ℝ) - 4) =
      (∑ x, μ x * ((secondOutN A x).card : ℝ)) - 4 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hstat.sum_one, one_mul]
  linarith

/-- **Theorem 9 (`ch_3_4_seymour_free` — Unconditional Seymour-Free Proof of `CH(3, 4)`):**
Every finite nonempty `3`-free `4`-out-regular digraph has at least `13` vertices (`13 ≤ |V|`),
proved purely by coupling `idea4_threefree_r4` (`E_μ[d^{++}] ≥ 4`) with `T1` (`E_μ[d^-] ≥ 4`)
and `exists_stationary_of_row_stochastic` — ZERO Seymour conjecture, ZERO finite case tables! -/
theorem ch_3_4_seymour_free [Nonempty V] (A : V → V → Prop) (h3f : IsKFree A 3)
    (hreg : ∀ x, (outN A x).card = 4) :
    13 ≤ Fintype.card V := by
  have hori := isOriented_of_isKFree_two (by omega) h3f
  let w : V → ℝ := fun _ => (1 : ℝ) / 4
  have hw : ∀ x, 0 ≤ w x := fun _ => by norm_num
  have hc : ∀ x, 1 ≤ outWeight A w x := fun x => by
    unfold outWeight; simp only [w, sum_const, nsmul_eq_mul]
    have h4 : (univ.filter (fun y => A x y)).card = 4 := hreg x
    rw [h4]; norm_num
  have hwalk_eq : wWalk A w = unifWalk A 4 := by
    funext x y
    unfold wWalk unifWalk outWeight
    split
    · simp only [w, sum_const, nsmul_eq_mul]
      have h4 : (univ.filter (fun y => A x y)).card = 4 := hreg x
      rw [h4]; norm_num
    · rfl
  obtain ⟨μ, hstat⟩ := exists_stationary_of_row_stochastic (wWalk A w)
    (wWalk_nonneg A hw zero_lt_one hc) (wWalk_row_sum A zero_lt_one hc)
  have hstat_u : IsStationary (unifWalk A 4) μ := hwalk_eq ▸ hstat
  -- 1. Idea 4 via 1-bit Bellman: E_μ[d^{++}] ≥ 4
  have hEdpp : (4 : ℝ) ≤ ∑ x, μ x * ((secondOutN A x).card : ℝ) :=
    (idea4_threefree_r4 A h3f hreg).2 μ hstat_u
  -- 2. Circulation–Entropy T1: E_μ[d^-] ≥ 4
  have hT1 := circulation_entropy_walk_step A w μ hw hc hstat 1 le_rfl
  have hEdm : (4 : ℝ) ≤ ∑ x, μ x * ((inN A x).card : ℝ) := by
    have heq : ∀ x, walkInWeight A 1 w x = ((inN A x).card : ℝ) / 4 := by
      intro x
      unfold walkInWeight inN
      have hf : univ.filter (fun u => WalkRel A 1 u x) = univ.filter (fun u => A u x) := by
        ext u; simp [walkRel_one_iff]
      rw [hf, sum_const, nsmul_eq_mul]; ring
    simp_rw [heq] at hT1
    have hmul : ∑ x, μ x * (((inN A x).card : ℝ) / 4) =
        (∑ x, μ x * ((inN A x).card : ℝ)) / 4 := by
      simp_rw [← mul_div_assoc, ← sum_div]
    rw [hmul] at hT1
    linarith
  -- 3. 3-free disjointness: {x} ⊔ outN A x ⊔ inN A x ⊔ secondOutN A x ⊆ univ!
  have hpt : ∀ x : V, (1 : ℝ) + 4 + ((inN A x).card : ℝ) + ((secondOutN A x).card : ℝ) ≤
      (Fintype.card V : ℝ) := by
    intro x
    have hx_o : x ∉ outN A x := fun h => hori.1 x (mem_filter.mp h).2
    have hx_i : x ∉ inN A x := fun h => hori.1 x (mem_filter.mp h).2
    have hx_s : x ∉ secondOutN A x := fun h => (mem_filter.mp h).2.1 rfl
    have h_oi : Disjoint (outN A x) (inN A x) := disjoint_left.mpr (fun y h1 h2 =>
      hori.2 x y (mem_filter.mp h1).2 (mem_filter.mp h2).2)
    have h_os : Disjoint (outN A x) (secondOutN A x) := disjoint_left.mpr (fun y h1 h2 =>
      (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2)
    have h_is : Disjoint (inN A x) (secondOutN A x) := disjoint_left.mpr (fun y h1 h2 => by
      obtain ⟨_, _, z, hxz, hzy⟩ := (mem_filter.mp h2).2
      exact h3f 3 (by omega) le_rfl x ⟨y, ⟨z, ⟨x, rfl, hxz⟩, hzy⟩, (mem_filter.mp h1).2⟩)
    have h1 : Disjoint ({x} : Finset V) (outN A x ∪ (inN A x ∪ secondOutN A x)) := by
      rw [disjoint_singleton_left, mem_union, mem_union]
      tauto
    have h2 : Disjoint (outN A x) (inN A x ∪ secondOutN A x) := disjoint_union_right.mpr ⟨h_oi, h_os⟩
    have hle : ({x} ∪ (outN A x ∪ (inN A x ∪ secondOutN A x))).card ≤ Fintype.card V :=
      card_le_univ _
    rw [card_union_of_disjoint h1, card_union_of_disjoint h2, card_union_of_disjoint h_is,
        card_singleton, hreg x] at hle
    have hnat : 1 + 4 + (inN A x).card + (secondOutN A x).card ≤ Fintype.card V := by omega
    have hcast : ((1 + 4 + (inN A x).card + (secondOutN A x).card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have havg : ∑ x, μ x * ((1 : ℝ) + 4 + ((inN A x).card : ℝ) + ((secondOutN A x).card : ℝ)) ≤
      (Fintype.card V : ℝ) := by
    calc
      ∑ x, μ x * ((1 : ℝ) + 4 + ((inN A x).card : ℝ) + ((secondOutN A x).card : ℝ))
          ≤ ∑ x, μ x * (Fintype.card V : ℝ) :=
            sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hstat.nonneg x))
      _ = (Fintype.card V : ℝ) := by rw [← sum_mul, hstat.sum_one, one_mul]
  have hexp : ∑ x, μ x * ((1 : ℝ) + 4 + ((inN A x).card : ℝ) + ((secondOutN A x).card : ℝ)) =
      5 + (∑ x, μ x * ((inN A x).card : ℝ)) + (∑ x, μ x * ((secondOutN A x).card : ℝ)) := by
    have h1 : ∀ x, μ x * ((1 : ℝ) + 4 + ((inN A x).card : ℝ) + ((secondOutN A x).card : ℝ)) =
        5 * μ x + μ x * ((inN A x).card : ℝ) + μ x * ((secondOutN A x).card : ℝ) := fun x => by ring
    simp_rw [h1]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hstat.sum_one, mul_one]
  have h13 : (13 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
  exact_mod_cast h13

/-! ## Section 8: Universal `3`-Free `r = 5` Second-Degree Lower Bound (`e_2 ≥ -1`) -/

/-- **Theorem 10 (`threefree_r5_second_deg_ge_four`):**
Every vertex in any finite `3`-free `5`-out-regular digraph satisfies `4 ≤ d^{++}(x)`
(i.e. `e_2(x) ≥ -1` universally), proved from the 8-line elementary lemma that no `5`-vertex
`3`-free oriented graph can have minimum out-degree `≥ 2`. -/
theorem threefree_r5_second_deg_ge_four (A : V → V → Prop) (h3f : IsKFree A 3)
    (hreg : ∀ x, (outN A x).card = 5) (x : V) :
    4 ≤ (secondOutN A x).card := by
  have hori := isOriented_of_isKFree_two (by omega) h3f
  let S := outN A x
  have hScard : S.card = 5 := hreg x
  -- Claim: ∃ u ∈ S with |outN A u ∩ S| ≤ 1!
  have hex_le1 : ∃ u ∈ S, (outN A u ∩ S).card ≤ 1 := by
    by_contra! hall
    -- Sum of in-degrees inside S equals sum of out-degrees inside S ≥ 5 * 2 = 10,
    -- so ∃ u ∈ S with |inN A u ∩ S| ≥ 2!
    have hsum_eq : ∑ u ∈ S, (inN A u ∩ S).card = ∑ u ∈ S, (outN A u ∩ S).card := by
      have hL : ∀ u, (inN A u ∩ S).card = ∑ v ∈ S, if A v u then 1 else 0 := by
        intro u; rw [← card_filter]; congr 1; ext v; simp [inN, and_comm]
      have hR : ∀ v, (outN A v ∩ S).card = ∑ u ∈ S, if A v u then 1 else 0 := by
        intro v; rw [← card_filter]; congr 1; ext u; simp [outN, and_comm]
      simp_rw [hL, hR]; exact sum_comm
    have hsum_ge : 10 ≤ ∑ u ∈ S, (inN A u ∩ S).card := by
      rw [hsum_eq]
      have hle : ∑ _u ∈ S, 2 ≤ ∑ u ∈ S, (outN A u ∩ S).card :=
        sum_le_sum (fun u hu => Nat.succ_le_of_lt (hall u hu))
      simp [hScard] at hle
      omega
    have hex_in2 : ∃ u ∈ S, 2 ≤ (inN A u ∩ S).card := by
      by_contra! hlt
      have hle : ∑ u ∈ S, (inN A u ∩ S).card ≤ ∑ _u ∈ S, 1 :=
        sum_le_sum (fun u hu => by have := hlt u hu; omega)
      simp [hScard] at hle
      omega
    obtain ⟨u, hu, hin2⟩ := hex_in2
    have hout2 : 2 ≤ (outN A u ∩ S).card := Nat.succ_le_of_lt (hall u hu)
    -- {u}, outN u ∩ S, inN u ∩ S are pairwise disjoint subsets of S (|S| = 5), so |outN u ∩ S| = 2!
    have h_oi : Disjoint (outN A u ∩ S) (inN A u ∩ S) := disjoint_left.mpr (fun y h1 h2 =>
      hori.2 u y (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2)
    have h_u : Disjoint ({u} : Finset V) ((outN A u ∩ S) ∪ (inN A u ∩ S)) := by
      rw [disjoint_singleton_left, mem_union]
      rintro (h1 | h2)
      · exact hori.1 u (mem_filter.mp (mem_inter.mp h1).1).2
      · exact hori.1 u (mem_filter.mp (mem_inter.mp h2).1).2
    have hsubS : ({u} ∪ ((outN A u ∩ S) ∪ (inN A u ∩ S))) ⊆ S :=
      union_subset (singleton_subset_iff.mpr hu) (union_subset inter_subset_right inter_subset_right)
    have hcard_eq : ({u} ∪ ((outN A u ∩ S) ∪ (inN A u ∩ S))).card =
        1 + ((outN A u ∩ S).card + (inN A u ∩ S).card) := by
      rw [card_union_of_disjoint h_u, card_union_of_disjoint h_oi, card_singleton]
    have hcard_le : 1 + ((outN A u ∩ S).card + (inN A u ∩ S).card) ≤ 5 := by
      rw [← hcard_eq, ← hScard]; exact card_le_card hsubS
    have hS_eq : S = {u} ∪ ((outN A u ∩ S) ∪ (inN A u ∩ S)) :=
      (eq_of_subset_of_card_le hsubS (by rw [hcard_eq, hScard]; omega)).symm
    have hout_eq2 : (outN A u ∩ S).card = 2 := by omega
    -- Pick any a ∈ outN u ∩ S! Its out-neighbors in S must lie inside (outN u ∩ S) \ {a} (size 1 < 2)!
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (outN A u ∩ S).card)
    have haS : a ∈ S := (mem_inter.mp ha).2
    have hua : A u a := (mem_filter.mp (mem_inter.mp ha).1).2
    have ha_sub : outN A a ∩ S ⊆ (outN A u ∩ S).erase a := by
      intro w hw
      have haw : A a w := (mem_filter.mp (mem_inter.mp hw).1).2
      have hwS : w ∈ S := (mem_inter.mp hw).2
      have hne_aw : w ≠ a := fun h => by rw [h] at haw; exact hori.1 a haw
      rw [mem_erase]
      refine ⟨hne_aw, ?_⟩
      rw [hS_eq, mem_union, mem_union, mem_singleton] at hwS
      rcases hwS with hwu_eq | h1 | h2
      · rw [hwu_eq] at haw; exact absurd haw (hori.2 u a hua)
      · exact h1
      · have hwu : A w u := (mem_filter.mp (mem_inter.mp h2).1).2
        exact absurd (⟨w, ⟨a, ⟨u, rfl, hua⟩, haw⟩, hwu⟩ : WalkRel A 3 u u)
          (h3f 3 (by omega) le_rfl u)
    have hle1 : (outN A a ∩ S).card ≤ 1 := by
      have := card_le_card ha_sub
      rw [card_erase_of_mem ha, hout_eq2] at this
      exact this
    have hge2 := hall a haS
    omega
  obtain ⟨u, hu, hle1⟩ := hex_le1
  have hsplit : (outN A u ∩ S).card + (outN A u \ S).card = 5 := by
    rw [card_inter_add_card_sdiff, hreg u]
  have hsub : outN A u \ S ⊆ secondOutN A x := by
    intro z hz
    obtain ⟨huz, hzn⟩ := mem_sdiff.mp hz
    exact mem_filter.mpr ⟨mem_univ z,
      by rintro rfl; exact hori.2 x u (mem_filter.mp hu).2 (mem_filter.mp huz).2,
      fun h => hzn (mem_filter.mpr ⟨mem_univ z, h⟩),
      u, (mem_filter.mp hu).2, (mem_filter.mp huz).2⟩
  have hle := card_le_card hsub
  omega

end
end LeanCH.Breakthroughs20261207.GlobalCirculationBounds

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.exists_stationary_of_row_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.exists_stationary_of_row_stochastic

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.chiSq_walk_ball_quadratic_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.chiSq_walk_ball_quadratic_step

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.shortcut_free_all_q_CH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.shortcut_free_all_q_CH

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.all_k_shortcut_free_inreg_sd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.all_k_shortcut_free_inreg_sd

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.ball_in_weight_ge_k_implies_all_q_CH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.ball_in_weight_ge_k_implies_all_q_CH

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.I_loc_idea4_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.I_loc_idea4_identity

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.idea4_oriented_r3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.idea4_oriented_r3

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.idea4_threefree_r4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.idea4_threefree_r4

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.ch_3_4_seymour_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.ch_3_4_seymour_free

/-- info: 'LeanCH.Breakthroughs20261207.GlobalCirculationBounds.threefree_r5_second_deg_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.GlobalCirculationBounds.threefree_r5_second_deg_ge_four
