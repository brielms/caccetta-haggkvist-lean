import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Universal Second-In Bounds, Transitive-Triangle Leakage, and Tournament Domination Laws

Self-contained, zero-table, scale-invariant global theorems (strictly standard axioms):

1. **Universal Slack-Sharpened Circulation–Entropy `T1` (`t1_slack_surplus_bound`)**:
   For every finite digraph `A`, every `w ≥ 0` with `c x := (Aw)_x ≥ 1`, and every stationary
   distribution `μ` of the `w`-weighted walk `P x y = A_{xy} w_y / c x`:
     `1 + ∑ x, ((c x - 1) / c x) * w x * (A μ)_x ≤ μ^T A^T w`.
2. **Exact `P + P²` Transitive-Triangle Leakage Law & `w ≥ 1` `UC_2` Closure
   (`p_plus_p2_shortcut_bound`, `uc2_cum_with_leakage_defect`, `uc2_cum_of_w_ge_one`,
   `unweighted_oriented_uc2_cum`)**:
   For every finite oriented graph `A` (with arbitrary transitive triangles!), every `w ≥ 0`
   with `Aw ≥ 1`, and stationary `μ`:
   - Pointwise shortcut density: `A x z → P x z + P² x z ≤ w z * (1 + (1 - w z) / c x)`.
   - Exact cumulative defect inequality:
     `2 ≤ μ^T (A + B)^T w + ∑ x, ∑ z ∈ outN A x, ((max (1 - w z) 0) / c x) * (μ z * w x)`.
   - Immediate unconditional closure: whenever `∀ z, 1 ≤ w z` (in particular for EVERY
     sinkless unweighted oriented graph `w ≡ 1`!), `2 ≤ μ^T (A + B)^T w`.
3. **Self-Contained 3-Line `UC_2 ⟹ CH(3, ∀r)` Reduction (`uc2_cum_implies_CH3`)**:
   On every finite nonempty `3`-free oriented graph, `2 * ρ ≤ μ^T (A + B)^T w` implies
   `3 * ρ < 1` (and for `d^+ ≥ r`, `3 * r < |V|`).
4. **Universal `Δ^+(A) ≤ 2` Pointwise Weighted `Idea 4` (`delta_out_le_two_pointwise_idea4`)**:
   For every finite oriented graph `A` with `∀ x, d^+(x) ≤ 2` (arbitrary transitive triangles!)
   and every `w ≥ 0` with `Aw ≥ 1`, `1 ≤ (B w)_x` holds pointwise at EVERY vertex `x`.
5. **Universal `Δ^-(A) ≤ 2` Stationarity Domination (`delta_in_le_two_self_le_second_in`)**:
   For every finite oriented graph `A` with `∀ z, d^-(z) ≤ 2` (arbitrary transitive triangles!)
   and every unit circulation `(f, μ)`, `μ z ≤ (B^T μ)_z` holds pointwise at EVERY vertex `z`.
6. **Exact Tournament Domination Laws (`tournament_second_in_eq_nondominated`,
   `tournament_pointwise_domination_law`, `tournament_exact_equalizer_uc2_and_cum`,
   `tournament_proportional_stationary_uc2_cum`, `tournament_in_dominates_D`,
   `tournament_super_cut_flow`)**:
   For every finite tournament `T = (V, A)` and every `w ≥ 0` with `Aw ≥ 1`:
   - `N^{--}(z) = U_z := N^+(z) \ D_z`, where `D_z = {x ∈ N^+(z) : N^+(x) ⊆ N^+(z)}`.
   - **Pointwise Domination Law**: `w(D_z) ≤ 2 * ((Aw)_z - 1)`, equivalently
     `2 ≤ (B^T w)_z + (Aw)_z` pointwise at EVERY `z` (strictly `>` whenever `w(D_z) > 0`).
   - **Exact Equalizer Closure (`Aw = 1`)**: `w(D_z) = 0` and `(B^T w)_z = 1` everywhere, so
     `μ^T B^T w = 1` for EVERY `μ ∈ Δ(V)` and `2 ≤ μ^T (A + B)^T w` for stationary `μ`.
   - **Zero-KL Proportional Closure (`μ ∝ w`)**: whenever `μ z = w z / W`, `2 ≤ μ^T (A + B)^T w`
     holds for arbitrary slack `Aw ≥ 1`.
   - **Complete In-Domination & Super-Strong Cut-Flow**: every `s ∈ N^-(z)` dominates
     `{z} ∪ D_z`, yielding `μ_z * (w(D_z) / c_z) ≤ μ(D_z) * (B^T w)_z` and
     `μ_z * w(D_z) * (1 + w_z / c_z) ≤ w_z * μ(D_z) * (B^T w)_z`.
-/

namespace LeanCH.Breakthroughs20261207.UniversalSecondIn

open scoped BigOperators
open Finset Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-! ## Section 1: Core Digraph, Weight, and Markov Walk Definitions -/

/-- Oriented graph: loopless and asymmetric. -/
def IsOriented (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y → ¬ A y x)

/-- Tournament: oriented and complete (`x ≠ y → A x y ∨ A y x`). -/
def IsTournament (A : V → V → Prop) : Prop :=
  IsOriented A ∧ ∀ x y, x ≠ y → A x y ∨ A y x

/-- `3`-free oriented graph: oriented and no directed 3-cycle `x → y → z → x`. -/
def IsThreeFree (A : V → V → Prop) : Prop :=
  IsOriented A ∧ ∀ x y z, A x y → A y z → ¬ A z x

/-- Strict second out-neighborhood relation `z ∈ N^{++}(x)` (equivalently `x ∈ N^{--}(z)`). -/
def Second (A : V → V → Prop) (x z : V) : Prop :=
  x ≠ z ∧ ¬ A x z ∧ ∃ y, A x y ∧ A y z

/-- Out-neighborhood finset `N^+(x)`. -/
def outN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => A x y)

/-- In-neighborhood finset `N^-(z)`. -/
def inN (A : V → V → Prop) (z : V) : Finset V :=
  univ.filter (fun x => A x z)

/-- Dominated out-neighborhood `D_z = {x ∈ N^+(z) : N^+(x) ⊆ N^+(z)}`. -/
def domOutN (A : V → V → Prop) (z : V) : Finset V :=
  univ.filter (fun x => A z x ∧ ∀ y, A x y → A z y)

/-- Out-neighborhood weight `(Aw)_x`. -/
def outWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ outN A x, w y

/-- In-neighborhood weight `(A^T w)_z`. -/
def inWeight (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ inN A z, w x

/-- Second out-neighborhood weight `(B w)_x`. -/
def secondOutWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => Second A x z), w z

/-- Second in-neighborhood weight `(B^T w)_z`. -/
def secondInWeight (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ univ.filter (fun x => Second A x z), w x

/-- Dominated out-neighborhood weight `w(D_z)`. -/
def domOutWeight (A : V → V → Prop) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ domOutN A z, w x

/-- The `w`-weighted random walk transition matrix `P x y = A_{xy} w_y / (Aw)_x`. -/
def wWalk (A : V → V → Prop) (w : V → ℝ) (x y : V) : ℝ :=
  if A x y then w y / outWeight A w x else 0

/-- Stationary probability distribution for a transition matrix `P`. -/
structure IsStationary (P : V → V → ℝ) (μ : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1
  balance : ∀ y, ∑ x, μ x * P x y = μ y

/-- Unit circulation `f` supported on `A` with vertex marginal `μ`. -/
structure UnitCirculation (A : V → V → Prop) (f : V → V → ℝ) (μ : V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ f x y
  supp : ∀ x y, f x y ≠ 0 → A x y
  out_eq : ∀ x, ∑ y, f x y = μ x
  in_eq : ∀ y, ∑ x, f x y = μ y
  sum_one : ∑ x, μ x = 1

/-! ## Section 2: Elementary Helpers & Circulation–Entropy Core -/

private lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by simp [hp]

private lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by simp [hp]

private lemma wWalk_nonneg (A : V → V → Prop) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {ρ : ℝ} (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x) (x y : V) :
    0 ≤ wWalk A w x y := by
  unfold wWalk
  split
  · exact div_nonneg (hw y) (lt_of_lt_of_le hρ (hc x)).le
  · exact le_rfl

private lemma wWalk_row_sum (A : V → V → Prop) {w : V → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hc : ∀ x, ρ ≤ outWeight A w x) (x : V) :
    ∑ y, wWalk A w x y = 1 := by
  have hcx : 0 < outWeight A w x := lt_of_lt_of_le hρ (hc x)
  unfold wWalk
  rw [← sum_filter]
  change (∑ y ∈ outN A x, w y / outWeight A w x) = 1
  rw [← sum_div]
  exact div_self hcx.ne'

private lemma stationary_supp_w_pos {A : V → V → Prop} {w μ : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hstat : IsStationary (wWalk A w) μ) {y : V} (hμy : 0 < μ y) :
    0 < w y := by
  by_contra! hle
  have hwy0 : w y = 0 := le_antisymm hle (hw y)
  have hbal := hstat.balance y
  have hzero : ∑ x, μ x * wWalk A w x y = 0 :=
    sum_eq_zero (fun x _ => by unfold wWalk; simp [hwy0])
  linarith

/-- Elementary telescoping circulation–entropy core (`1 + t ≤ exp t`). -/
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

/-! ## Section 3: Universal Slack-Sharpened Circulation–Entropy `T1` -/

/-- **Theorem 1 (`t1_slack_surplus_bound`)**:
For EVERY finite digraph `A`, EVERY `w ≥ 0` with `c x := (Aw)_x ≥ 1`, and EVERY stationary
distribution `μ` of `wWalk A w`:
  `1 + ∑ x, ((outWeight A w x - 1) / outWeight A w x) * w x * outWeight A μ x ≤ ∑ y, μ y * inWeight A w y`. -/
theorem t1_slack_surplus_bound (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    1 + ∑ x, ((outWeight A w x - 1) / outWeight A w x) * w x * outWeight A μ x ≤
      ∑ y, μ y * inWeight A w y := by
  let F : V → V → ℝ := fun x y => μ x * wWalk A w x y
  have hPnn := wWalk_nonneg A hw zero_lt_one hc
  have hProw := wWalk_row_sum A zero_lt_one hc
  have hFnn : ∀ x y, 0 ≤ F x y := fun x y => mul_nonneg (hstat.nonneg x) (hPnn x y)
  have hrow : ∀ x, ∑ y, F x y = μ x := fun x => by
    dsimp only [F]; rw [← mul_sum, hProw x, mul_one]
  have hcol : ∀ y, ∑ x, F x y = μ y := hstat.balance
  have hpos : ∀ x y, 0 < F x y → 0 < μ x ∧ 0 < μ y ∧ 0 < w x ∧ 0 < w y := by
    intro x y hF
    have hμx : 0 < μ x := by
      by_contra! hle
      have h0 : μ x = 0 := le_antisymm hle (hstat.nonneg x)
      simp [F, h0] at hF
    have hμy : 0 < μ y := by
      have hle : F x y ≤ ∑ u, F u y := single_le_sum (fun u _ => hFnn u y) (mem_univ x)
      rw [hcol y] at hle; linarith
    exact ⟨hμx, hμy, stationary_supp_w_pos hw hstat hμx, stationary_supp_w_pos hw hstat hμy⟩
  have hcore := circulation_entropy_core F μ w hFnn hrow hcol hstat.sum_one hpos
  have hpt : ∀ x y : V,
      (if 0 < F x y then F x y * ((μ y * w x) / (μ x * w y)) else 0) ≤
        if A x y then (1 / outWeight A w x) * (μ y * w x) else 0 := by
    intro x y
    have hcx : 0 < outWeight A w x := lt_of_lt_of_le zero_lt_one (hc x)
    by_cases hF : 0 < F x y
    · rw [ite_eq_left hF]
      obtain ⟨hμx, hμy, hwx, hwy⟩ := hpos x y hF
      have hA : A x y := by
        by_contra hnot
        have : wWalk A w x y = 0 := ite_eq_right hnot
        simp [F, this] at hF
      rw [ite_eq_left hA]
      have hsim : F x y * ((μ y * w x) / (μ x * w y)) =
          (1 / outWeight A w x) * (μ y * w x) := by
        simp only [F, wWalk, ite_eq_left hA]
        field_simp [hμx.ne', hwy.ne', hcx.ne']
      linarith
    · rw [ite_eq_right hF]
      split
      · exact mul_nonneg (div_nonneg zero_le_one hcx.le) (mul_nonneg (hstat.nonneg y) (hw x))
      · exact le_rfl
  have hle1 : 1 ≤ ∑ x, ∑ y, if A x y then (1 / outWeight A w x) * (μ y * w x) else 0 :=
    le_trans hcore (sum_le_sum (fun x _ => sum_le_sum (fun y _ => hpt x y)))
  have hsplit :
      (∑ x, ∑ y, if A x y then (1 / outWeight A w x) * (μ y * w x) else 0) +
        (∑ x, ((outWeight A w x - 1) / outWeight A w x) * w x * outWeight A μ x) =
      ∑ y, μ y * inWeight A w y := by
    have hterm2 :
        ∑ x, ((outWeight A w x - 1) / outWeight A w x) * w x * outWeight A μ x =
          ∑ x, ∑ y, if A x y then ((outWeight A w x - 1) / outWeight A w x) * (μ y * w x) else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      unfold outWeight outN
      rw [mul_sum, ← sum_filter]
      refine sum_congr rfl (fun y _ => ?_)
      ring
    rw [hterm2, ← sum_add_distrib]
    have hcomb : ∀ x : V,
        (∑ y, if A x y then (1 / outWeight A w x) * (μ y * w x) else 0) +
          (∑ y, if A x y then ((outWeight A w x - 1) / outWeight A w x) * (μ y * w x) else 0) =
        ∑ y, if A x y then μ y * w x else 0 := by
      intro x
      have hcx : outWeight A w x ≠ 0 := (lt_of_lt_of_le zero_lt_one (hc x)).ne'
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun y _ => ?_)
      split
      · field_simp [hcx]; ring
      · simp
    simp_rw [hcomb]
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    unfold inWeight inN
    rw [mul_sum, ← sum_filter]
  linarith

/-- Immediate unweighted / `T1` corollary: `1 ≤ μ^T A^T w`. -/
theorem t1_weighted_circulation_entropy (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    1 ≤ ∑ y, μ y * inWeight A w y := by
  have h := t1_slack_surplus_bound A w μ hw hc hstat
  have hnn : 0 ≤ ∑ x, ((outWeight A w x - 1) / outWeight A w x) * w x * outWeight A μ x := by
    refine sum_nonneg (fun x _ => ?_)
    have hcx : 0 < outWeight A w x := lt_of_lt_of_le zero_lt_one (hc x)
    have h1 : 0 ≤ (outWeight A w x - 1) / outWeight A w x :=
      div_nonneg (sub_nonneg.mpr (hc x)) hcx.le
    have h2 : 0 ≤ outWeight A μ x := sum_nonneg (fun y _ => hstat.nonneg y)
    exact mul_nonneg (mul_nonneg h1 (hw x)) h2
  linarith

/-! ## Section 4: Exact `P + P²` Transitive-Triangle Leakage Law & `w ≥ 1` `UC_2` Closure -/

/-- Two-step transition probability `P²(x, z) = ∑ y, P(x, y) * P(y, z)`. -/
def wWalkSq (A : V → V → Prop) (w : V → ℝ) (x z : V) : ℝ :=
  ∑ y, wWalk A w x y * wWalk A w y z

private lemma wWalkSq_nonneg (A : V → V → Prop) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, 1 ≤ outWeight A w x) (x z : V) : 0 ≤ wWalkSq A w x z :=
  sum_nonneg (fun y _ => mul_nonneg (wWalk_nonneg A hw zero_lt_one hc x y)
    (wWalk_nonneg A hw zero_lt_one hc y z))

private lemma wWalkSq_row_sum (A : V → V → Prop) {w : V → ℝ}
    (hc : ∀ x, 1 ≤ outWeight A w x) (x : V) : ∑ z, wWalkSq A w x z = 1 := by
  unfold wWalkSq
  rw [sum_comm]
  have h1 : ∑ y, ∑ z, wWalk A w x y * wWalk A w y z = ∑ y, wWalk A w x y :=
    sum_congr rfl (fun y _ => by rw [← mul_sum, wWalk_row_sum A zero_lt_one hc y, mul_one])
  rw [h1, wWalk_row_sum A zero_lt_one hc x]

private lemma wWalkSq_balance (A : V → V → Prop) {w μ : V → ℝ}
    (hstat : IsStationary (wWalk A w) μ) (z : V) :
    ∑ x, μ x * wWalkSq A w x z = μ z := by
  unfold wWalkSq
  calc
    ∑ x, μ x * ∑ y, wWalk A w x y * wWalk A w y z
        = ∑ x, ∑ y, (μ x * wWalk A w x y) * wWalk A w y z :=
          sum_congr rfl (fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun y _ => by ring))
    _ = ∑ y, ∑ x, (μ x * wWalk A w x y) * wWalk A w y z := sum_comm
    _ = ∑ y, (∑ x, μ x * wWalk A w x y) * wWalk A w y z :=
          sum_congr rfl (fun y _ => (sum_mul _ _ _).symm)
    _ = ∑ y, μ y * wWalk A w y z :=
          sum_congr rfl (fun y _ => by rw [hstat.balance y])
    _ = μ z := hstat.balance z

private lemma wWalkSq_le_w (A : V → V → Prop) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, 1 ≤ outWeight A w x) (x z : V) :
    wWalkSq A w x z ≤ w z := by
  unfold wWalkSq
  have hpt : ∀ y : V, wWalk A w x y * wWalk A w y z ≤ wWalk A w x y * w z := by
    intro y
    refine mul_le_mul_of_nonneg_left ?_ (wWalk_nonneg A hw zero_lt_one hc x y)
    unfold wWalk
    split
    · exact div_le_self (hw z) (hc y)
    · exact hw z
  calc
    ∑ y, wWalk A w x y * wWalk A w y z
        ≤ ∑ y, wWalk A w x y * w z := sum_le_sum (fun y _ => hpt y)
    _ = (∑ y, wWalk A w x y) * w z := (sum_mul _ _ _).symm
    _ = w z := by rw [wWalk_row_sum A zero_lt_one hc x, one_mul]

/-- **Lemma (`p_plus_p2_shortcut_bound`)**:
On EVERY finite oriented graph `A` with `w ≥ 0` and `Aw ≥ 1`, whenever `A x z`,
  `P x z + P² x z ≤ w z * (1 + (1 - w z) / outWeight A w x)`. -/
theorem p_plus_p2_shortcut_bound (A : V → V → Prop) (hori : IsOriented A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    {x z : V} (hxz : A x z) :
    wWalk A w x z + wWalkSq A w x z ≤ w z * (1 + (1 - w z) / outWeight A w x) := by
  have hcx : 0 < outWeight A w x := lt_of_lt_of_le zero_lt_one (hc x)
  have hP2_le : wWalkSq A w x z ≤ ((outWeight A w x - w z) / outWeight A w x) * w z := by
    unfold wWalkSq
    have hpt : ∀ y : V,
        wWalk A w x y * wWalk A w y z ≤
          if A x y ∧ y ≠ z then (w y / outWeight A w x) * w z else 0 := by
      intro y
      by_cases hxy : A x y
      · by_cases hyz : A y z
        · have hne : y ≠ z := fun h => hori.1 z (h ▸ hyz)
          rw [ite_eq_left ⟨hxy, hne⟩]
          unfold wWalk
          rw [ite_eq_left hxy, ite_eq_left hyz]
          have h1 : 0 ≤ w y / outWeight A w x := div_nonneg (hw y) hcx.le
          exact mul_le_mul_of_nonneg_left (div_le_self (hw z) (hc y)) h1
        · have h0 : wWalk A w y z = 0 := ite_eq_right hyz
          rw [h0, mul_zero]
          split
          · exact mul_nonneg (div_nonneg (hw y) hcx.le) (hw z)
          · exact le_rfl
      · have h0 : wWalk A w x y = 0 := ite_eq_right hxy
        rw [h0, zero_mul]
        split
        · exact mul_nonneg (div_nonneg (hw y) hcx.le) (hw z)
        · exact le_rfl
    have hsum_le :
        ∑ y, wWalk A w x y * wWalk A w y z ≤
          ∑ y, if A x y ∧ y ≠ z then (w y / outWeight A w x) * w z else 0 :=
      sum_le_sum (fun y _ => hpt y)
    have hsub_eq :
        (∑ y, if A x y ∧ y ≠ z then (w y / outWeight A w x) * w z else 0) =
          ((outWeight A w x - w z) / outWeight A w x) * w z := by
      have hfilt : univ.filter (fun y => A x y ∧ y ≠ z) = (outN A x).erase z := by
        ext y; simp [outN, and_comm]
      rw [← sum_filter, hfilt]
      have hsum_er : ∑ y ∈ (outN A x).erase z, w y = outWeight A w x - w z := by
        have hmem : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        have hadd := add_sum_erase (outN A x) w hmem
        unfold outWeight
        linarith
      calc
        ∑ y ∈ (outN A x).erase z, (w y / outWeight A w x) * w z
            = (∑ y ∈ (outN A x).erase z, w y) / outWeight A w x * w z := by
              rw [← sum_mul, ← sum_div]
        _ = ((outWeight A w x - w z) / outWeight A w x) * w z := by rw [hsum_er]
    linarith
  have hP1 : wWalk A w x z = w z / outWeight A w x := ite_eq_left hxz
  have halg : w z / outWeight A w x + ((outWeight A w x - w z) / outWeight A w x) * w z =
      w z * (1 + (1 - w z) / outWeight A w x) := by
    field_simp [hcx.ne']; ring
  linarith

/-- **Theorem 2 (`uc2_cum_with_leakage_defect`)**:
Exact universal `UC_2` inequality with transitive-triangle leakage defect:
For EVERY finite oriented graph `A` (with arbitrary transitive triangles!), EVERY `w ≥ 0`
with `Aw ≥ 1`, and EVERY stationary `μ` of `wWalk A w`:
  `2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) + ∑ x, ∑ z ∈ outN A x, (max (1 - w z) 0 / outWeight A w x) * (μ z * w x)`. -/
theorem uc2_cum_with_leakage_defect (A : V → V → Prop) (hori : IsOriented A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    2 ≤ (∑ z, μ z * (inWeight A w z + secondInWeight A w z)) +
        ∑ x, ∑ z ∈ outN A x, (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) := by
  let F : V → V → ℝ := fun x z => μ x * ((wWalk A w x z + wWalkSq A w x z) / 2)
  have hPnn := wWalk_nonneg A hw zero_lt_one hc
  have hP2nn := wWalkSq_nonneg A hw hc
  have hFnn : ∀ x z, 0 ≤ F x z := fun x z =>
    mul_nonneg (hstat.nonneg x) (div_nonneg (add_nonneg (hPnn x z) (hP2nn x z)) zero_le_two)
  have hrow : ∀ x, ∑ z, F x z = μ x := fun x => by
    dsimp only [F]
    rw [← mul_sum, ← sum_div, sum_add_distrib, wWalk_row_sum A zero_lt_one hc x,
      wWalkSq_row_sum A hc x]
    norm_num
  have hcol : ∀ z, ∑ x, F x z = μ z := fun z => by
    dsimp only [F]
    have hsplit : ∑ x, μ x * ((wWalk A w x z + wWalkSq A w x z) / 2) =
        ((∑ x, μ x * wWalk A w x z) + (∑ x, μ x * wWalkSq A w x z)) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl (fun x _ => by ring)
    rw [hsplit, hstat.balance z, wWalkSq_balance A hstat z]
    ring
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
      2 * (if 0 < F x z then F x z * ((μ z * w x) / (μ x * w z)) else 0) ≤
        (if A x z then μ z * w x + (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) else 0) +
        (if Second A x z then μ z * w x else 0) := by
    intro x z
    have hcx : 0 < outWeight A w x := lt_of_lt_of_le zero_lt_one (hc x)
    have hnn_term : 0 ≤ (if A x z then μ z * w x + (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) else 0) := by
      split
      · have hm : 0 ≤ max (1 - w z) 0 := le_max_right _ _
        have hmw : 0 ≤ μ z * w x := mul_nonneg (hstat.nonneg z) (hw x)
        exact add_nonneg hmw (mul_nonneg (div_nonneg hm hcx.le) hmw)
      · exact le_rfl
    have hnn_sec : 0 ≤ (if Second A x z then μ z * w x else 0) := by
      split
      · exact mul_nonneg (hstat.nonneg z) (hw x)
      · exact le_rfl
    by_cases hF : 0 < F x z
    · rw [ite_eq_left hF]
      obtain ⟨hμx, hμz, hwx, hwy⟩ := hpos x z hF
      have hsim : 2 * (F x z * ((μ z * w x) / (μ x * w z))) =
          ((wWalk A w x z + wWalkSq A w x z) / w z) * (μ z * w x) := by
        simp only [F]; field_simp [hμx.ne', hwy.ne']
      rw [hsim]
      by_cases hA : A x z
      · have hnotSec : ¬ Second A x z := fun hs => hs.2.1 hA
        rw [ite_eq_left hA, ite_eq_right hnotSec, add_zero]
        have hbd := p_plus_p2_shortcut_bound A hori w hw hc hA
        have hdiv : (wWalk A w x z + wWalkSq A w x z) / w z ≤
            1 + max (1 - w z) 0 / outWeight A w x := by
          rw [div_le_iff₀ hwy]
          have hmax : (1 - w z) / outWeight A w x ≤ max (1 - w z) 0 / outWeight A w x :=
            div_le_div_of_nonneg_right (le_max_left _ _) hcx.le
          have h1 : w z * (1 + (1 - w z) / outWeight A w x) ≤
              w z * (1 + max (1 - w z) 0 / outWeight A w x) :=
            mul_le_mul_of_nonneg_left (by linarith) hwy.le
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hμz.le hwx.le)
        linarith
      · have hP0 : wWalk A w x z = 0 := ite_eq_right hA
        have hP2_pos : 0 < wWalkSq A w x z := by
          by_contra! hle
          have h0 : wWalkSq A w x z = 0 := le_antisymm hle (hP2nn x z)
          simp [F, hP0, h0] at hF
        -- Extract intermediate vertex y with A x y and A y z
        have hex : ∃ y, A x y ∧ A y z := by
          by_contra! hall
          have h0 : wWalkSq A w x z = 0 := sum_eq_zero (fun y _ => by
            by_cases hxy : A x y
            · have hyz : ¬ A y z := hall y hxy
              simp [wWalk, hyz]
            · simp [wWalk, hxy])
          linarith
        obtain ⟨y, hxy, hyz⟩ := hex
        have hne : x ≠ z := by
          rintro rfl; exact hori.2 x y hxy hyz
        have hSec : Second A x z := ⟨hne, hA, y, hxy, hyz⟩
        rw [ite_eq_right hA, ite_eq_left hSec, zero_add, hP0, zero_add]
        have hdiv : wWalkSq A w x z / w z ≤ 1 := (div_le_one hwy).mpr (wWalkSq_le_w A hw hc x z)
        nlinarith [mul_nonneg hμz.le hwx.le]
    · rw [ite_eq_right hF, mul_zero]
      exact add_nonneg hnn_term hnn_sec
  have h2le : 2 ≤
      ∑ x, ∑ z,
        ((if A x z then μ z * w x + (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) else 0) +
         (if Second A x z then μ z * w x else 0)) := by
    have hmul2 : 2 ≤ ∑ x, ∑ z, 2 * (if 0 < F x z then F x z * ((μ z * w x) / (μ x * w z)) else 0) := by
      have : (∑ x, ∑ z, 2 * (if 0 < F x z then F x z * ((μ z * w x) / (μ x * w z)) else 0)) =
          2 * ∑ x, ∑ z, (if 0 < F x z then F x z * ((μ z * w x) / (μ x * w z)) else 0) := by
        simp_rw [← mul_sum]
      linarith
    exact le_trans hmul2 (sum_le_sum (fun x _ => sum_le_sum (fun z _ => hpt x z)))
  have hrhs :
      (∑ x, ∑ z,
        ((if A x z then μ z * w x + (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) else 0) +
         (if Second A x z then μ z * w x else 0))) =
      (∑ z, μ z * (inWeight A w z + secondInWeight A w z)) +
        ∑ x, ∑ z ∈ outN A x, (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) := by
    have hsplit :
        ∀ x : V,
          ∑ z, ((if A x z then μ z * w x + (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) else 0) +
                (if Second A x z then μ z * w x else 0)) =
          (∑ z, if A x z then μ z * w x else 0) +
          (∑ z, if Second A x z then μ z * w x else 0) +
          (∑ z ∈ outN A x, (max (1 - w z) 0 / outWeight A w x) * (μ z * w x)) := by
      intro x
      rw [sum_add_distrib]
      have hA_split :
          ∑ z, (if A x z then μ z * w x + (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) else 0) =
            (∑ z, if A x z then μ z * w x else 0) +
            (∑ z ∈ outN A x, (max (1 - w z) 0 / outWeight A w x) * (μ z * w x)) := by
        unfold outN
        rw [sum_filter, ← sum_add_distrib]
        exact sum_congr rfl (fun z _ => by split <;> ring)
      rw [hA_split]; ring
    simp_rw [hsplit, sum_add_distrib]
    have h1 : (∑ x, ∑ z, if A x z then μ z * w x else 0) = ∑ z, μ z * inWeight A w z := by
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      unfold inWeight inN; rw [mul_sum, ← sum_filter]
    have h2 : (∑ x, ∑ z, if Second A x z then μ z * w x else 0) = ∑ z, μ z * secondInWeight A w z := by
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      unfold secondInWeight; rw [mul_sum, ← sum_filter]
    rw [h1, h2]
    have h3 : (∑ z, μ z * inWeight A w z) + (∑ z, μ z * secondInWeight A w z) =
        ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
    rw [h3]
  linarith

/-- **Corollary (`uc2_cum_of_w_ge_one`)**:
For EVERY finite oriented graph `A` (arbitrary transitive triangles!) and EVERY `w` with
`∀ z, 1 ≤ w z` and `Aw ≥ 1`, stationary `μ` satisfies `2 ≤ μ^T (A + B)^T w`. -/
theorem uc2_cum_of_w_ge_one (A : V → V → Prop) (hori : IsOriented A)
    (w μ : V → ℝ) (hw1 : ∀ z, 1 ≤ w z) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
  have hw : ∀ x, 0 ≤ w x := fun x => le_trans zero_le_one (hw1 x)
  have h := uc2_cum_with_leakage_defect A hori w μ hw hc hstat
  have hdef : ∑ x, ∑ z ∈ outN A x, (max (1 - w z) 0 / outWeight A w x) * (μ z * w x) = 0 := by
    refine sum_eq_zero (fun x _ => sum_eq_zero (fun z _ => ?_))
    have hmax0 : max (1 - w z) 0 = 0 := max_eq_right (by linarith [hw1 z])
    simp [hmax0]
  linarith

/-- **Corollary (`unweighted_oriented_uc2_cum`)**:
For EVERY finite sinkless oriented graph `A` (arbitrary transitive triangles, arbitrary
out-degrees `d^+(x) ≥ 1`), the simple random walk stationary distribution `μ` satisfies
  `2 ≤ E_μ[d^- + d^{--}]`. -/
theorem unweighted_oriented_uc2_cum (A : V → V → Prop) (hori : IsOriented A)
    (hsink : ∀ x, 1 ≤ (outN A x).card) (μ : V → ℝ)
    (hstat : IsStationary (wWalk A (fun _ => 1)) μ) :
    2 ≤ ∑ z, μ z * (((inN A z).card : ℝ) + ((univ.filter (fun x => Second A x z)).card : ℝ)) := by
  have hc : ∀ x, 1 ≤ outWeight A (fun _ => 1) x := fun x => by
    unfold outWeight; simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hsink x
  have h := uc2_cum_of_w_ge_one A hori (fun _ => 1) μ (fun _ => le_rfl) hc hstat
  simpa [inWeight, secondInWeight] using h

/-! ## Section 5: Self-Contained `UC_2 ⟹ CH(3, ∀r)` Reduction -/

/-- **Theorem 3 (`uc2_cum_implies_CH3`)**:
If a finite nonempty `3`-free oriented graph satisfies `2 * ρ ≤ μ^T (A + B)^T w` for a
stationary distribution `μ` of `wWalk A w` (with `w ∈ Δ(V)` and `Aw ≥ ρ 1`, `ρ > 0`),
then `3 * ρ < 1` (and for uniform weights with `d^+(x) ≥ r`, `3 * r < |V|`). -/
theorem uc2_cum_implies_CH3 [Nonempty V] (A : V → V → Prop) (h3f : IsThreeFree A)
    (w μ : V → ℝ) (ρ : ℝ) (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (hc : ∀ x, ρ ≤ outWeight A w x) (hstat : IsStationary (wWalk A w) μ)
    (huc2 : 2 * ρ ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)) :
    3 * ρ < 1 := by
  have hdisj : ∀ z : V, w z + inWeight A w z + secondInWeight A w z + outWeight A w z ≤ 1 := by
    intro z
    have hpt : ∀ x : V,
        (if x = z then w x else 0) + (if A x z then w x else 0) +
        (if Second A x z then w x else 0) + (if A z x then w x else 0) ≤ w x := by
      intro x
      by_cases hxz_eq : x = z
      · subst hxz_eq
        have h1 : ¬ A x x := h3f.1.1 x
        have h2 : ¬ Second A x x := fun h => h.1 rfl
        simp [h1, h2]
      · by_cases hAxz : A x z
        · have hnotSec : ¬ Second A x z := fun h => h.2.1 hAxz
          have hnotRev : ¬ A z x := h3f.1.2 x z hAxz
          simp [hxz_eq, hAxz, hnotSec, hnotRev]
        · by_cases hSec : Second A x z
          · have hnotRev : ¬ A z x := by
              intro hAzx
              obtain ⟨_, _, y, hxy, hyz⟩ := hSec
              exact h3f.2 x y z hxy hyz hAzx
            simp [hxz_eq, hAxz, hSec, hnotRev]
          · by_cases hAzx : A z x
            · simp [hxz_eq, hAxz, hSec, hAzx]
            · simp [hxz_eq, hAxz, hSec, hAzx, hw x]
    have hsum_le :
        ∑ x, ((if x = z then w x else 0) + (if A x z then w x else 0) +
              (if Second A x z then w x else 0) + (if A z x then w x else 0)) ≤ ∑ x, w x :=
      sum_le_sum (fun x _ => hpt x)
    simp only [sum_add_distrib] at hsum_le
    have h0 : (∑ x, if x = z then w x else 0) = w z := by simp
    have h1 : (∑ x, if A x z then w x else 0) = inWeight A w z := by
      unfold inWeight inN; rw [← sum_filter]
    have h2 : (∑ x, if Second A x z then w x else 0) = secondInWeight A w z := by
      unfold secondInWeight; rw [← sum_filter]
    have h3 : (∑ x, if A z x then w x else 0) = outWeight A w z := by
      unfold outWeight outN; rw [← sum_filter]
    linarith
  have havg : ∑ z, μ z * (w z + inWeight A w z + secondInWeight A w z + outWeight A w z) ≤ 1 := by
    calc
      ∑ z, μ z * (w z + inWeight A w z + secondInWeight A w z + outWeight A w z)
          ≤ ∑ z, μ z * 1 := sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hdisj z) (hstat.nonneg z))
      _ = 1 := by simp [hstat.sum_one]
  have hout : ρ ≤ ∑ z, μ z * outWeight A w z := by
    calc
      ρ = ∑ z, μ z * ρ := by rw [← sum_mul, hstat.sum_one, one_mul]
      _ ≤ ∑ z, μ z * outWeight A w z :=
        sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hc z) (hstat.nonneg z))
  have hμw_pos : 0 < ∑ z, μ z * w z := by
    have hex : ∃ z₀ : V, 0 < μ z₀ := by
      by_contra! hall
      have h0 : ∑ z, μ z = 0 := sum_eq_zero (fun z _ => le_antisymm (hall z) (hstat.nonneg z))
      linarith [hstat.sum_one]
    obtain ⟨z₀, hμz₀⟩ := hex
    have hwz₀ : 0 < w z₀ := stationary_supp_w_pos hw hstat hμz₀
    exact lt_of_lt_of_le (mul_pos hμz₀ hwz₀)
      (single_le_sum (fun z _ => mul_nonneg (hstat.nonneg z) (hw z)) (mem_univ z₀))
  have hsplit :
      ∑ z, μ z * (w z + inWeight A w z + secondInWeight A w z + outWeight A w z) =
        (∑ z, μ z * w z) + (∑ z, μ z * (inWeight A w z + secondInWeight A w z)) +
        (∑ z, μ z * outWeight A w z) := by
    simp_rw [← sum_add_distrib]
    exact sum_congr rfl (fun z _ => by ring)
  linarith

/-! ## Section 6: Universal `Δ^+(A) ≤ 2` Pointwise `Idea 4` & `Δ^-(A) ≤ 2` Stationarity Domination -/

/-- **Theorem 4 (`delta_out_le_two_pointwise_idea4`)**:
For EVERY finite oriented graph `A` with `∀ x, (outN A x).card ≤ 2` (arbitrary transitive
triangles!) and EVERY `w ≥ 0` with `Aw ≥ 1`, we have `1 ≤ secondOutWeight A w x` POINTWISE
at every vertex `x`! -/
theorem delta_out_le_two_pointwise_idea4 (A : V → V → Prop) (hori : IsOriented A)
    (hdeg : ∀ x, (outN A x).card ≤ 2) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, 1 ≤ outWeight A w x) (x : V) :
    1 ≤ secondOutWeight A w x := by
  have hne : (outN A x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : outWeight A w x = 0 := by unfold outWeight; simp [hemp]
    linarith [hc x]
  -- Pick a sink `y₀ ∈ outN A x` of the induced subgraph on `outN A x` (exists since `|outN A x| ≤ 2` and oriented)
  have hsink_ex : ∃ y₀ ∈ outN A x, ∀ y ∈ outN A x, ¬ A y₀ y := by
    have hcard := hdeg x
    rcases Nat.lt_or_eq_of_le hcard with hlt | heq
    · have h1 : (outN A x).card = 1 := by
        have hpos : 0 < (outN A x).card := card_pos.mpr hne
        omega
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      refine ⟨a, by simp [ha], fun y hy => ?_⟩
      have hya : y = a := by simpa [ha] using hy
      rw [hya]; exact hori.1 a
    · obtain ⟨a, b, hab, hset⟩ := card_eq_two.mp heq
      by_cases hba : A a b
      · refine ⟨b, by simp [hset], fun y hy => ?_⟩
        rcases (by simpa [hset] using hy : y = a ∨ y = b) with hya | hyb
        · rw [hya]; exact hori.2 a b hba
        · rw [hyb]; exact hori.1 b
      · refine ⟨a, by simp [hset], fun y hy => ?_⟩
        rcases (by simpa [hset] using hy : y = a ∨ y = b) with hya | hyb
        · rw [hya]; exact hori.1 a
        · rw [hyb]; exact hba
  obtain ⟨y₀, hy₀_mem, hy₀_sink⟩ := hsink_ex
  have hxy₀ : A x y₀ := (mem_filter.mp hy₀_mem).2
  have hsub : outN A y₀ ⊆ univ.filter (fun z => Second A x z) := by
    intro z hz
    have hy₀z : A y₀ z := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ z, ?_, ?_, y₀, hxy₀, hy₀z⟩
    · rintro rfl; exact hori.2 x y₀ hxy₀ hy₀z
    · intro hxz; exact hy₀_sink z (mem_filter.mpr ⟨mem_univ z, hxz⟩) hy₀z
  calc
    1 ≤ outWeight A w y₀ := hc y₀
    _ = ∑ z ∈ outN A y₀, w z := rfl
    _ ≤ ∑ z ∈ univ.filter (fun z => Second A x z), w z :=
        sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
    _ = secondOutWeight A w x := rfl

/-- **Theorem 5 (`delta_in_le_two_self_le_second_in`)**:
For EVERY finite oriented graph `A` with `∀ z, (inN A z).card ≤ 2` (arbitrary transitive
triangles!) and EVERY unit circulation `(f, μ)`, `μ z ≤ secondInWeight A μ z` holds
POINTWISE at every vertex `z`. -/
theorem delta_in_le_two_self_le_second_in (A : V → V → Prop) (hori : IsOriented A)
    (hdeg : ∀ z, (inN A z).card ≤ 2) {f : V → V → ℝ} {μ : V → ℝ}
    (hcirc : UnitCirculation A f μ) (z : V) :
    μ z ≤ secondInWeight A μ z := by
  have hμnn : ∀ x, 0 ≤ μ x := fun x => by
    rw [← hcirc.out_eq x]; exact sum_nonneg (fun y _ => hcirc.nonneg x y)
  have hin_eq : μ z = ∑ y ∈ inN A z, f y z := by
    rw [← hcirc.in_eq z]
    unfold inN
    rw [sum_filter]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases hyz : A y z
    · rw [ite_eq_left hyz]
    · rw [ite_eq_right hyz]
      by_contra hne; exact hyz (hcirc.supp y z hne)
  have hcard := hdeg z
  have hcase : (inN A z).card = 0 ∨ (inN A z).card = 1 ∨ (inN A z).card = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · have hemp : inN A z = ∅ := card_eq_zero.mp h0
    rw [hin_eq, hemp, sum_empty]
    exact sum_nonneg (fun x _ => hμnn x)
  · obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have hyz : A y z := (mem_filter.mp (by simp [hy] : y ∈ inN A z)).2
    have hsub : inN A y ⊆ univ.filter (fun x => Second A x z) := by
      intro x hx
      have hxy : A x y := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ x, ?_, ?_, y, hxy, hyz⟩
      · rintro rfl; exact hori.2 y x hyz hxy
      · intro hxz
        have hxmem : x ∈ inN A z := mem_filter.mpr ⟨mem_univ x, hxz⟩
        have hxeqy : x = y := by simpa [hy] using hxmem
        subst hxeqy; exact hori.1 x hxy
    have hfyz : f y z ≤ μ y := by
      rw [← hcirc.out_eq y]; exact single_le_sum (fun u _ => hcirc.nonneg y u) (mem_univ z)
    have hμy : μ y = ∑ x ∈ inN A y, f x y := by
      rw [← hcirc.in_eq y]; unfold inN; rw [sum_filter]
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hxy : A x y
      · rw [ite_eq_left hxy]
      · rw [ite_eq_right hxy]; by_contra hne; exact hxy (hcirc.supp x y hne)
    calc
      μ z = f y z := by rw [hin_eq, hy, sum_singleton]
      _ ≤ μ y := hfyz
      _ = ∑ x ∈ inN A y, f x y := hμy
      _ ≤ ∑ x ∈ inN A y, μ x := sum_le_sum (fun x _ => by
          rw [← hcirc.out_eq x]; exact single_le_sum (fun u _ => hcirc.nonneg x u) (mem_univ y))
      _ ≤ secondInWeight A μ z := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hμnn x)
  · obtain ⟨a, b, hab, hset⟩ := card_eq_two.mp h2
    -- WLOG order `{a, b}` so that `¬ A b a` (if `A b a`, swap `a` and `b`)
    have hord : ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ inN A z = {y₁, y₂} ∧ ¬ A y₂ y₁ := by
      by_cases hba : A b a
      · exact ⟨b, a, hab.symm, by rw [hset, pair_comm], hori.2 b a hba⟩
      · exact ⟨a, b, hab, hset, hba⟩
    obtain ⟨y₁, y₂, hne12, hset12, hnot21⟩ := hord
    have hy₁z : A y₁ z := (mem_filter.mp (by simp [hset12] : y₁ ∈ inN A z)).2
    have hy₂z : A y₂ z := (mem_filter.mp (by simp [hset12] : y₂ ∈ inN A z)).2
    have hμz_eq : μ z = f y₁ z + f y₂ z := by
      rw [hin_eq, hset12, sum_pair hne12]
    -- Every `x ∈ inN A y₁` is in `Second A x z`
    have hsub1 : ∀ x, A x y₁ → Second A x z := by
      intro x hxy₁
      refine ⟨by rintro rfl; exact hori.2 y₁ x hy₁z hxy₁, ?_, y₁, hxy₁, hy₁z⟩
      intro hxz
      have hxmem : x ∈ inN A z := mem_filter.mpr ⟨mem_univ x, hxz⟩
      rcases (by simpa [hset12] using hxmem : x = y₁ ∨ x = y₂) with rfl | rfl
      · exact hori.1 x hxy₁
      · exact hnot21 hxy₁
    -- Every `x ∈ inN A y₂` with `x ≠ y₁` is in `Second A x z`
    have hsub2 : ∀ x, A x y₂ → x ≠ y₁ → Second A x z := by
      intro x hxy₂ hxne1
      refine ⟨by rintro rfl; exact hori.2 y₂ x hy₂z hxy₂, ?_, y₂, hxy₂, hy₂z⟩
      intro hxz
      have hxmem : x ∈ inN A z := mem_filter.mpr ⟨mem_univ x, hxz⟩
      rcases (by simpa [hset12] using hxmem : x = y₁ ∨ x = y₂) with rfl | rfl
      · exact hxne1 rfl
      · exact hori.1 x hxy₂
    -- Bound `f y₁ z + f y₂ z ≤ μ y₁ + (μ y₂ - f y₁ y₂)` using `f y₁ z + f y₁ y₂ ≤ μ y₁`
    have h12_le : f y₁ z + f y₁ y₂ ≤ μ y₁ := by
      rw [← hcirc.out_eq y₁]
      have hzne2 : z ≠ y₂ := fun h => hori.1 y₂ (h ▸ hy₂z)
      have hpair : f y₁ z + f y₁ y₂ = ∑ u ∈ ({z, y₂} : Finset V), f y₁ u :=
        (sum_pair hzne2).symm
      rw [hpair]
      exact sum_le_univ_sum_of_nonneg (fun u => hcirc.nonneg y₁ u)
    have hfy₂_le : f y₂ z ≤ μ y₂ := by
      rw [← hcirc.out_eq y₂]
      exact single_le_sum (fun u _ => hcirc.nonneg y₂ u) (mem_univ z)
    have hμy₂_split : μ y₂ = f y₁ y₂ + ∑ x ∈ univ.erase y₁, f x y₂ := by
      rw [← hcirc.in_eq y₂, add_sum_erase univ (fun x => f x y₂) (mem_univ y₁)]
    have hstep1 : μ z ≤ ∑ x, (f x y₁ + if x ≠ y₁ then f x y₂ else 0) := by
      have hrhs_eq :
          (∑ x, (f x y₁ + if x ≠ y₁ then f x y₂ else 0)) =
            μ y₁ + ∑ x ∈ univ.erase y₁, f x y₂ := by
        rw [sum_add_distrib, hcirc.in_eq y₁]
        congr 1
        rw [← sum_filter]
        congr 1; ext x; simp
      linarith
    have hpt_le : ∀ x : V,
        (f x y₁ + if x ≠ y₁ then f x y₂ else 0) ≤ if Second A x z then μ x else 0 := by
      intro x
      by_cases hsec : Second A x z
      · rw [ite_eq_left hsec, ← hcirc.out_eq x]
        by_cases hxne1 : x ≠ y₁
        · rw [ite_eq_left hxne1]
          have hpair : f x y₁ + f x y₂ = ∑ u ∈ ({y₁, y₂} : Finset V), f x u :=
            (sum_pair hne12).symm
          rw [hpair]
          exact sum_le_univ_sum_of_nonneg (fun u => hcirc.nonneg x u)
        · rw [ite_eq_right hxne1, add_zero]
          exact single_le_sum (fun u _ => hcirc.nonneg x u) (mem_univ y₁)
      · rw [ite_eq_right hsec]
        have hf1 : f x y₁ = 0 := by
          by_contra hne; exact hsec (hsub1 x (hcirc.supp x y₁ hne))
        have hf2 : (if x ≠ y₁ then f x y₂ else 0) = 0 := by
          split
          · rename_i hxne1
            by_contra hne; exact hsec (hsub2 x (hcirc.supp x y₂ hne) hxne1)
          · rfl
        linarith
    calc
      μ z ≤ ∑ x, (f x y₁ + if x ≠ y₁ then f x y₂ else 0) := hstep1
      _ ≤ ∑ x, if Second A x z then μ x else 0 := sum_le_sum (fun x _ => hpt_le x)
      _ = secondInWeight A μ z := by unfold secondInWeight; rw [sum_filter]

/-! ## Section 7: Exact Tournament Domination Laws & Equalizer / Proportional Closures -/

/-- **Lemma (`tournament_second_in_eq_nondominated`)**:
On EVERY finite tournament `T = (V, A)`, for every vertex `z`:
  `Second A x z ↔ A z x ∧ ¬ (∀ y, A x y → A z y)`
(i.e. `N^{--}(z) = N^+(z) \ D_z`), hence `secondInWeight A w z + domOutWeight A w z = outWeight A w z`. -/
theorem tournament_second_in_eq_nondominated (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (z : V) :
    (∀ x, Second A x z ↔ A z x ∧ ¬ (∀ y, A x y → A z y)) ∧
      secondInWeight A w z + domOutWeight A w z = outWeight A w z := by
  have hiff : ∀ x, Second A x z ↔ A z x ∧ ¬ (∀ y, A x y → A z y) := by
    intro x
    constructor
    · rintro ⟨hne, hnotxz, y, hxy, hyz⟩
      have hzx : A z x := (ht.2 x z hne).resolve_left hnotxz
      refine ⟨hzx, fun hall => ht.1.2 z y (hall y hxy) hyz⟩
    · rintro ⟨hzx, hnotall⟩
      push Not at hnotall
      obtain ⟨y, hxy, hnotzy⟩ := hnotall
      have hxz : ¬ A x z := ht.1.2 z x hzx
      have hne : x ≠ z := fun h => ht.1.1 z (h ▸ hzx)
      have hyz : A y z := by
        have hynez : y ≠ z := fun h => hxz (h ▸ hxy)
        exact (ht.2 y z hynez).resolve_right hnotzy
      exact ⟨hne, hxz, y, hxy, hyz⟩
  refine ⟨hiff, ?_⟩
  unfold secondInWeight domOutWeight outWeight outN domOutN
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases hzx : A z x
  · by_cases hall : ∀ y, A x y → A z y
    · have hnotSec : ¬ Second A x z := fun h => ((hiff x).mp h).2 hall
      have hdom : A z x ∧ ∀ y, A x y → A z y := ⟨hzx, hall⟩
      rw [ite_eq_right hnotSec, ite_eq_left hdom, ite_eq_left hzx, zero_add]
    · have hSec : Second A x z := (hiff x).mpr ⟨hzx, hall⟩
      have hnotdom : ¬ (A z x ∧ ∀ y, A x y → A z y) := fun h => hall h.2
      rw [ite_eq_left hSec, ite_eq_right hnotdom, ite_eq_left hzx, add_zero]
  · have hnotSec : ¬ Second A x z := fun h => hzx ((hiff x).mp h).1
    have hnotdom : ¬ (A z x ∧ ∀ y, A x y → A z y) := fun h => hzx h.1
    rw [ite_eq_right hnotSec, ite_eq_right hnotdom, ite_eq_right hzx, add_zero]

/-- **Theorem 6 (`tournament_pointwise_domination_law` — Theorem T-Dom)**:
For EVERY finite tournament `T = (V, A)`, EVERY `w ≥ 0` with `Aw ≥ 1`, and EVERY vertex `z`:
1. `domOutWeight A w z ≤ 2 * (outWeight A w z - 1)`, equivalently
2. `2 ≤ secondInWeight A w z + outWeight A w z` POINTWISE at EVERY vertex `z`!
Moreover, if `0 < domOutWeight A w z`, then BOTH inequalities are STRICT! -/
theorem tournament_pointwise_domination_law (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) (z : V) :
    domOutWeight A w z ≤ 2 * (outWeight A w z - 1) ∧
      2 ≤ secondInWeight A w z + outWeight A w z ∧
      (0 < domOutWeight A w z →
        domOutWeight A w z < 2 * (outWeight A w z - 1) ∧
        2 < secondInWeight A w z + outWeight A w z) := by
  have hchar := (tournament_second_in_eq_nondominated A ht w z).2
  set D := domOutN A z
  set wD := domOutWeight A w z
  set u := secondInWeight A w z
  -- First prove the tournament double-counting identity on `D`:
  -- `2 * ∑ x ∈ D, w x * ∑ y ∈ D, (if A x y then w y else 0) = wD^2 - ∑ x ∈ D, (w x)^2`
  have hdouble :
      2 * (∑ x ∈ D, w x * ∑ y ∈ D, if A x y then w y else 0) =
        wD ^ 2 - ∑ x ∈ D, (w x) ^ 2 := by
    have hsym :
        (∑ x ∈ D, ∑ y ∈ D, if A x y then w x * w y else 0) +
        (∑ x ∈ D, ∑ y ∈ D, if A y x then w x * w y else 0) =
          wD ^ 2 - ∑ x ∈ D, (w x) ^ 2 := by
      rw [← sum_add_distrib]
      have hinner : ∀ x ∈ D,
          (∑ y ∈ D, if A x y then w x * w y else 0) +
          (∑ y ∈ D, if A y x then w x * w y else 0) =
            (∑ y ∈ D, w x * w y) - (w x) ^ 2 := by
        intro x hx
        rw [← sum_add_distrib]
        have hsplit : ∑ y ∈ D, ((if A x y then w x * w y else 0) + (if A y x then w x * w y else 0)) =
            ∑ y ∈ D, if x = y then 0 else w x * w y := by
          refine sum_congr rfl (fun y _ => ?_)
          by_cases hxy_eq : x = y
          · subst hxy_eq; simp [ht.1.1 x]
          · rcases ht.2 x y hxy_eq with hA | hB
            · simp [hxy_eq, hA, ht.1.2 x y hA]
            · simp [hxy_eq, hB, ht.1.2 y x hB]
        rw [hsplit]
        have her := add_sum_erase D (fun y => w x * w y) hx
        have hite : (∑ y ∈ D, if x = y then 0 else w x * w y) = ∑ y ∈ D.erase x, w x * w y := by
          rw [← add_sum_erase D (fun y => if x = y then 0 else w x * w y) hx]
          simp only [↓reduceIte, zero_add]
          exact sum_congr rfl (fun y hy => ite_eq_right (mem_erase.mp hy).1.symm)
        rw [hite]
        linarith [sq (w x)]
      rw [sum_congr rfl hinner, sum_sub_distrib]
      have hsq : ∑ x ∈ D, ∑ y ∈ D, w x * w y = wD ^ 2 := by
        calc
          ∑ x ∈ D, ∑ y ∈ D, w x * w y = ∑ x ∈ D, w x * ∑ y ∈ D, w y :=
            sum_congr rfl (fun x _ => (mul_sum _ _ _).symm)
          _ = (∑ x ∈ D, w x) * (∑ y ∈ D, w y) := (sum_mul _ _ _).symm
          _ = wD ^ 2 := by rw [sq]; rfl
      rw [hsq]
    have hswap : (∑ x ∈ D, ∑ y ∈ D, if A y x then w x * w y else 0) =
        ∑ x ∈ D, ∑ y ∈ D, if A x y then w x * w y else 0 := by
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by split <;> ring))
    have hmul : (∑ x ∈ D, w x * ∑ y ∈ D, if A x y then w y else 0) =
        ∑ x ∈ D, ∑ y ∈ D, if A x y then w x * w y else 0 :=
      sum_congr rfl (fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun y _ => by split <;> ring))
    linarith
  -- For every `x ∈ D`, `outWeight A w x ≤ u + ∑ y ∈ D, (if A x y then w y else 0)`
  have hout_le : ∀ x ∈ D, 1 ≤ u + ∑ y ∈ D, if A x y then w y else 0 := by
    intro x hx
    have hsub_z : ∀ y, A x y → A z y := (mem_filter.mp hx).2.2
    have hle : outWeight A w x ≤ u + ∑ y ∈ D, if A x y then w y else 0 := by
      have hpt : ∀ y : V,
          (if A x y then w y else 0) ≤
            (if Second A y z then w y else 0) + (if y ∈ D ∧ A x y then w y else 0) := by
        intro y
        by_cases hxy : A x y
        · have hzy : A z y := hsub_z y hxy
          rw [ite_eq_left hxy]
          by_cases hyD : y ∈ D
          · have h2 : (if y ∈ D ∧ A x y then w y else 0) = w y := ite_eq_left ⟨hyD, hxy⟩
            have hnn : 0 ≤ if Second A y z then w y else 0 := by split <;> [exact hw y; exact le_rfl]
            linarith
          · have hnotall : ¬ (∀ v, A y v → A z v) := fun hall =>
              hyD (mem_filter.mpr ⟨mem_univ y, hzy, hall⟩)
            have hsec : Second A y z :=
              ((tournament_second_in_eq_nondominated A ht w z).1 y).mpr ⟨hzy, hnotall⟩
            rw [ite_eq_left hsec]
            have hnn : 0 ≤ if y ∈ D ∧ A x y then w y else 0 := by split <;> [exact hw y; exact le_rfl]
            linarith
        · rw [ite_eq_right hxy]
          have h1 : 0 ≤ if Second A y z then w y else 0 := by split <;> [exact hw y; exact le_rfl]
          have h2 : 0 ≤ if y ∈ D ∧ A x y then w y else 0 := by split <;> [exact hw y; exact le_rfl]
          linarith
      have hsum :
          (∑ y, if A x y then w y else 0) ≤
            ∑ y, ((if Second A y z then w y else 0) + (if y ∈ D ∧ A x y then w y else 0)) :=
        sum_le_sum (fun y _ => hpt y)
      rw [sum_add_distrib] at hsum
      have hl : (∑ y, if A x y then w y else 0) = outWeight A w x := by
        unfold outWeight outN; rw [← sum_filter]
      have hr1 : (∑ y, if Second A y z then w y else 0) = u := by
        show (∑ y, if Second A y z then w y else 0) = secondInWeight A w z
        unfold secondInWeight; rw [← sum_filter]
      have hr2 : (∑ y, if y ∈ D ∧ A x y then w y else 0) = ∑ y ∈ D, if A x y then w y else 0 := by
        rw [← sum_filter]
        have hfeq : univ.filter (fun y => y ∈ D ∧ A x y) = D.filter (fun y => A x y) := by
          ext y; simp
        rw [hfeq, sum_filter]
      linarith
    linarith [hc x]
  -- Multiply `hout_le` by `w x ≥ 0` and sum over `x ∈ D`:
  -- `wD ≤ wD * u + (wD^2 - ∑_{x ∈ D} (w x)^2) / 2`
  have hweighted : wD ≤ wD * u + (wD ^ 2 - ∑ x ∈ D, (w x) ^ 2) / 2 := by
    have hsum := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hout_le x hx) (hw x))
    have hl : ∑ x ∈ D, w x * 1 = wD := by simp [wD, domOutWeight, D]
    have hr : ∑ x ∈ D, w x * (u + ∑ y ∈ D, if A x y then w y else 0) =
        wD * u + ∑ x ∈ D, w x * ∑ y ∈ D, if A x y then w y else 0 := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul]
      rfl
    linarith
  have hstrict : 0 < wD → wD < 2 * (outWeight A w z - 1) ∧ 2 < u + outWeight A w z := by
    intro hwD_pos
    have hsq_pos : 0 < ∑ x ∈ D, (w x) ^ 2 := by
      have hex : ∃ x₀ ∈ D, 0 < w x₀ := by
        by_contra! hall
        have h0 : wD = 0 := sum_eq_zero (fun x hx => le_antisymm (hall x hx) (hw x))
        linarith
      obtain ⟨x₀, hx₀D, hwx₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_pos hwx₀)
        (single_le_sum (fun x _ => sq_nonneg (w x)) hx₀D)
    -- From `wD ≤ wD * u + (wD^2 - hsq_pos) / 2`, divide by `wD > 0`!
    have hlt_mul : wD * 2 < wD * (2 * u + wD) := by nlinarith
    have hlt : 2 < 2 * u + wD := by nlinarith
    constructor <;> linarith
  by_cases hwD_pos : 0 < wD
  · obtain ⟨h1, h2⟩ := hstrict hwD_pos
    exact ⟨h1.le, h2.le, hstrict⟩
  · have hwD0 : wD = 0 := le_antisymm (not_lt.mp hwD_pos) (sum_nonneg (fun x _ => hw x))
    have hcz := hc z
    exact ⟨by linarith, by linarith, fun h => absurd h hwD_pos⟩

/-- **Theorem 7 (`tournament_exact_equalizer_uc2_and_cum` — Theorem T-Eq)**:
On EVERY finite tournament `T = (V, A)` with EXACT `outWeight A w x = 1` everywhere (covering
every regular tournament and every Fisher–Ryan completely-mixed tournament equalizer!):
1. `domOutWeight A w z = 0` for every `z`,
2. `secondInWeight A w z = 1` pointwise at EVERY vertex `z`,
3. For EVERY probability distribution `ν ∈ Δ(V)`, `∑ z, ν z * secondInWeight A w z = 1`,
4. For EVERY stationary `μ` of `wWalk A w`, `2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)`. -/
theorem tournament_exact_equalizer_uc2_and_cum (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (heq : ∀ x, outWeight A w x = 1) :
    (∀ z, domOutWeight A w z = 0) ∧
    (∀ z, secondInWeight A w z = 1) ∧
    (∀ ν : V → ℝ, ∑ z, ν z = 1 → ∑ z, ν z * secondInWeight A w z = 1) ∧
    (∀ μ : V → ℝ, IsStationary (wWalk A w) μ →
      2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)) := by
  have hc : ∀ x, 1 ≤ outWeight A w x := fun x => (heq x).ge
  have hD0 : ∀ z, domOutWeight A w z = 0 := by
    intro z
    have h1 := (tournament_pointwise_domination_law A ht w hw hc z).1
    have hnn : 0 ≤ domOutWeight A w z := sum_nonneg (fun x _ => hw x)
    linarith [heq z]
  have hB1 : ∀ z, secondInWeight A w z = 1 := by
    intro z
    have hchar := (tournament_second_in_eq_nondominated A ht w z).2
    linarith [hD0 z, heq z]
  refine ⟨hD0, hB1, fun ν hν => by simp [hB1, hν], fun μ hstat => ?_⟩
  have ht1 := t1_weighted_circulation_entropy A w μ hw hc hstat
  have hsplit : ∑ z, μ z * (inWeight A w z + secondInWeight A w z) =
      (∑ z, μ z * inWeight A w z) + (∑ z, μ z * secondInWeight A w z) := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
  rw [hsplit]
  have hBavg : ∑ z, μ z * secondInWeight A w z = 1 := by simp [hB1, hstat.sum_one]
  linarith

/-- **Theorem 8 (`tournament_proportional_stationary_uc2_cum` — Theorem T-Prop)**:
On EVERY finite tournament `T = (V, A)` with `w ≥ 0`, `Aw ≥ 1` (arbitrary slack!), and
total weight `W := ∑ z, w z > 0`, the proportional distribution `ν z := w z / W` (the exact
zero-KL-surplus point of `T1`) ALWAYS satisfies `2 ≤ ν^T (A + B)^T w`! -/
theorem tournament_proportional_stationary_uc2_cum [Nonempty V] (A : V → V → Prop)
    (ht : IsTournament A) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) :
    0 < ∑ z, w z ∧
      2 ≤ ∑ z, (w z / ∑ u, w u) * (inWeight A w z + secondInWeight A w z) := by
  have hW_pos : 0 < ∑ z, w z := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hle : outWeight A w x₀ ≤ ∑ z, w z :=
      sum_le_univ_sum_of_nonneg hw
    linarith [hc x₀]
  refine ⟨hW_pos, ?_⟩
  -- Key symmetry: `∑ z, w z * inWeight A w z = ∑ z, w z * outWeight A w z`
  have hsym : ∑ z, w z * inWeight A w z = ∑ z, w z * outWeight A w z := by
    calc
      ∑ z, w z * inWeight A w z
          = ∑ z, ∑ x, if A x z then w z * w x else 0 :=
            sum_congr rfl (fun z _ => by unfold inWeight inN; rw [mul_sum, ← sum_filter])
      _ = ∑ x, ∑ z, if A x z then w z * w x else 0 := sum_comm
      _ = ∑ x, w x * outWeight A w x :=
            sum_congr rfl (fun x _ => by
              unfold outWeight outN; rw [mul_sum, ← sum_filter]
              exact sum_congr rfl (fun z _ => by ring))
  have hsum_ge : 2 * (∑ z, w z) ≤ ∑ z, w z * (inWeight A w z + secondInWeight A w z) := by
    have hpt := fun z => (tournament_pointwise_domination_law A ht w hw hc z).2.1
    have hle : ∑ z, w z * 2 ≤ ∑ z, w z * (secondInWeight A w z + outWeight A w z) :=
      sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hw z))
    have hsplit1 : ∑ z, w z * (secondInWeight A w z + outWeight A w z) =
        (∑ z, w z * secondInWeight A w z) + (∑ z, w z * outWeight A w z) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
    have hsplit2 : ∑ z, w z * (inWeight A w z + secondInWeight A w z) =
        (∑ z, w z * inWeight A w z) + (∑ z, w z * secondInWeight A w z) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
    have hl : ∑ z, w z * 2 = 2 * ∑ z, w z := by rw [← sum_mul]; ring
    linarith
  have hdiv : ∑ z, (w z / ∑ u, w u) * (inWeight A w z + secondInWeight A w z) =
      (∑ z, w z * (inWeight A w z + secondInWeight A w z)) / (∑ u, w u) := by
    rw [sum_div]
    exact sum_congr rfl (fun z _ => by ring)
  rw [hdiv, le_div_iff₀ hW_pos]
  linarith

/-- **Theorem 9 (`tournament_in_dominates_D` & `tournament_super_cut_flow` — Super-Strong T-Flow)**:
On EVERY finite tournament `T = (V, A)`, for every `w ≥ 0` with `Aw ≥ 1`, stationary `μ` of
`wWalk A w`, and every `z : V`:
1. Every `s ∈ inN A z` dominates every `x ∈ domOutN A z` (`A s x`),
2. Unconditional cut-flow domination:
     `μ z * (domOutWeight A w z / outWeight A w z) ≤ (∑ x ∈ domOutN A z, μ x) * secondInWeight A w z`,
3. Super-strong cut-flow domination (including all in-neighbors of `z`!):
     `μ z * domOutWeight A w z * (1 + w z / outWeight A w z) ≤ w z * (∑ x ∈ domOutN A z, μ x) * secondInWeight A w z`. -/
theorem tournament_super_cut_flow (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) (z : V) :
    (∀ s, A s z → ∀ x ∈ domOutN A z, A s x) ∧
    (μ z * (domOutWeight A w z / outWeight A w z) ≤
      (∑ x ∈ domOutN A z, μ x) * secondInWeight A w z) ∧
    (μ z * domOutWeight A w z * (1 + w z / outWeight A w z) ≤
      w z * (∑ x ∈ domOutN A z, μ x) * secondInWeight A w z) := by
  set D := domOutN A z
  have hdom : ∀ s, A s z → ∀ x ∈ D, A s x := by
    intro s hsz x hx
    have hzx : A z x := (mem_filter.mp hx).2.1
    have hsub : ∀ y, A x y → A z y := (mem_filter.mp hx).2.2
    have hne : s ≠ x := fun h => ht.1.2 z x hzx (h ▸ hsz)
    rcases ht.2 s x hne with hsx | hxs
    · exact hsx
    · exact absurd (hsub s hxs) (ht.1.2 s z hsz)
  -- Cut-flow conservation across `D`: inflow from `Dᶜ` into `D` equals outflow from `D` to `Dᶜ`!
  have hPnn := wWalk_nonneg A hw zero_lt_one hc
  have hProw := wWalk_row_sum A zero_lt_one hc
  have hcut_eq :
      ∑ s ∈ Dᶜ, ∑ x ∈ D, μ s * wWalk A w s x =
        ∑ x ∈ D, ∑ y ∈ Dᶜ, μ x * wWalk A w x y := by
    have htot1 : ∑ x ∈ D, μ x = (∑ s ∈ D, ∑ x ∈ D, μ s * wWalk A w s x) +
        (∑ s ∈ Dᶜ, ∑ x ∈ D, μ s * wWalk A w s x) := by
      calc
        ∑ x ∈ D, μ x = ∑ x ∈ D, ∑ s, μ s * wWalk A w s x :=
          sum_congr rfl (fun x _ => (hstat.balance x).symm)
        _ = ∑ s, ∑ x ∈ D, μ s * wWalk A w s x := sum_comm
        _ = (∑ s ∈ D, ∑ x ∈ D, μ s * wWalk A w s x) +
            (∑ s ∈ Dᶜ, ∑ x ∈ D, μ s * wWalk A w s x) :=
          (sum_add_sum_compl D _).symm
    have htot2 : ∑ x ∈ D, μ x = (∑ x ∈ D, ∑ y ∈ D, μ x * wWalk A w x y) +
        (∑ x ∈ D, ∑ y ∈ Dᶜ, μ x * wWalk A w x y) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [sum_add_sum_compl D (fun y => μ x * wWalk A w x y), ← mul_sum, hProw x, mul_one]
    linarith
  -- Upper bound on outflow from `D` to `Dᶜ`: for `x ∈ D`, every `y ∈ Dᶜ` with `A x y` is in `Second A y z`!
  have hout_ub :
      ∑ x ∈ D, ∑ y ∈ Dᶜ, μ x * wWalk A w x y ≤
        (∑ x ∈ D, μ x) * secondInWeight A w z := by
    have hrow_ub : ∀ x ∈ D, ∑ y ∈ Dᶜ, wWalk A w x y ≤ secondInWeight A w z := by
      intro x hx
      have hsub_z : ∀ y, A x y → A z y := (mem_filter.mp hx).2.2
      have hpt : ∀ y ∈ Dᶜ, wWalk A w x y ≤ if Second A y z then w y else 0 := by
        intro y hyc
        by_cases hxy : A x y
        · have hzy : A z y := hsub_z y hxy
          have hy_notD : y ∉ D := mem_compl.mp hyc
          have hnotall : ¬ (∀ v, A y v → A z v) := fun hall =>
            hy_notD (mem_filter.mpr ⟨mem_univ y, hzy, hall⟩)
          have hsec : Second A y z :=
            ((tournament_second_in_eq_nondominated A ht w z).1 y).mpr ⟨hzy, hnotall⟩
          rw [ite_eq_left hsec]
          unfold wWalk; rw [ite_eq_left hxy]
          exact div_le_self (hw y) (hc x)
        · unfold wWalk; rw [ite_eq_right hxy]
          split
          · exact hw y
          · exact le_rfl
      calc
        ∑ y ∈ Dᶜ, wWalk A w x y
            ≤ ∑ y ∈ Dᶜ, if Second A y z then w y else 0 := sum_le_sum hpt
        _ ≤ ∑ y, if Second A y z then w y else 0 :=
            sum_le_univ_sum_of_nonneg (fun y => by split <;> [exact hw y; exact le_rfl])
        _ = secondInWeight A w z := by unfold secondInWeight; rw [sum_filter]
    calc
      ∑ x ∈ D, ∑ y ∈ Dᶜ, μ x * wWalk A w x y
          = ∑ x ∈ D, μ x * ∑ y ∈ Dᶜ, wWalk A w x y :=
            sum_congr rfl (fun x _ => (mul_sum _ _ _).symm)
      _ ≤ ∑ x ∈ D, μ x * secondInWeight A w z :=
            sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hrow_ub x hx) (hstat.nonneg x))
      _ = (∑ x ∈ D, μ x) * secondInWeight A w z := (sum_mul _ _ _).symm
  -- Lower bound 1 on inflow: `z ∈ Dᶜ` alone contributes `μ z * (domOutWeight A w z / outWeight A w z)`!
  have hz_notD : z ∉ D := fun hz => ht.1.1 z (mem_filter.mp hz).2.1
  have hz_in : ∑ x ∈ D, μ z * wWalk A w z x = μ z * (domOutWeight A w z / outWeight A w z) := by
    rw [← mul_sum]
    congr 1
    unfold domOutWeight
    rw [sum_div]
    refine sum_congr rfl (fun x hx => ?_)
    have hzx : A z x := (mem_filter.mp hx).2.1
    unfold wWalk; rw [ite_eq_left hzx]
  have hbd1 : μ z * (domOutWeight A w z / outWeight A w z) ≤
      (∑ x ∈ D, μ x) * secondInWeight A w z := by
    have hle : ∑ x ∈ D, μ z * wWalk A w z x ≤ ∑ s ∈ Dᶜ, ∑ x ∈ D, μ s * wWalk A w s x :=
      single_le_sum (fun s _ => sum_nonneg (fun x _ => mul_nonneg (hstat.nonneg s) (hPnn s x)))
        (mem_compl.mpr hz_notD)
    linarith
  -- Lower bound 2 on inflow: `{z} ∪ inN A z ⊆ Dᶜ`!
  have hsub_Dc : insert z (inN A z) ⊆ Dᶜ := by
    intro s hs
    rw [mem_compl]
    rcases mem_insert.mp hs with rfl | hsin
    · exact hz_notD
    · intro hsD
      exact ht.1.2 s z (mem_filter.mp hsin).2 (mem_filter.mp hsD).2.1
  have hz_not_in : z ∉ inN A z := fun h => ht.1.1 z (mem_filter.mp h).2
  have hin_sum :
      w z * (∑ s ∈ inN A z, ∑ x ∈ D, μ s * wWalk A w s x) = μ z * domOutWeight A w z := by
    have hs_eq : ∀ s ∈ inN A z,
        w z * (∑ x ∈ D, μ s * wWalk A w s x) = (μ s * wWalk A w s z) * domOutWeight A w z := by
      intro s hs
      have hsz : A s z := (mem_filter.mp hs).2
      have hinner : ∑ x ∈ D, μ s * wWalk A w s x =
          (μ s / outWeight A w s) * domOutWeight A w z := by
        unfold domOutWeight
        rw [mul_sum]
        refine sum_congr rfl (fun x hx => ?_)
        have hsx : A s x := hdom s hsz x hx
        unfold wWalk; rw [ite_eq_left hsx]; ring
      rw [hinner]
      unfold wWalk; rw [ite_eq_left hsz]; ring
    calc
      w z * (∑ s ∈ inN A z, ∑ x ∈ D, μ s * wWalk A w s x)
          = ∑ s ∈ inN A z, w z * (∑ x ∈ D, μ s * wWalk A w s x) := mul_sum _ _ _
      _ = ∑ s ∈ inN A z, (μ s * wWalk A w s z) * domOutWeight A w z := sum_congr rfl hs_eq
      _ = (∑ s ∈ inN A z, μ s * wWalk A w s z) * domOutWeight A w z := (sum_mul _ _ _).symm
      _ = μ z * domOutWeight A w z := by
          congr 1
          rw [← hstat.balance z]
          unfold inN; rw [sum_filter]
          refine sum_congr rfl (fun s _ => ?_)
          by_cases hsz : A s z
          · rw [ite_eq_left hsz]
          · rw [ite_eq_right hsz]; unfold wWalk; simp [hsz]
  have hbd2 : μ z * domOutWeight A w z * (1 + w z / outWeight A w z) ≤
      w z * (∑ x ∈ D, μ x) * secondInWeight A w z := by
    have hle_Dc :
        (∑ x ∈ D, μ z * wWalk A w z x) + (∑ s ∈ inN A z, ∑ x ∈ D, μ s * wWalk A w s x) ≤
          ∑ s ∈ Dᶜ, ∑ x ∈ D, μ s * wWalk A w s x := by
      have hsum_ins :
          ∑ s ∈ insert z (inN A z), ∑ x ∈ D, μ s * wWalk A w s x =
            (∑ x ∈ D, μ z * wWalk A w z x) + ∑ s ∈ inN A z, ∑ x ∈ D, μ s * wWalk A w s x :=
        sum_insert hz_not_in
      rw [← hsum_ins]
      exact sum_le_sum_of_subset_of_nonneg hsub_Dc
        (fun s _ _ => sum_nonneg (fun x _ => mul_nonneg (hstat.nonneg s) (hPnn s x)))
    have hmul_w := mul_le_mul_of_nonneg_left (le_trans hle_Dc (by linarith : _ ≤ (∑ x ∈ D, μ x) * secondInWeight A w z)) (hw z)
    rw [mul_add, hin_sum, hz_in] at hmul_w
    have halg1 : μ z * domOutWeight A w z * (1 + w z / outWeight A w z) =
        w z * (μ z * (domOutWeight A w z / outWeight A w z)) + μ z * domOutWeight A w z := by ring
    have halg2 : w z * ((∑ x ∈ D, μ x) * secondInWeight A w z) =
        w z * (∑ x ∈ D, μ x) * secondInWeight A w z := by ring
    linarith
  exact ⟨hdom, hbd1, hbd2⟩

end
end LeanCH.Breakthroughs20261207.UniversalSecondIn

/-! ## Section 8: Strict Standard-Axiom Audit (`#guard_msgs`) -/

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.t1_slack_surplus_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.t1_slack_surplus_bound

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.uc2_cum_with_leakage_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.uc2_cum_with_leakage_defect

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.uc2_cum_of_w_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.uc2_cum_of_w_ge_one

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.unweighted_oriented_uc2_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.unweighted_oriented_uc2_cum

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.uc2_cum_implies_CH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.uc2_cum_implies_CH3

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.delta_out_le_two_pointwise_idea4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.delta_out_le_two_pointwise_idea4

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.delta_in_le_two_self_le_second_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.delta_in_le_two_self_le_second_in

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_pointwise_domination_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_pointwise_domination_law

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_exact_equalizer_uc2_and_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_exact_equalizer_uc2_and_cum

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_proportional_stationary_uc2_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_proportional_stationary_uc2_cum

/-- info: 'LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_super_cut_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalSecondIn.tournament_super_cut_flow
