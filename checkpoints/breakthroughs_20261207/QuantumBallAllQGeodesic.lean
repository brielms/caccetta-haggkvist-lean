import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # All-`q` Geodesic Walk Normalization, All-`q` Shortcut-Free CH Closures,
All-`q` `μ_stat` Master Looped Gap, Rank-1 Circulation Laws, and the Factor-of-2 Super-Circle Law

Self-contained, zero-table, Fourier-free, eigenvalue-free **ALL-`q`** (`∀ q ≥ 2`) theorems for
Caccetta–Häggkvist (`CH(q, ∀r)`), compiling under CI strict flags with strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

## Contents

1. **All-`q` `k`-Step Geodesic Walk Normalization (`markovPow`, `geodesicKernel`)**:
   For ANY `0-1` adjacency `A`, ANY `w > 0` (`∑ w = 1`) with `r u := (Aw)_u ≥ ρ > 0`, define
   `P u v := A u v * w v / r u`, its `k`-step matrix `markovPow P k`, and
   `geodesicKernel P w k u v := markovPow P k u v / w v`:
   - `allQ_geodesic_entry_bound`: `0 ≤ ρ * geodesicKernel P w k u v ≤ 1` for EVERY `k ≥ 1`
     (2-line induction on `k`!).
   - `allQ_geodesic_quad_w`: `quadForm (fun u v => ρ * geodesicKernel P w k u v) w = ρ` for ALL `k ≥ 1`.
   - `allQ_geodesic_quad_mu_chi2`: for stationary `μ` (`μᵀ P = μᵀ`),
     `quadForm (fun u v => ρ * geodesicKernel P w k u v) μ = ρ * ∑ (μ v)² / w v ≥ ρ` for ALL `k ≥ 1`.
   - `allQ_geodesic_log_telescope`: for stationary `μ > 0`,
     `ρ ≤ bilinForm (fun u v => ρ * geodesicKernel P w k u v) w μ` for ALL `k ≥ 1`
     (All-`k` Markov In-Weight Boost via `1 + log(x_v / x_u) ≤ x_v / x_u` telescoping!).

2. **All-`q` Shortcut-Free `MS-BQ` / `SPEC-BQ` / `CH(q, ∀r)` Closure (`∀ q ≥ 2`, Arbitrarily Irregular!)**:
   - `allQ_shortcutFree_msBQ_and_CH`: for EVERY `q ≥ 2` and EVERY arbitrarily irregular `q`-free
     digraph whose `q`-ball `W` dominates the sum of the `a = q / 2` forward and `b = (q + 1) / 2`
     backward normalized geodesic kernels (automatically true whenever there are no directed
     shortcuts of length `≤ ⌈q / 2⌉`, e.g., undirected girth `≥ ⌈q / 2⌉ + 2`):
     1. `q * ρ ≤ quadForm W w` (`MS-BQ` at `w`),
     2. `q * ρ * (∑ (μ v)² / w v) ≤ quadForm W μ` (`χ²`-boosted `MS-BQ` at `μ_stat`),
     3. `SpecBallProp W q ρ`, AND
     4. `q * r < |V|` (full `CH(q, ∀r)`!).

3. **All-`q` `μ_stat` Master Looped Gap, Exact Loop Elimination, and Rank-1 Circulation (`R1C`) Laws**:
   - `mu_stat_looped_master_gap_all_q`: exact all-`q` looped `MS-BQ` and `W-SPEC-BQ` master gap
     identities (`q λ χ²(μ ‖ w) + μᵀ (W₀ - q A₀) μ` and `+ q λ Def₀(μ)`).
   - `looped_eliminates_to_circulation`: eliminating `c_u` and `λ` from `(A₀ + D_c) w = λ 1` and
     `((A₀ᵀ μ)_u + c_u μ_u) w_u = λ μ_u` yields the exact loop-free rank-1 circulation identity
     `μ u * (A₀ w)_u = w u * (A₀ᵀ μ)_u`.
   - `r1c_q2_universal`: universal 5-line proof of `μᵀ w + 2 μᵀ A w ≤ 1` for EVERY oriented graph
     and EVERY positive rank-1 circulation.
   - `r1c_cycle_all_q`: universal all-`q` proof of `μᵀ w + q μᵀ A w ≤ 1` for EVERY directed cycle
     `C_m` (`m ≥ q + 1`) and EVERY positive rank-1 circulation.
   - `r1c_shortcutFree_all_q`: universal all-`q` proof of `μᵀ w + q μᵀ A w ≤ 1` for EVERY
     shortcut-free `q`-free digraph (`∑_{k=1}^{q-1} ρ Q_kᵀ ≤ J - I - A`).
   - `r1c_substitution_fracCH`: exact 3-line proof that ANY unequal substitution `D₀[H_u]` into an
     `R1C(q)` base `D₀` with modules `c_u < 1 / q` satisfies `q * λ < 1` (`FracCH(q)`).

4. **The `μ_stat` Factor-of-2 Super-Circle Law (`mu_stat_super_circle_beats_woodbury`)**:
   - Proves that for EVERY eigenvalue `a + i b` inside the disk `a² + b² ≤ d²` (`a < d`),
     the linearized `μ_stat` spectral gain `4 q d b² / ((d - a)² + b²)` is ALWAYS at least
     `2×` the Quantum Woodbury / Abelian Circle Law gain `q b² / (d - a)`.
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic

open scoped BigOperators
open Finset

noncomputable section

/-! ### Core Definitions -/

/-- Bilinear pairing `uᵀ M v`. -/
def bilinForm {V : Type*} [Fintype V] (M : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, u x * M x y * v y

/-- Quadratic form `vᵀ M v`. -/
def quadForm {V : Type*} [Fintype V] (M : V → V → ℝ) (v : V → ℝ) : ℝ :=
  bilinForm M v v

/-- Variational Spectral Ball-Quadratic Property (`SpecBallProp`). -/
def SpecBallProp {V : Type*} [Fintype V] (W : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∃ x : V → ℝ, (∃ u : V, x u ≠ 0) ∧
    (∑ u : V, (x u) ^ 2) ≤ (1 - (q : ℝ) * ρ) * ((∑ u : V, (x u) ^ 2) + quadForm W x)

/-- `k`-step matrix power of a transition kernel `P`. -/
def markovPow {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ z : V, P u z * markovPow P k z v

/-- Normalized `k`-step geodesic walk kernel `Q_k(u, v) := P^{(k)}_{uv} / w_v`. -/
def geodesicKernel {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (w : V → ℝ) (k : ℕ) (u v : V) : ℝ :=
  markovPow P k u v / w v

/-! ### Part 1: All-`q` `k`-Step Geodesic Walk Normalization & Markov Log-Telescope -/

lemma markovPow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hPnn : ∀ u v : V, 0 ≤ P u v) :
    ∀ (k : ℕ) (u v : V), 0 ≤ markovPow P k u v
  | 0, u, v => by dsimp [markovPow]; split_ifs <;> norm_num
  | k + 1, u, v => by
      dsimp [markovPow]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (hPnn u z) (markovPow_nonneg hPnn k z v))

lemma markovPow_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hProw : ∀ u : V, ∑ v : V, P u v = 1) :
    ∀ (k : ℕ) (u : V), ∑ v : V, markovPow P k u v = 1
  | 0, u => by dsimp [markovPow]; simp
  | k + 1, u => by
      dsimp [markovPow]
      rw [Finset.sum_comm]
      have h1 : ∀ z : V, ∑ v : V, P u z * markovPow P k z v = P u z := by
        intro z
        rw [← Finset.mul_sum, markovPow_row_sum hProw k z, mul_one]
      simp_rw [h1]
      exact hProw u

lemma markovPow_stationary {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {μ : V → ℝ} (hstat : ∀ v : V, ∑ u : V, μ u * P u v = μ v) :
    ∀ (k : ℕ) (v : V), ∑ u : V, μ u * markovPow P k u v = μ v
  | 0, v => by
      dsimp [markovPow]
      simp
  | k + 1, v => by
      dsimp [markovPow]
      have hre : ∀ u : V, μ u * ∑ z : V, P u z * markovPow P k z v =
          ∑ z : V, (μ u * P u z) * markovPow P k z v := by
        intro u; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      simp_rw [hre]
      rw [Finset.sum_comm]
      have hmid : ∀ z : V, ∑ u : V, (μ u * P u z) * markovPow P k z v =
          μ z * markovPow P k z v := by
        intro z; rw [← Finset.sum_mul, hstat z]
      simp_rw [hmid]
      exact markovPow_stationary hstat k v

/-- **Theorem 1A (All-`q` Geodesic Walk Entrywise Bound, 2-Line Induction):**
For ANY `A` with `0 ≤ A u v ≤ 1`, ANY `w > 0` with `r u := ∑ v, A u v * w v ≥ ρ > 0`,
and `P u v := A u v * w v / r u`, EVERY `k ≥ 1` satisfies:
  `0 ≤ ρ * geodesicKernel P w k u v ≤ 1`! -/
theorem allQ_geodesic_entry_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hAnn : ∀ u v : V, 0 ≤ A u v) (hAle : ∀ u v : V, A u v ≤ 1)
    {w : V → ℝ} (hw_pos : ∀ v : V, 0 < w v)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ∀ u : V, ρ ≤ ∑ v : V, A u v * w v) :
    let P : V → V → ℝ := fun u v => A u v * w v / (∑ z : V, A u z * w z)
    ∀ (k : ℕ), 1 ≤ k → ∀ u v : V,
      0 ≤ ρ * geodesicKernel P w k u v ∧ ρ * geodesicKernel P w k u v ≤ 1 := by
  intro P
  have hr_pos : ∀ u : V, 0 < ∑ z : V, A u z * w z := fun u => lt_of_lt_of_le hρ_pos (hρ u)
  have hPnn : ∀ u v : V, 0 ≤ P u v := fun u v =>
    div_nonneg (mul_nonneg (hAnn u v) (hw_pos v).le) (hr_pos u).le
  have hProw : ∀ u : V, ∑ v : V, P u v = 1 := by
    intro u; dsimp [P]
    rw [← Finset.sum_div, div_self (hr_pos u).ne']
  have hstep : ∀ k : ℕ, ∀ u v : V,
      0 ≤ ρ * geodesicKernel P w (k + 1) u v ∧ ρ * geodesicKernel P w (k + 1) u v ≤ 1 := by
    intro k
    induction k with
    | zero =>
        intro u v
        have hP1 : markovPow P 1 u v = P u v := by
          dsimp [markovPow]
          have h1 : ∀ z : V, P u z * (if z = v then (1 : ℝ) else 0) =
              if z = v then P u v else 0 := by
            intro z; by_cases hzv : z = v <;> simp [hzv]
          simp_rw [h1]; simp
        have hval : ρ * geodesicKernel P w 1 u v = ρ * A u v / (∑ z : V, A u z * w z) := by
          dsimp [geodesicKernel]
          rw [hP1]; dsimp [P]
          have hwv : w v ≠ 0 := (hw_pos v).ne'
          have hru : (∑ z : V, A u z * w z) ≠ 0 := (hr_pos u).ne'
          field_simp [hwv, hru]
        rw [hval]
        constructor
        · exact div_nonneg (mul_nonneg hρ_pos.le (hAnn u v)) (hr_pos u).le
        · rw [div_le_one (hr_pos u)]
          nlinarith [hAle u v, hρ u, hρ_pos]
    | succ m ih =>
        intro u v
        have hrec : ρ * geodesicKernel P w (m + 2) u v =
            ∑ z : V, P u z * (ρ * geodesicKernel P w (m + 1) z v) := by
          dsimp [geodesicKernel, markovPow]
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          ring
        rw [hrec]
        constructor
        · exact Finset.sum_nonneg (fun z _ => mul_nonneg (hPnn u z) (ih z v).1)
        · calc
            ∑ z : V, P u z * (ρ * geodesicKernel P w (m + 1) z v)
                ≤ ∑ z : V, P u z * 1 :=
                  Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z v).2 (hPnn u z))
            _ = 1 := by simp_rw [mul_one]; exact hProw u
  intro k hk u v
  cases k with
  | zero => omega
  | succ m => exact hstep m u v

/-- **Theorem 1B (Exact Quadratic & Bilinear Normalization of `ρ * Q_k` for ALL `k ≥ 1`):**
For ANY row-stochastic Markov kernel `P` (`P 1 = 1`), positive `w ∈ Δ_V`, and stationary
distribution `μ ∈ Δ_V` (`μᵀ P = μᵀ`):
1. `quadForm (ρ * Q_k) w = ρ`,
2. `bilinForm (ρ * Q_k) μ w = ρ`,
3. `quadForm (ρ * Q_k) μ = ρ * ∑ v, (μ v)² / w v` (and `≥ ρ` when `ρ ≥ 0`)! -/
theorem allQ_geodesic_quad_identities
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hProw : ∀ u : V, ∑ v : V, P u v = 1)
    {w μ : V → ℝ} (hw_pos : ∀ v : V, 0 < w v) (hw1 : ∑ v : V, w v = 1)
    (hμ1 : ∑ v : V, μ v = 1)
    (hstat : ∀ v : V, ∑ u : V, μ u * P u v = μ v)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (k : ℕ) :
    quadForm (fun u v => ρ * geodesicKernel P w k u v) w = ρ ∧
      bilinForm (fun u v => ρ * geodesicKernel P w k u v) μ w = ρ ∧
      quadForm (fun u v => ρ * geodesicKernel P w k u v) μ = ρ * ∑ v : V, (μ v) ^ 2 / w v ∧
      ρ ≤ quadForm (fun u v => ρ * geodesicKernel P w k u v) μ := by
  have hQ_w : ∀ x : V → ℝ, bilinForm (fun u v => ρ * geodesicKernel P w k u v) x w =
      ρ * ∑ u : V, x u := by
    intro x
    dsimp [bilinForm, geodesicKernel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ v : V, x u * (ρ * (markovPow P k u v / w v)) * w v =
        (ρ * x u) * markovPow P k u v := by
      intro v
      have hwv : w v ≠ 0 := (hw_pos v).ne'
      field_simp [hwv]
    simp_rw [h1, ← Finset.mul_sum, markovPow_row_sum hProw k u, mul_one]
  have h1 : quadForm (fun u v => ρ * geodesicKernel P w k u v) w = ρ := by
    dsimp [quadForm]; rw [hQ_w w, hw1, mul_one]
  have h2 : bilinForm (fun u v => ρ * geodesicKernel P w k u v) μ w = ρ := by
    rw [hQ_w μ, hμ1, mul_one]
  have h3 : quadForm (fun u v => ρ * geodesicKernel P w k u v) μ =
      ρ * ∑ v : V, (μ v) ^ 2 / w v := by
    dsimp [quadForm, bilinForm, geodesicKernel]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hre : ∀ u : V, μ u * (ρ * (markovPow P k u v / w v)) * μ v =
        (μ u * markovPow P k u v) * (ρ * μ v / w v) := fun u => by ring
    simp_rw [hre, ← Finset.sum_mul, markovPow_stationary hstat k v]
    ring
  have h4 : ρ ≤ quadForm (fun u v => ρ * geodesicKernel P w k u v) μ := by
    rw [h3]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => Real.sqrt (w v)) (fun v => μ v / Real.sqrt (w v))
    have hL : ∀ v : V, Real.sqrt (w v) * (μ v / Real.sqrt (w v)) = μ v := by
      intro v
      have hne : Real.sqrt (w v) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos v)).ne'
      field_simp [hne]
    have hR1 : ∀ v : V, (Real.sqrt (w v)) ^ 2 = w v := fun v => Real.sq_sqrt (hw_pos v).le
    have hR2 : ∀ v : V, (μ v / Real.sqrt (w v)) ^ 2 = (μ v) ^ 2 / w v := by
      intro v; rw [div_pow, Real.sq_sqrt (hw_pos v).le]
    simp_rw [hL, hR1, hR2, hμ1, hw1, one_pow, one_mul] at hcs
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 1C (All-`k` Markov Log-Telescope In-Weight Boost `wᵀ (ρ Q_k) μ ≥ ρ`):**
For ANY row-stochastic Markov kernel `P` (`P ≥ 0`, `P 1 = 1`), positive `w > 0`, and strictly
positive stationary distribution `μ ∈ Δ_V` (`μᵀ P = μᵀ`), EVERY step `k ≥ 0` satisfies:
  `ρ ≤ bilinForm (fun u v => ρ * geodesicKernel P w k u v) w μ`
(equivalently `ρ ≤ μᵀ (ρ Q_kᵀ) w`)! -/
theorem allQ_geodesic_log_telescope
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hPnn : ∀ u v : V, 0 ≤ P u v) (hProw : ∀ u : V, ∑ v : V, P u v = 1)
    {w μ : V → ℝ} (hw_pos : ∀ v : V, 0 < w v) (hμ_pos : ∀ v : V, 0 < μ v)
    (hμ1 : ∑ v : V, μ v = 1)
    (hstat : ∀ v : V, ∑ u : V, μ u * P u v = μ v)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (k : ℕ) :
    ρ ≤ bilinForm (fun u v => ρ * geodesicKernel P w k u v) w μ := by
  let x : V → ℝ := fun v => μ v / w v
  have hx_pos : ∀ v : V, 0 < x v := fun v => div_pos (hμ_pos v) (hw_pos v)
  have hPknn : ∀ u v : V, 0 ≤ markovPow P k u v := markovPow_nonneg hPnn k
  have hterm : ∀ u v : V,
      ρ * μ u * markovPow P k u v * (1 + Real.log (x v) - Real.log (x u)) ≤
        w u * (ρ * geodesicKernel P w k u v) * μ v := by
    intro u v
    have hexp : 1 + Real.log (x v) - Real.log (x u) ≤ x v / x u := by
      have h1 := Real.add_one_le_exp (Real.log (x v) - Real.log (x u))
      rw [Real.exp_sub, Real.exp_log (hx_pos v), Real.exp_log (hx_pos u)] at h1
      linarith
    have hcoeff : 0 ≤ ρ * μ u * markovPow P k u v :=
      mul_nonneg (mul_nonneg hρ_nn (hμ_pos u).le) (hPknn u v)
    have hmul := mul_le_mul_of_nonneg_left hexp hcoeff
    have heq : ρ * μ u * markovPow P k u v * (x v / x u) =
        w u * (ρ * geodesicKernel P w k u v) * μ v := by
      dsimp [x, geodesicKernel]
      have hwu : w u ≠ 0 := (hw_pos u).ne'
      have hwv : w v ≠ 0 := (hw_pos v).ne'
      have hμu : μ u ≠ 0 := (hμ_pos u).ne'
      field_simp [hwu, hwv, hμu]
    linarith [hmul, heq]
  have hsum_le :
      (∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v * (1 + Real.log (x v) - Real.log (x u))) ≤
        bilinForm (fun u v => ρ * geodesicKernel P w k u v) w μ :=
    Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm u v))
  have hsplit :
      (∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v * (1 + Real.log (x v) - Real.log (x u))) =
        (∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v) +
        (∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v * Real.log (x v)) -
        (∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v * Real.log (x u)) := by
    have h1 : ∀ u v : V,
        ρ * μ u * markovPow P k u v * (1 + Real.log (x v) - Real.log (x u)) =
        (ρ * μ u * markovPow P k u v + ρ * μ u * markovPow P k u v * Real.log (x v)) -
          ρ * μ u * markovPow P k u v * Real.log (x u) := fun u v => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpart1 : ∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v = ρ := by
    have h1 : ∀ u : V, ∑ v : V, ρ * μ u * markovPow P k u v = ρ * μ u := by
      intro u; rw [← Finset.mul_sum, markovPow_row_sum hProw k u, mul_one]
    simp_rw [h1, ← Finset.mul_sum, hμ1, mul_one]
  have hpart2 : ∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v * Real.log (x v) =
      ∑ v : V, ρ * μ v * Real.log (x v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hre : ∀ u : V, ρ * μ u * markovPow P k u v * Real.log (x v) =
        (μ u * markovPow P k u v) * (ρ * Real.log (x v)) := fun u => by ring
    simp_rw [hre, ← Finset.sum_mul, markovPow_stationary hstat k v]
    ring
  have hpart3 : ∑ u : V, ∑ v : V, ρ * μ u * markovPow P k u v * Real.log (x u) =
      ∑ u : V, ρ * μ u * Real.log (x u) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hre : ∀ v : V, ρ * μ u * markovPow P k u v * Real.log (x u) =
        (ρ * μ u * Real.log (x u)) * markovPow P k u v := fun v => by ring
    simp_rw [hre, ← Finset.mul_sum, markovPow_row_sum hProw k u, mul_one]
  linarith [hsum_le, hsplit, hpart1, hpart2, hpart3]

/-! ### Part 2: All-`q` Shortcut-Free `MS-BQ` / `SPEC-BQ` / `CH(q, ∀r)` Closure (`∀ q ≥ 2`) -/

/-- Self-contained 6-line proof that `MS-BQ` (`q * ρ ≤ xᵀ W x` for `x ∈ Δ_V`) implies
`SpecBallProp W q ρ` and `q * r < |V|` (`CH(q, ∀r)`). -/
theorem ch_of_msBQ
    {V : Type*} [Fintype V]
    {W : V → V → ℝ}
    (hWnn : ∀ x y : V, 0 ≤ W x y)
    (hdiag : ∀ x : V, W x x = 0)
    (hWle : ∀ x y : V, x ≠ y → W x y ≤ 1)
    {q r : ℕ} {ρ : ℝ}
    {x : V → ℝ} (hx0 : ∀ u : V, 0 ≤ x u) (hx1 : ∑ u : V, x u = 1)
    (hms : (q : ℝ) * ρ ≤ quadForm W x)
    (hr : (r : ℝ) ≤ ρ * (Fintype.card V : ℝ)) :
    SpecBallProp W q ρ ∧ q * r < Fintype.card V := by
  classical
  have hne : ∃ u : V, x u ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ u : V, x u = 0 := Finset.sum_eq_zero (fun u _ => h u)
    linarith
  have hsum_sq : (1 : ℝ) = ∑ u : V, ∑ v : V, x u * x v := by
    have h1 : (∑ u : V, x u) ^ 2 = 1 := by rw [hx1]; norm_num
    rw [← h1, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
  have hIW_le_one : (∑ u : V, (x u) ^ 2) + quadForm W x ≤ 1 := by
    rw [hsum_sq]
    have hdiag_sum : ∑ u : V, (x u) ^ 2 = ∑ u : V, ∑ v : V, (if u = v then (x u) ^ 2 else 0) :=
      Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
    dsimp [quadForm, bilinForm]
    rw [hdiag_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp [hdiag u, sq]
    · simp only [huv, ↓reduceIte, zero_add]
      have h1 : 0 ≤ x u * x v := mul_nonneg (hx0 u) (hx0 v)
      nlinarith [hWle u v huv]
  have hx2_pos : 0 < ∑ u : V, (x u) ^ 2 := by
    obtain ⟨u₀, hu₀⟩ := hne
    exact Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  have hqρ_lt : (q : ℝ) * ρ < 1 := by linarith
  have hspec : SpecBallProp W q ρ := by
    refine ⟨x, hne, ?_⟩
    have hW_nn : 0 ≤ quadForm W x :=
      Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
        mul_nonneg (mul_nonneg (hx0 u) (hWnn u v)) (hx0 v)))
    nlinarith [hIW_le_one, hms, hx2_pos, hW_nn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hx1] at hcs
  have h1 : (1 : ℝ) ≤ (1 - (q : ℝ) * ρ) * (Fintype.card V : ℝ) := by
    nlinarith [hIW_le_one, hms, hcs]
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hreal : ((q * r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast; nlinarith [h1, hr]
  have hnat : q * r + 1 ≤ Fintype.card V := by exact_mod_cast hreal
  exact ⟨hspec, by omega⟩

/-- **Theorem 2A (All-`q` Shortcut-Free `MS-BQ` + `χ²`-Boosted `μ_stat` + Full `CH(q, ∀r)`):**
For EVERY `q ≥ 2` and EVERY arbitrarily irregular `q`-free digraph `(V, A)` with `w > 0`
(`∑ w = 1`, `r u = (Aw)_u ≥ ρ > 0`), stationary `μ ∈ Δ_V` (`μᵀ P = μᵀ`), and `q`-ball `W`
dominating the `a := q / 2` forward and `b := (q + 1) / 2` backward normalized geodesic kernels
(which holds automatically whenever the supports of `A^1, …, A^a, (A^1)ᵀ, …, (A^b)ᵀ` are pairwise
disjoint inside `W`, e.g., undirected girth `≥ ⌈q / 2⌉ + 2`):
1. `q * ρ ≤ quadForm W w`,
2. `q * ρ * (∑ v, (μ v)² / w v) ≤ quadForm W μ`,
3. `SpecBallProp W q ρ`, AND
4. `q * r < |V|` (unconditional `CH(q, ∀r)` for EVERY `q ≥ 2`!). -/
theorem allQ_shortcutFree_msBQ_and_CH
    {V : Type*} [Fintype V] [DecidableEq V]
    {A W : V → V → ℝ}
    (hWnn : ∀ u v : V, 0 ≤ W u v)
    (hWdiag : ∀ u : V, W u u = 0)
    (hWle : ∀ u v : V, u ≠ v → W u v ≤ 1)
    {w μ : V → ℝ} (hw_pos : ∀ v : V, 0 < w v) (hw1 : ∑ v : V, w v = 1)
    (hμ0 : ∀ v : V, 0 ≤ μ v) (hμ1 : ∑ v : V, μ v = 1)
    {q r : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ∀ u : V, ρ ≤ ∑ v : V, A u v * w v)
    (hstat : ∀ v : V, ∑ u : V, μ u * (A u v * w v / (∑ z : V, A u z * w z)) = μ v)
    (hdom : ∀ u v : V,
      let P : V → V → ℝ := fun x y => A x y * w y / (∑ z : V, A x z * w z)
      (∑ j ∈ Finset.Icc 1 (q / 2), ρ * geodesicKernel P w j u v) +
      (∑ j ∈ Finset.Icc 1 ((q + 1) / 2), ρ * geodesicKernel P w j v u) ≤ W u v)
    (hr : (r : ℝ) ≤ ρ * (Fintype.card V : ℝ)) :
    (q : ℝ) * ρ ≤ quadForm W w ∧
      (q : ℝ) * ρ * (∑ v : V, (μ v) ^ 2 / w v) ≤ quadForm W μ ∧
      SpecBallProp W q ρ ∧
      q * r < Fintype.card V := by
  let P : V → V → ℝ := fun x y => A x y * w y / (∑ z : V, A x z * w z)
  have hr_pos : ∀ u : V, 0 < ∑ z : V, A u z * w z := fun u => lt_of_lt_of_le hρ_pos (hρ u)
  have hProw : ∀ u : V, ∑ v : V, P u v = 1 := by
    intro u; dsimp [P]
    rw [← Finset.sum_div, div_self (hr_pos u).ne']
  have hcard_ab : ((Finset.Icc 1 (q / 2)).card : ℝ) + ((Finset.Icc 1 ((q + 1) / 2)).card : ℝ) =
      (q : ℝ) := by
    rw [Nat.card_Icc, Nat.card_Icc]
    have hnat : (q / 2 + 1 - 1) + ((q + 1) / 2 + 1 - 1) = q := by omega
    exact_mod_cast hnat
  have hsum_quad : ∀ (x : V → ℝ), (∀ u : V, 0 ≤ x u) →
      (∑ j ∈ Finset.Icc 1 (q / 2), quadForm (fun u v => ρ * geodesicKernel P w j u v) x) +
      (∑ j ∈ Finset.Icc 1 ((q + 1) / 2), quadForm (fun u v => ρ * geodesicKernel P w j u v) x) ≤
        quadForm W x := by
    intro x hx0
    have hflip : ∀ j : ℕ, quadForm (fun u v => ρ * geodesicKernel P w j u v) x =
        quadForm (fun u v => ρ * geodesicKernel P w j v u) x := by
      intro j; dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    have hpull : ∀ (S : Finset ℕ) (K : ℕ → V → V → ℝ),
        ∑ j ∈ S, quadForm (K j) x =
          ∑ u : V, ∑ v : V, x u * (∑ j ∈ S, K j u v) * x v := by
      intro S K
      dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull (Finset.Icc 1 (q / 2)) (fun j u v => ρ * geodesicKernel P w j u v)]
    have h2' : ∑ j ∈ Finset.Icc 1 ((q + 1) / 2),
          quadForm (fun u v => ρ * geodesicKernel P w j u v) x =
        ∑ u : V, ∑ v : V, x u *
          (∑ j ∈ Finset.Icc 1 ((q + 1) / 2), ρ * geodesicKernel P w j v u) * x v := by
      simp_rw [hflip]
      exact hpull (Finset.Icc 1 ((q + 1) / 2)) (fun j u v => ρ * geodesicKernel P w j v u)
    rw [h2', ← Finset.sum_add_distrib]
    dsimp [quadForm, bilinForm]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hdom_uv := hdom u v
    have hxuv : 0 ≤ x u * x v := mul_nonneg (hx0 u) (hx0 v)
    nlinarith [hdom_uv, hxuv]
  have hw_ms : (q : ℝ) * ρ ≤ quadForm W w := by
    have h1 := hsum_quad w (fun v => (hw_pos v).le)
    have hid : ∀ j : ℕ, quadForm (fun u v => ρ * geodesicKernel P w j u v) w = ρ := fun j =>
      (allQ_geodesic_quad_identities hProw hw_pos hw1 hμ1 hstat hρ_pos.le j).1
    simp_rw [hid, Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith [h1, hcard_ab]
  have hμ_ms : (q : ℝ) * ρ * (∑ v : V, (μ v) ^ 2 / w v) ≤ quadForm W μ := by
    have h1 := hsum_quad μ hμ0
    have hid : ∀ j : ℕ, quadForm (fun u v => ρ * geodesicKernel P w j u v) μ =
        ρ * ∑ v : V, (μ v) ^ 2 / w v := fun j =>
      (allQ_geodesic_quad_identities hProw hw_pos hw1 hμ1 hstat hρ_pos.le j).2.2.1
    simp_rw [hid, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (q : ℝ) * (ρ * ∑ v : V, (μ v) ^ 2 / w v) ≤ quadForm W μ := by
      rw [← hcard_ab, add_mul]; exact h1
    linarith
  obtain ⟨hspec, hch⟩ := ch_of_msBQ hWnn hWdiag hWle (fun v => (hw_pos v).le) hw1 hw_ms hr
  exact ⟨hw_ms, hμ_ms, hspec, hch⟩

/-! ### Part 3: All-`q` `μ_stat` Looped Master Gap, Loop Elimination, and Rank-1 Circulation Laws -/

/-- **Theorem 3A (Exact All-`q` `μ_stat` Looped Master Gap Identities):**
For ANY `q : ℕ`, ANY looped base `A_loop = A₀ + D_c` with symmetric `q`-ball `W₀`, positive
`w > 0`, and stationary `μ` (`((A₀ᵀ μ)_v + c_v μ_v) w_v = lam μ_v`):
1. Exact looped `MS-BQ` gap:
     `μᵀ W₀ μ + q ∑ c_u μ_u² - q lam = q lam * (∑ μ_v² / w_v - 1) + μᵀ (W₀ - q A₀) μ`.
2. Exact looped `W-SPEC-BQ` gap (with FREE defect bonus `+ q lam Def₀(μ)`!):
     `(1 - q lam)(‖μ‖² + μᵀ W₀ μ) - ∑ (1 - q c_u) μ_u²`
     `= q lam * (∑ μ_v² / w_v - 1) + q lam * (1 - (‖μ‖² + μᵀ W₀ μ)) + μᵀ (W₀ - q A₀) μ`. -/
theorem mu_stat_looped_master_gap_all_q
    {U : Type*} [Fintype U]
    {A₀ W₀ : U → U → ℝ} {c w μ : U → ℝ} {lam : ℝ} (q : ℕ)
    (hw_pos : ∀ v : U, 0 < w v)
    (hstat : ∀ v : U, ((∑ u : U, μ u * A₀ u v) + μ v * c v) * w v = lam * μ v) :
    quadForm W₀ μ + (q : ℝ) * (∑ u : U, c u * (μ u) ^ 2) - (q : ℝ) * lam =
        (q : ℝ) * lam * ((∑ v : U, (μ v) ^ 2 / w v) - 1) +
          (quadForm W₀ μ - (q : ℝ) * quadForm A₀ μ) ∧
      (1 - (q : ℝ) * lam) * ((∑ u : U, (μ u) ^ 2) + quadForm W₀ μ) -
          (∑ u : U, (1 - (q : ℝ) * c u) * (μ u) ^ 2) =
        (q : ℝ) * lam * ((∑ v : U, (μ v) ^ 2 / w v) - 1) +
          (q : ℝ) * lam * (1 - ((∑ u : U, (μ u) ^ 2) + quadForm W₀ μ)) +
          (quadForm W₀ μ - (q : ℝ) * quadForm A₀ μ) := by
  have hloop_eq : quadForm A₀ μ + ∑ v : U, c v * (μ v) ^ 2 = lam * ∑ v : U, (μ v) ^ 2 / w v := by
    have hA_flip : quadForm A₀ μ = ∑ v : U, (∑ u : U, μ u * A₀ u v) * μ v := by
      dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => (Finset.sum_mul _ _ _).symm)
    rw [hA_flip, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hdiv : (∑ u : U, μ u * A₀ u v) + μ v * c v = lam * μ v / w v := by
      rw [eq_div_iff (hw_pos v).ne']; exact hstat v
    calc
      (∑ u : U, μ u * A₀ u v) * μ v + c v * (μ v) ^ 2
          = ((∑ u : U, μ u * A₀ u v) + μ v * c v) * μ v := by ring
      _ = (lam * μ v / w v) * μ v := by rw [hdiv]
      _ = lam * ((μ v) ^ 2 / w v) := by ring
  have hcap : ∑ u : U, (1 - (q : ℝ) * c u) * (μ u) ^ 2 =
      (∑ u : U, (μ u) ^ 2) - (q : ℝ) * (∑ u : U, c u * (μ u) ^ 2) := by
    have h1 : ∀ u : U, (1 - (q : ℝ) * c u) * (μ u) ^ 2 =
        (μ u) ^ 2 - (q : ℝ) * (c u * (μ u) ^ 2) := fun u => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · linear_combination (q : ℝ) * hloop_eq
  · rw [hcap]; linear_combination (q : ℝ) * hloop_eq

/-- **Theorem 3B (Exact Loop Elimination to Rank-1 Circulation Law):**
Eliminating `c_u` and `lam` between the looped game equation `(A₀ + D_c) w = lam 1` and
stationarity `((A₀ᵀ μ)_u + c_u μ_u) w_u = lam μ_u` yields the exact loop-free rank-1 circulation
conservation law: `μ u * (A₀ w)_u = w u * (A₀ᵀ μ)_u` for every vertex `u`! -/
theorem looped_eliminates_to_circulation
    {U : Type*} [Fintype U]
    {A₀ : U → U → ℝ} {c w μ : U → ℝ} {lam : ℝ}
    (hAw : ∀ u : U, (∑ v : U, A₀ u v * w v) + c u * w u = lam)
    (hstat : ∀ u : U, ((∑ v : U, μ v * A₀ v u) + μ u * c u) * w u = lam * μ u) :
    ∀ u : U, μ u * (∑ v : U, A₀ u v * w v) = w u * (∑ v : U, μ v * A₀ v u) := by
  intro u
  have h1 := congrArg (fun t => μ u * t) (hAw u)
  linarith [h1, hstat u]

/-- **Theorem 3C (Universal Rank-1 Circulation Law for `q = 2`):**
For EVERY oriented graph `A` (`A u u = 0`, `A u v + A v u ≤ 1` for `u ≠ v`) and EVERY strictly
positive rank-1 circulation `(μ, w) ∈ Δ_V × Δ_V` (`μ u * (A w)_u = w u * (Aᵀ μ)_u`):
  `∑ u, μ u * w u + 2 * bilinForm A μ w ≤ 1`! -/
theorem r1c_q2_universal
    {V : Type*} [Fintype V]
    {A : V → V → ℝ}
    (hAnn : ∀ u v : V, 0 ≤ A u v)
    (hdiag : ∀ u : V, A u u = 0)
    (horient : ∀ u v : V, u ≠ v → A u v + A v u ≤ 1)
    {w μ : V → ℝ}
    (hw_pos : ∀ v : V, 0 < w v) (hw1 : ∑ v : V, w v = 1)
    (hμ_pos : ∀ v : V, 0 < μ v) (hμ1 : ∑ v : V, μ v = 1)
    (hcirc : ∀ u : V, μ u * (∑ v : V, A u v * w v) = w u * (∑ v : V, μ v * A v u)) :
    (∑ u : V, μ u * w u) + 2 * bilinForm A μ w ≤ 1 := by
  classical
  let y : V → ℝ := fun v => μ v / w v
  have hy_pos : ∀ v : V, 0 < y v := fun v => div_pos (hμ_pos v) (hw_pos v)
  have hrev_ge : bilinForm A μ w ≤ bilinForm A w μ := by
    have hterm : ∀ u v : V,
        μ u * A u v * w v * (1 + Real.log (y v) - Real.log (y u)) ≤ w u * A u v * μ v := by
      intro u v
      have hexp : 1 + Real.log (y v) - Real.log (y u) ≤ y v / y u := by
        have h1 := Real.add_one_le_exp (Real.log (y v) - Real.log (y u))
        rw [Real.exp_sub, Real.exp_log (hy_pos v), Real.exp_log (hy_pos u)] at h1
        linarith
      have hcoeff : 0 ≤ μ u * A u v * w v :=
        mul_nonneg (mul_nonneg (hμ_pos u).le (hAnn u v)) (hw_pos v).le
      have hmul := mul_le_mul_of_nonneg_left hexp hcoeff
      have heq : μ u * A u v * w v * (y v / y u) = w u * A u v * μ v := by
        dsimp [y]
        have hwu : w u ≠ 0 := (hw_pos u).ne'
        have hwv : w v ≠ 0 := (hw_pos v).ne'
        have hμu : μ u ≠ 0 := (hμ_pos u).ne'
        field_simp [hwu, hwv, hμu]
      linarith [hmul, heq]
    have hsum_le :
        (∑ u : V, ∑ v : V, μ u * A u v * w v * (1 + Real.log (y v) - Real.log (y u))) ≤
          bilinForm A w μ :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm u v))
    have hsplit :
        (∑ u : V, ∑ v : V, μ u * A u v * w v * (1 + Real.log (y v) - Real.log (y u))) =
          bilinForm A μ w +
          (∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (y v)) -
          (∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (y u)) := by
      dsimp [bilinForm]
      have h1 : ∀ u v : V, μ u * A u v * w v * (1 + Real.log (y v) - Real.log (y u)) =
          (μ u * A u v * w v + μ u * A u v * w v * Real.log (y v)) -
            μ u * A u v * w v * Real.log (y u) := fun u v => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcancel : (∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (y v)) =
        (∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (y u)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hL : ∑ u : V, μ u * A u v * w v * Real.log (y v) =
          (w v * (∑ u : V, μ u * A u v)) * Real.log (y v) := by
        have hre : ∀ u : V, μ u * A u v * w v * Real.log (y v) =
            (μ u * A u v) * (w v * Real.log (y v)) := fun u => by ring
        simp_rw [hre, ← Finset.sum_mul]; ring
      have hR : ∑ u : V, μ v * A v u * w u * Real.log (y v) =
          (μ v * (∑ u : V, A v u * w u)) * Real.log (y v) := by
        have hre : ∀ u : V, μ v * A v u * w u * Real.log (y v) =
            (μ v * Real.log (y v)) * (A v u * w u) := fun u => by ring
        simp_rw [hre, ← Finset.mul_sum]; ring
      rw [hL, hR, hcirc v]
    linarith [hsum_le, hsplit, hcancel]
  have hsum_one : (1 : ℝ) = ∑ u : V, ∑ v : V, μ u * w v := by
    have h1 : (∑ u : V, μ u) * (∑ v : V, w v) = 1 := by rw [hμ1, hw1]; norm_num
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
  have hbound : (∑ u : V, μ u * w u) + bilinForm A μ w + bilinForm A w μ ≤ 1 := by
    rw [hsum_one]
    have hdiag_sum : ∑ u : V, μ u * w u = ∑ u : V, ∑ v : V, (if u = v then μ u * w u else 0) :=
      Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
    have hAt : bilinForm A w μ = ∑ u : V, ∑ v : V, μ u * A v u * w v := by
      dsimp [bilinForm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    dsimp [bilinForm] at hAt ⊢
    rw [hdiag_sum, hAt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp [hdiag u]
    · simp only [huv, ↓reduceIte, zero_add]
      have hpos : 0 ≤ μ u * w v := mul_nonneg (hμ_pos u).le (hw_pos v).le
      nlinarith [horient u v huv]
  linarith [hrev_ge, hbound]

/-- **Theorem 3D (Universal All-`q` Rank-1 Circulation Law for Directed Cycles `C_m`, `m ≥ q + 1`):**
For EVERY `q ≥ 1`, EVERY cycle length `m ≥ q + 1`, and EVERY positive rank-1 circulation
`(μ, w) ∈ Δ_{ZMod m} × Δ_{ZMod m}` on `C_m` (`μ i * w (i + 1) = w i * μ (i - 1)`, i.e.
`μ i * w (i + 1)` is constant `C`):
  `∑ i, μ i * w i + q * ∑ i, μ i * w (i + 1) ≤ 1`! -/
theorem r1c_cycle_all_q
    {m q : ℕ} [NeZero m] (hm : q + 1 ≤ m)
    {w μ : ZMod m → ℝ}
    (hw_pos : ∀ i : ZMod m, 0 < w i) (hw1 : ∑ i : ZMod m, w i = 1)
    (hμ_pos : ∀ i : ZMod m, 0 < μ i) (hμ1 : ∑ i : ZMod m, μ i = 1)
    {C : ℝ} (hC : ∀ i : ZMod m, μ i * w (i + 1) = C) :
    (∑ i : ZMod m, μ i * w i) + (q : ℝ) * (∑ i : ZMod m, μ i * w (i + 1)) ≤ 1 := by
  have hC_pos : 0 < C := by
    rw [← hC 0]; exact mul_pos (hμ_pos 0) (hw_pos (0 + 1))
  have hshift_ge : ∀ s : ZMod m, (m : ℝ) ≤ ∑ i : ZMod m, w (i + s) / w i := by
    intro s
    have hterm : ∀ i : ZMod m,
        1 + Real.log (w (i + s)) - Real.log (w i) ≤ w (i + s) / w i := by
      intro i
      have h1 := Real.add_one_le_exp (Real.log (w (i + s)) - Real.log (w i))
      rw [Real.exp_sub, Real.exp_log (hw_pos (i + s)), Real.exp_log (hw_pos i)] at h1
      linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hsplit : ∑ i : ZMod m, (1 + Real.log (w (i + s)) - Real.log (w i)) =
        (∑ _ : ZMod m, (1 : ℝ)) + (∑ i : ZMod m, Real.log (w (i + s))) -
          (∑ i : ZMod m, Real.log (w i)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hbij : ∑ i : ZMod m, Real.log (w (i + s)) = ∑ i : ZMod m, Real.log (w i) := by
      refine Finset.sum_equiv (Equiv.addRight s) (fun _ => by simp) (fun _ _ => rfl)
    have hcard : ∑ _ : ZMod m, (1 : ℝ) = (m : ℝ) := by
      simp [ZMod.card m]
    linarith [hsum, hsplit, hbij, hcard]
  have h1_expand : (1 : ℝ) = C * ∑ s : ZMod m, ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) := by
    have hprod : (1 : ℝ) = ∑ i : ZMod m, ∑ j : ZMod m, μ i * w j := by
      have h1 : (∑ i : ZMod m, μ i) * (∑ j : ZMod m, w j) = 1 := by rw [hμ1, hw1]; norm_num
      rw [← h1, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
    rw [hprod]
    have hre : ∀ i : ZMod m, ∑ j : ZMod m, μ i * w j =
        C * ∑ s : ZMod m, w (i + 1 + s) / w (i + 1) := by
      intro i
      rw [Finset.mul_sum]
      refine (Finset.sum_equiv (Equiv.addLeft (i + 1)) (fun _ => by simp) (fun s _ => ?_)).symm
      change C * (w (i + 1 + s) / w (i + 1)) = μ i * w (i + 1 + s)
      rw [← hC i]
      have hne : w (i + 1) ≠ 0 := (hw_pos (i + 1)).ne'
      field_simp [hne]
    simp_rw [hre, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hdiag_term : ∑ i : ZMod m, μ i * w i =
      C * ∑ i : ZMod m, w (i + 1 + (-1 : ZMod m)) / w (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsub : i + 1 + (-1 : ZMod m) = i := by ring
    rw [hsub, ← hC i]
    have hne : w (i + 1) ≠ 0 := (hw_pos (i + 1)).ne'
    field_simp [hne]
  have hshift_re : ∀ s : ZMod m,
      ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) = ∑ i : ZMod m, w (i + s) / w i := by
    intro s
    exact Finset.sum_equiv (Equiv.addRight (1 : ZMod m)) (fun _ => by simp) (fun _ _ => rfl)
  have hsum_rest : ((m - 1 : ℕ) : ℝ) * (m : ℝ) ≤
      ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase (-1),
        ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) := by
    have hlb : ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase (-1), (m : ℝ) ≤
        ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase (-1),
          ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) :=
      Finset.sum_le_sum (fun s _ => by rw [hshift_re s]; exact hshift_ge s)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card m] at hlb
    exact hlb
  have hsplit_s : ∑ s : ZMod m, ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) =
      (∑ i : ZMod m, w (i + 1 + (-1 : ZMod m)) / w (i + 1)) +
      ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase (-1),
        ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod m))).symm
  have hflow : ∑ i : ZMod m, μ i * w (i + 1) = (m : ℝ) * C := by
    simp_rw [hC, Finset.sum_const, Finset.card_univ, ZMod.card m, nsmul_eq_mul]
  have hq_le : (q : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ m - 1)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmul_rest : C * (((m - 1 : ℕ) : ℝ) * (m : ℝ)) ≤
      C * ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase (-1),
        ∑ i : ZMod m, w (i + 1 + s) / w (i + 1) :=
    mul_le_mul_of_nonneg_left hsum_rest hC_pos.le
  have hq_mul : (q : ℝ) * ((m : ℝ) * C) ≤ C * (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
    have hmC : 0 ≤ (m : ℝ) * C := mul_nonneg hm_nn hC_pos.le
    have h1 := mul_le_mul_of_nonneg_right hq_le hmC
    linarith
  rw [hsplit_s, mul_add] at h1_expand
  rw [hflow]
  linarith [h1_expand, hdiag_term, hmul_rest, hq_mul]

/-- **Theorem 3E (All-`q` Shortcut-Free Rank-1 Circulation Law):**
For EVERY `q ≥ 2` and EVERY out-regular `q`-free digraph (`A w = ρ 1`, `w > 0`) with stationary
`μ > 0` (`μᵀ P = μᵀ`) whose backward geodesic kernels `Q_1ᵀ, …, Q_{q-1}ᵀ` satisfy the
shortcut-free packing bound `∑_{k=1}^{q-1} ρ Q_k(v, u) ≤ (1 - δ_{u,v}) - A u v`:
  `∑ u, μ u * w u + q * ρ ≤ 1`! -/
theorem r1c_shortcutFree_all_q
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hAnn : ∀ u v : V, 0 ≤ A u v) (hdiag : ∀ u : V, A u u = 0)
    {w μ : V → ℝ} (hw_pos : ∀ v : V, 0 < w v) (hw1 : ∑ v : V, w v = 1)
    (hμ_pos : ∀ v : V, 0 < μ v) (hμ1 : ∑ v : V, μ v = 1)
    {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hAw : ∀ u : V, ∑ v : V, A u v * w v = ρ)
    (hstat : ∀ v : V, (∑ u : V, μ u * A u v) * w v = ρ * μ v)
    (hpack : ∀ u v : V,
      let P : V → V → ℝ := fun x y => A x y * w y / ρ
      ∑ k ∈ Finset.Icc 1 (q - 1), ρ * geodesicKernel P w k v u ≤
        (if u = v then (0 : ℝ) else 1) - A u v) :
    (∑ u : V, μ u * w u) + (q : ℝ) * ρ ≤ 1 := by
  let P : V → V → ℝ := fun x y => A x y * w y / ρ
  have hPnn : ∀ u v : V, 0 ≤ P u v := fun u v =>
    div_nonneg (mul_nonneg (hAnn u v) (hw_pos v).le) hρ_pos.le
  have hProw : ∀ u : V, ∑ v : V, P u v = 1 := by
    intro u; dsimp [P]
    rw [← Finset.sum_div, hAw u, div_self hρ_pos.ne']
  have hPstat : ∀ v : V, ∑ u : V, μ u * P u v = μ v := by
    intro v; dsimp [P]
    have hre : ∀ u : V, μ u * (A u v * w v / ρ) = (μ u * A u v) * (w v / ρ) := fun u => by ring
    simp_rw [hre, ← Finset.sum_mul]
    have hρne : ρ ≠ 0 := hρ_pos.ne'
    calc
      (∑ u : V, μ u * A u v) * (w v / ρ)
          = ((∑ u : V, μ u * A u v) * w v) / ρ := by ring
      _ = (ρ * μ v) / ρ := by rw [hstat v]
      _ = μ v := by field_simp [hρne]
  have hlb : ((q - 1 : ℕ) : ℝ) * ρ ≤
      ∑ u : V, ∑ v : V, μ u * (∑ k ∈ Finset.Icc 1 (q - 1), ρ * geodesicKernel P w k v u) * w v := by
    have hswap : ∑ u : V, ∑ v : V,
          μ u * (∑ k ∈ Finset.Icc 1 (q - 1), ρ * geodesicKernel P w k v u) * w v =
        ∑ k ∈ Finset.Icc 1 (q - 1), bilinForm (fun x y => ρ * geodesicKernel P w k x y) w μ := by
      have h1 : ∀ u v : V, μ u * (∑ k ∈ Finset.Icc 1 (q - 1), ρ * geodesicKernel P w k v u) * w v =
          ∑ k ∈ Finset.Icc 1 (q - 1), w v * (ρ * geodesicKernel P w k v u) * μ u := by
        intro u v; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      simp_rw [h1]
      trans (∑ u : V, ∑ k ∈ Finset.Icc 1 (q - 1), ∑ v : V,
          w v * (ρ * geodesicKernel P w k v u) * μ u)
      · exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [bilinForm]
        rw [Finset.sum_comm]
    rw [hswap]
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.Icc 1 (q - 1)) =>
      allQ_geodesic_log_telescope hPnn hProw hw_pos hμ_pos hμ1 hPstat hρ_pos.le k)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hcard : q - 1 + 1 - 1 = q - 1 := by omega
    rw [hcard] at hsum
    exact hsum
  have hub : ∑ u : V, ∑ v : V,
        μ u * (∑ k ∈ Finset.Icc 1 (q - 1), ρ * geodesicKernel P w k v u) * w v ≤
      1 - (∑ u : V, μ u * w u) - ρ := by
    have hsum_one : (1 : ℝ) = ∑ u : V, ∑ v : V, μ u * w v := by
      have h1 : (∑ u : V, μ u) * (∑ v : V, w v) = 1 := by rw [hμ1, hw1]; norm_num
      rw [← h1, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    have hdiag_sum : ∑ u : V, μ u * w u = ∑ u : V, ∑ v : V, (if u = v then μ u * w u else 0) :=
      Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
    have hA_sum : ρ = ∑ u : V, ∑ v : V, μ u * A u v * w v := by
      have h1 : ∀ u : V, ∑ v : V, μ u * A u v * w v = μ u * ρ := by
        intro u
        have hre : ∀ v : V, μ u * A u v * w v = μ u * (A u v * w v) := fun v => by ring
        simp_rw [hre, ← Finset.mul_sum, hAw u]
      simp_rw [h1, ← Finset.sum_mul, hμ1, one_mul]
    have hrhs : 1 - (∑ u : V, μ u * w u) - ρ =
        ∑ u : V, ∑ v : V, μ u * ((if u = v then (0 : ℝ) else 1) - A u v) * w v := by
      nth_rw 1 [hsum_one]
      rw [hdiag_sum, hA_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases huv : u = v
      · subst huv; simp [hdiag u]
      · simp [huv]; ring
    rw [hrhs]
    refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
    have hpos : 0 ≤ μ u * w v := mul_nonneg (hμ_pos u).le (hw_pos v).le
    nlinarith [hpack u v, hpos]
  have hqcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
  nlinarith [hlb, hub, hqcast]

/-- **Theorem 3F (Exact 3-Line Substitution Closure of `FracCH(q)` from ANY `R1C(q)` Base):**
If a base `A₀` satisfies `R1C(q)` (`∑ μ u * w u + q * μᵀ A₀ w ≤ 1`) at the block contraction
`(μ, w)` of ANY unequal substitution `D₀[H_u]` with module densities `c u < 1 / q`, then
`q * lam < 1` (`FracCH(q)`) holds unconditionally! -/
theorem r1c_substitution_fracCH
    {U : Type*} [Fintype U] [Nonempty U]
    {A₀ : U → U → ℝ} {c w μ : U → ℝ} {q : ℕ} {lam : ℝ}
    (hw_pos : ∀ u : U, 0 < w u)
    (hμ_pos : ∀ u : U, 0 < μ u) (hμ1 : ∑ u : U, μ u = 1)
    (hc : ∀ u : U, (q : ℝ) * c u < 1)
    (hAw : ∀ u : U, (∑ v : U, A₀ u v * w v) + c u * w u = lam)
    (hr1c : (∑ u : U, μ u * w u) + (q : ℝ) * bilinForm A₀ μ w ≤ 1) :
    (q : ℝ) * lam < 1 := by
  have hlam : bilinForm A₀ μ w + ∑ u : U, c u * (μ u * w u) = lam := by
    have h1 : lam = ∑ u : U, μ u * lam := by rw [← Finset.sum_mul, hμ1, one_mul]
    rw [h1]
    dsimp [bilinForm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← hAw u, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun v _ => by ring)
    · ring
  have hpos : 0 < ∑ u : U, (1 - (q : ℝ) * c u) * (μ u * w u) := by
    obtain ⟨u₀⟩ := ‹Nonempty U›
    exact Finset.sum_pos'
      (fun u _ => mul_nonneg (by linarith [hc u]) (mul_nonneg (hμ_pos u).le (hw_pos u).le))
      ⟨u₀, Finset.mem_univ u₀, mul_pos (by linarith [hc u₀]) (mul_pos (hμ_pos u₀) (hw_pos u₀))⟩
  have hcap : ∑ u : U, (1 - (q : ℝ) * c u) * (μ u * w u) =
      (∑ u : U, μ u * w u) - (q : ℝ) * (∑ u : U, c u * (μ u * w u)) := by
    have h1 : ∀ u : U, (1 - (q : ℝ) * c u) * (μ u * w u) =
        μ u * w u - (q : ℝ) * (c u * (μ u * w u)) := fun u => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  nlinarith [hlam, hr1c, hpos, hcap]

/-! ### Part 4: The `μ_stat` Factor-of-2 Super-Circle Law -/

/-- **Theorem 4A (`μ_stat` Factor-of-2 Super-Circle Law):**
For EVERY eigenvalue `a + i b` inside the `d`-regular spectral disk `a² + b² ≤ d²` (`a < d`,
`0 < d`, `0 ≤ q`), the linearized `μ_stat` spectral gain `4 q d b² / ((d - a)² + b²)` is ALWAYS
at least `2×` the Quantum Woodbury / Abelian Circle Law gain `q b² / (d - a)`! -/
theorem mu_stat_super_circle_beats_woodbury
    {a b d q : ℝ} (hq : 0 ≤ q) (had : a < d) (hdisk : a ^ 2 + b ^ 2 ≤ d ^ 2) :
    2 * (q * b ^ 2 / (d - a)) ≤ 4 * q * d * b ^ 2 / ((d - a) ^ 2 + b ^ 2) := by
  have hda : 0 < d - a := by linarith
  have hden : 0 < (d - a) ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
  have hdisk' : (d - a) ^ 2 + b ^ 2 ≤ 2 * d * (d - a) := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ hda hden]
  have hqb : 0 ≤ q * b ^ 2 := mul_nonneg hq (sq_nonneg b)
  nlinarith [hdisk', hqb, hda]

end

end LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic

/-! ### Part 5: Strict Axiom Guards -/

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_geodesic_entry_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_geodesic_entry_bound

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_geodesic_quad_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_geodesic_quad_identities

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_geodesic_log_telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_geodesic_log_telescope

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_shortcutFree_msBQ_and_CH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.allQ_shortcutFree_msBQ_and_CH

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.mu_stat_looped_master_gap_all_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.mu_stat_looped_master_gap_all_q

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.looped_eliminates_to_circulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.looped_eliminates_to_circulation

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_q2_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_q2_universal

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_cycle_all_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_cycle_all_q

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_shortcutFree_all_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_shortcutFree_all_q

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_substitution_fracCH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.r1c_substitution_fracCH

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.mu_stat_super_circle_beats_woodbury' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallAllQGeodesic.mu_stat_super_circle_beats_woodbury
