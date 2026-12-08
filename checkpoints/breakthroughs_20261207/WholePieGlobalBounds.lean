import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Whole-Pie Global Circulation, Entropy, Quadratic, and Tournament Bounds

Self-contained, zero-table, scale-invariant global all-`r` / all-`q` theorems
(strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact Global Forward–Backward Log-Weight Identity (`forward_backward_log_weight_identity`)**:
   For EVERY finite digraph `A`, EVERY `w ≥ 0` with `c x := (Aw)_x > 0`, and EVERY stationary
   distribution `μ` of the `w`-weighted walk `P x y = A_{xy} w_y / c x`, letting
   `p z s := μ s * P s z / μ z` be the time-reversed kernel and
   `wtilde z s := w s / (A^T w)_z` be the normalized in-weight distribution:
     `∑ z ∈ supp μ, μ z * log (A^T w)_z = ∑ x ∈ supp μ, μ x * log (A w)_x + ∑ z ∈ supp μ, μ z * D_KL(p_z ‖ wtilde_z)`.
   Immediate strict sharpening of `T1` (`geometric_mean_t1`):
     `∑ x ∈ supp μ, μ x * log (A w)_x ≤ ∑ z ∈ supp μ, μ z * log (A^T w)_z`.
2. **Exact Pythagorean Bregman Decomposition of `T1` (`t1_pythagorean_bregman_decomposition`)**:
   With `Φ(t) := t - 1 - log t ≥ 0` (`bregmanPhi_nonneg`):
     `μ^T A^T w = 1 + ∑_{μ_x > 0} μ_x log c_x + ∑_{μ_z > 0} μ_z Φ((A^T w)_z) + ∑_{μ_z > 0} μ_z D_KL(p_z ‖ wtilde_z)`.
3. **Global `HALF A`, `HALF B`, and All-`q` `Log-UC_k` Reductions to `CH(3, ∀r)` & `CH(q, ∀r)`**:
   - `half_a_implies_uc2_cum` & `half_b_implies_uc2_cum`:
     Either `1 ≤ E_μ[log c + Φ(A^T w) + B^T w]` (`HALF A`) or `1 ≤ E_μ[log(A^T w) + B^T w]` (`HALF B`)
     immediately implies cumulative `UC_2` (`2 ≤ μ^T (A + B)^T w`).
   - `log_uc_k_implies_uc_k`: `log k ≤ E_μ[log(B_{≤k}^T w)]` implies `k ≤ μ^T B_{≤k}^T w` (closing all `CH(q, ∀r)`).
4. **Exact Equalizer (`Aw = 1`) & `r`-Out-Regular Walk-Quadratic Power Identities**:
   - `exact_eq_walk_quad_eq_chiSq`: when `Aw = 1`, `μ^T A μ = ∑_{w_z > 0} μ_z^2 / w_z` (EXACT!).
   - `out_regular_matPow_quad_identity`: when every vertex has out-degree `r`,
     `μ^T A^k μ = r^k * ∑_z μ_z^2` for EVERY `k : ℕ`!
5. **Exact Tournament `Log-Dom`, Domination Poset, and Small-Domination (`|D_z| ≤ 3`) `UC_2` Closure**:
   - `tournament_cum_cancellation`: `(A^T w)_z + (B^T w)_z = W - w_z - w(D_z)` identically.
   - `tournament_domOutN_trans` & `tournament_inWeight_mono_domOutN`:
     domination `x ∈ D_z` is a strict partial order and `x ∈ D_z → (A^T w)_z + w_z ≤ (A^T w)_x`.
   - `tournament_pointwise_log_dom`:
     `-(d_z / 2 - log (1 + d_z / 2)) ≤ log c_z + (B^T w)_z - 1` at EVERY vertex `z`.
   - `tournament_small_dom_pointwise_log_add_secondIn`:
     whenever `(D_z).card ≤ 3`, `1 ≤ log c_z + (B^T w)_z` holds POINTWISE!
   - `tournament_small_dom_uc2_cum`:
     **UNCONDITIONAL `UC_2`, `HALF A`, and `HALF B`** for EVERY finite tournament with `∀ z, (D_z).card ≤ 3`
     (in particular EVERY finite tournament on `≤ 6` vertices, including `T6_HAND_KILLER`, with arbitrary slack `Aw ≥ 1`!).
   - `tournament_kl_dom_implies_uc2_cum`:
     Master Tournament `UC_2` Reduction: `∑ μ_z Φ_log(d_z / 2) ≤ KL_1 → 2 ≤ μ^T (A + B)^T w`.
6. **Global `CBQ` (Circulation-Balanced Quadratic Seymour), Eulerian Average Seymour, All-`q` Shortcut-Free `CBQ_k` & `CH(q, ∀r)`, and All-`q` OAI Pruning Seed Preservation**:
   - `tournament_balanced_weights_cbq`:
     On EVERY finite tournament with `Aw = A^T w`, `w_z > 0 → D_z = ∅`, and `w^T B w = w^T A w` identically!
   - `ttf_cbq_and_eulerian_average_seymour`:
     On EVERY finite TTF oriented graph with `Aw = A^T w`:
     BOTH Bregman-sharpened `H1` (`w^T A w ≤ ∑_{x→y} w_x w_y (c_y / c_x) ≤ w^T B w`) AND `CBQ` (`w^T A w ≤ w^T B w`),
     plus Unweighted Eulerian TTF Average Seymour (`∑ d^+(x) ≤ ∑ d^{++}(x)`).
   - `shortcut_free_all_q_cbq` & `eulerian_shortcut_free_ch_all_q`:
     On EVERY finite `k`-free shortcut-free digraph with `Aw = A^T w`:
     per-shell `w^T A w ≤ w^T W^{(j)} w` (`1 ≤ j ≤ k`), cumulative `k * w^T A w ≤ w^T B_{≤k} w`,
     and **ALL-`q` `CH(q, ∀r)` (`q * r + 1 ≤ |V|`)** for EVERY Eulerian `q`-free shortcut-free digraph!
   - `all_q_pruning_seed_preservation`:
     On EVERY `q`-free digraph (`q ≥ 2`) and ANY split `q₁ + q₂ = q + 1`, the multi-step ball seed
     `(leftBall A q₁ v, rightBall A q₂ v)` has intersection `{v}`, no backward arcs `Q_v → P_v`,
     and is compatible with ANY OAI `PruningResult` output `(R', C')` — plus `q`-freeness is preserved
     by arbitrary independent-set blowups (`qFree_blowup`).
7. **Eulerian `Δ ≤ 2` Average Seymour (with TTs), Tournament Fisher `S2-CH_2`, & Tournament Domination-Poset `UC_2` Closure**:
   - `eulerian_maxDeg2_average_seymour`:
     On EVERY finite Eulerian oriented graph with `Δ ≤ 2` (and ARBITRARY transitive triangles!):
     `∑ x, (outN A x).card ≤ ∑ x, (univ.filter (fun z => Second A x z)).card`.
   - `tournament_fisher_s2_ch2`:
     On EVERY finite tournament `T`, EVERY Fisher lottery `π ≥ 0` (`A^T π ≤ A π`) satisfies `S2-CH_2`:
     `∀ u, 2 * (A^T π)_u ≤ (A π)_u + (B^T π)_u` (with surplus `≥ π(D_u)`!).
   - `tournament_dom_poset_sum_bound` & `tournament_large_dom_uc2_cum`:
     Exact decomposition `(A^T w)_x = w(P_x) + (Bw)_x`, domination-poset monotonicity
     `∑ μ_z d_z + ∑ μ_z w_z (d_z / c_z) ≤ ∑ μ_x w(P_x) ≤ ∑ μ_x (A^T w)_x`,
     and unconditional `UC_2` for ALL finite tournaments whenever `2 ≤ ∑ μ_z d_z`!
8. **Global Non-Regular All-`q` `S2-CH_k`, `Geom-S2-CH_2`, & All-`q` `CH(q, ∀r)` for Shortcut-Free Digraphs**:
   - `ttf_geom_and_linear_s2_ch2`:
     On EVERY finite TTF oriented graph `A` and EVERY `w ≥ 0` (with stationary `μ` when `Aw > 0`):
     `∃ v, (Aw)_v^2 ≤ (A^T w)_v * (Bw)_v ∧ 2 * (Aw)_v ≤ (A^T w)_v + (Bw)_v` (`Geom-S2-CH_2` & `S2-CH_2`!).
   - `shortcut_free_all_q_s2_chk` & `shortcut_free_nonregular_ch_all_q`:
     On EVERY finite `k`-free shortcut-free digraph `A` and EVERY `w ≥ 0`:
     `∃ v, k * (Aw)_v ≤ (A^T w)_v + ∑_{2 ≤ j ≤ k} s_j(v)` (all-`q` weighted `S2-CH_k`!),
     and **ALL-`q` `CH(q, ∀r)` (`q * r + 1 ≤ |V|`)** for EVERY `q`-free shortcut-free digraph
     with arbitrary non-regular out-degrees `∀ x, r ≤ d^+(x)` (ZERO Eulerian/regularity assumption)!
   - `maxOutDeg2_s2_ch2` & `maxOutDeg2_ch3`:
     Unweighted `S2-CH_2` (`∃ v, 2 * d^+(v) ≤ d^-(v) + d^{++}(v)`) for EVERY finite oriented graph
     with `Δ^+ ≤ 2` (WITH ARBITRARY TRANSITIVE TRIANGLES!), and its 1-line `3`-free `r = 2` corollary (`7 ≤ |V|`).
   - `eulerian_maxDeg2_log_cbq`:
     **`Log-CBQ`** (`0 ≤ ∑_{d^+(x) > 0} d^+(x) * log(d^{++}(x) / d^+(x))`) for EVERY finite Eulerian
     oriented graph with `Δ ≤ 2` (WITH ARBITRARY TRANSITIVE TRIANGLES!), tight at `x → {y₁, y₂} → z`!
   - `tournament_pointwise_bounded_defect`:
     Universal bounded tournament defect: for EVERY finite tournament with `Aw ≥ 1` and EVERY `z`,
     `-logDefectPhi (max 0 (1 - u_z)) ≤ log c_z + u_z - 1` (bounded below by `-(1 - log 2)` even for huge `d_z`!).
-/

namespace LeanCH.Breakthroughs20261207.WholePieGlobalBounds

open scoped BigOperators
open Finset Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-! ## Section 1: Core Definitions -/

/-- Oriented graph: loopless and asymmetric. -/
def IsOriented (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y → ¬ A y x)

/-- Tournament: oriented and complete (`x ≠ y → A x y ∨ A y x`). -/
def IsTournament (A : V → V → Prop) : Prop :=
  IsOriented A ∧ ∀ x y, x ≠ y → A x y ∨ A y x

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

/-- Bregman / KL scalar potential `Φ(t) = t - 1 - log t` (`≥ 0` for `t > 0`). -/
def bregmanPhi (t : ℝ) : ℝ := t - 1 - Real.log t

/-- Shifted log defect `Φ_log(t) = t - log (1 + t)` (`= Φ(1 + t) ≥ 0` for `t ≥ 0`). -/
def logDefectPhi (t : ℝ) : ℝ := t - Real.log (1 + t)

/-- Time-reversed transition probability `p_z(s) = μ_s * P(s, z) / μ_z`. -/
def revKernel (A : V → V → Prop) (w μ : V → ℝ) (z s : V) : ℝ :=
  if 0 < μ z then μ s * wWalk A w s z / μ z else 0

/-- Backward KL divergence at vertex `z`:
`D_KL(p_z ‖ wtilde_z) = ∑_{s ∈ inN A z, p_z(s) > 0} p_z(s) * log (p_z(s) / (w_s / (A^T w)_z))`. -/
def backwardKL (A : V → V → Prop) (w μ : V → ℝ) (z : V) : ℝ :=
  ∑ s ∈ inN A z,
    if 0 < revKernel A w μ z s then
      revKernel A w μ z s * Real.log (revKernel A w μ z s / (w s / inWeight A w z))
    else 0

/-- Support finset of a nonnegative vector `μ`. -/
def suppSet (μ : V → ℝ) : Finset V :=
  univ.filter (fun x => 0 < μ x)

/-- Real adjacency matrix `adjMat A x y = if A x y then 1 else 0`. -/
def adjMat (A : V → V → Prop) (x y : V) : ℝ :=
  if A x y then 1 else 0

/-- Matrix power `M^k` of a real matrix `M : V → V → ℝ`. -/
def matPow (M : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, z => ∑ y, matPow M k x y * M y z

/-! ## Section 2: Elementary Helpers -/

private lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by simp [hp]

private lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by simp [hp]

lemma bregmanPhi_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ bregmanPhi t := by
  unfold bregmanPhi
  have h := Real.log_le_sub_one_of_pos ht
  linarith

lemma logDefectPhi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ logDefectPhi t := by
  unfold logDefectPhi
  have hpos : 0 < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

private lemma wWalk_nonneg (A : V → V → Prop) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, 0 < outWeight A w x) (x y : V) : 0 ≤ wWalk A w x y := by
  unfold wWalk
  split
  · exact div_nonneg (hw y) (hc x).le
  · exact le_rfl

private lemma wWalk_row_sum (A : V → V → Prop) {w : V → ℝ}
    (hc : ∀ x, 0 < outWeight A w x) (x : V) : ∑ y, wWalk A w x y = 1 := by
  unfold wWalk
  rw [← sum_filter]
  change (∑ y ∈ outN A x, w y / outWeight A w x) = 1
  rw [← sum_div]
  exact div_self (hc x).ne'

private lemma stationary_supp_w_pos {A : V → V → Prop} {w μ : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hstat : IsStationary (wWalk A w) μ) {y : V} (hμy : 0 < μ y) :
    0 < w y := by
  by_contra! hle
  have hwy0 : w y = 0 := le_antisymm hle (hw y)
  have hzero : ∑ x, μ x * wWalk A w x y = 0 :=
    sum_eq_zero (fun x _ => by unfold wWalk; simp [hwy0])
  linarith [hstat.balance y]

private lemma stationary_supp_inWeight_pos {A : V → V → Prop} {w μ : V → ℝ}
    (hw : ∀ x, 0 ≤ w x)
    (hstat : IsStationary (wWalk A w) μ) {z : V} (hμz : 0 < μ z) :
    0 < inWeight A w z := by
  have hbal := hstat.balance z
  have hex : ∃ s ∈ univ, 0 < μ s * wWalk A w s z := by
    by_contra! hall
    have hle : ∑ s, μ s * wWalk A w s z ≤ 0 := sum_nonpos (fun s hs => hall s hs)
    linarith
  obtain ⟨s, _, hspos⟩ := hex
  have hμs : 0 < μ s := by
    by_contra! hle
    have h0 : μ s = 0 := le_antisymm hle (hstat.nonneg s)
    simp [h0] at hspos
  have hAsz : A s z := by
    by_contra hnot
    unfold wWalk at hspos
    simp [hnot] at hspos
  have hws : 0 < w s := stationary_supp_w_pos hw hstat hμs
  have hmem : s ∈ inN A z := mem_filter.mpr ⟨mem_univ s, hAsz⟩
  exact lt_of_lt_of_le hws (single_le_sum (fun x _ => hw x) hmem)

/-! ## Section 3: Exact Global Forward–Backward Log-Weight Identity & Pythagorean `T1` -/

/-- Nonnegativity of `backwardKL` at every vertex `z` in `suppSet μ`. -/
theorem backwardKL_nonneg (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) {z : V} (hμz : 0 < μ z) :
    0 ≤ backwardKL A w μ z := by
  have hATpos : 0 < inWeight A w z := stationary_supp_inWeight_pos hw hstat hμz
  have hPnn := wWalk_nonneg A hw hc
  have hpt : ∀ s ∈ inN A z,
      (revKernel A w μ z s - w s / inWeight A w z) ≤
        if 0 < revKernel A w μ z s then
          revKernel A w μ z s * Real.log (revKernel A w μ z s / (w s / inWeight A w z))
        else 0 := by
    intro s hs
    have hAsz : A s z := (mem_filter.mp hs).2
    by_cases hp : 0 < revKernel A w μ z s
    · rw [ite_eq_left hp]
      have hμs : 0 < μ s := by
        by_contra! hle
        have h0 : μ s = 0 := le_antisymm hle (hstat.nonneg s)
        simp [revKernel, h0] at hp
      have hws : 0 < w s := stationary_supp_w_pos hw hstat hμs
      have hq : 0 < w s / inWeight A w z := div_pos hws hATpos
      have hratio : 0 < (w s / inWeight A w z) / revKernel A w μ z s := div_pos hq hp
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hinv : Real.log ((w s / inWeight A w z) / revKernel A w μ z s) =
          -Real.log (revKernel A w μ z s / (w s / inWeight A w z)) := by
        rw [Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']; ring
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hsim : revKernel A w μ z s * ((w s / inWeight A w z) / revKernel A w μ z s - 1) =
          w s / inWeight A w z - revKernel A w μ z s := by
        field_simp [hp.ne']
      linarith
    · rw [ite_eq_right hp]
      have hp0 : revKernel A w μ z s = 0 := by
        have hnn : 0 ≤ revKernel A w μ z s := by
          unfold revKernel; rw [ite_eq_left hμz]
          exact div_nonneg (mul_nonneg (hstat.nonneg s) (hPnn s z)) hμz.le
        exact le_antisymm (not_lt.mp hp) hnn
      rw [hp0, zero_sub]
      exact neg_nonpos.mpr (div_nonneg (hw s) hATpos.le)
  have hsum_le := sum_le_sum hpt
  have hrev_sum : ∑ s ∈ inN A z, revKernel A w μ z s = 1 := by
    unfold revKernel
    simp_rw [ite_eq_left hμz, ← sum_div]
    have hnum : ∑ s ∈ inN A z, μ s * wWalk A w s z = μ z := by
      rw [← hstat.balance z]
      unfold inN; rw [sum_filter]
      refine sum_congr rfl (fun s _ => ?_)
      by_cases hAsz : A s z
      · rw [ite_eq_left hAsz]
      · rw [ite_eq_right hAsz]; unfold wWalk; simp [hAsz]
    rw [hnum, div_self hμz.ne']
  have hq_sum : ∑ s ∈ inN A z, w s / inWeight A w z = 1 := by
    rw [← sum_div]; exact div_self hATpos.ne'
  rw [sum_sub_distrib, hrev_sum, hq_sum, sub_self] at hsum_le
  exact hsum_le

/-- **Theorem 1 (`forward_backward_log_weight_identity`)**:
For EVERY finite digraph `A`, EVERY `w ≥ 0` with `(Aw)_x > 0` everywhere, and EVERY stationary
distribution `μ` of `wWalk A w`:
  `∑ z ∈ suppSet μ, μ z * log (A^T w)_z = (∑ x ∈ suppSet μ, μ x * log (Aw)_x) + ∑ z ∈ suppSet μ, μ z * backwardKL A w μ z`. -/
theorem forward_backward_log_weight_identity (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    ∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z) =
      (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
      ∑ z ∈ suppSet μ, μ z * backwardKL A w μ z := by
  have hPnn := wWalk_nonneg A hw hc
  have hProw := wWalk_row_sum A hc
  let F : V → V → ℝ := fun s z => μ s * wWalk A w s z
  let φ : V → ℝ := fun x => if 0 < μ x ∧ 0 < w x then Real.log (μ x / w x) else 0
  -- Expand `μ z * backwardKL A w μ z` as a sum over `s ∈ univ`:
  have hkl_expand : ∀ z ∈ suppSet μ,
      μ z * backwardKL A w μ z =
        ∑ s, if 0 < F s z then
          F s z * (Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z)
        else 0 := by
    intro z hz
    have hμz : 0 < μ z := (mem_filter.mp hz).2
    have hwz : 0 < w z := stationary_supp_w_pos hw hstat hμz
    have hATpos : 0 < inWeight A w z := stationary_supp_inWeight_pos hw hstat hμz
    unfold backwardKL
    rw [mul_sum]
    unfold inN
    rw [sum_filter]
    refine sum_congr rfl (fun s _ => ?_)
    by_cases hAsz : A s z
    · rw [ite_eq_left hAsz]
      have hrev_eq : revKernel A w μ z s = F s z / μ z := by
        unfold revKernel; rw [ite_eq_left hμz]
      by_cases hF : 0 < F s z
      · have hp : 0 < revKernel A w μ z s := by rw [hrev_eq]; exact div_pos hF hμz
        rw [ite_eq_left hp, ite_eq_left hF, hrev_eq]
        have hμs : 0 < μ s := by
          by_contra! hle
          have h0 : μ s = 0 := le_antisymm hle (hstat.nonneg s)
          simp [F, h0] at hF
        have hws : 0 < w s := stationary_supp_w_pos hw hstat hμs
        have hcs : 0 < outWeight A w s := hc s
        have hφs : φ s = Real.log (μ s / w s) := ite_eq_left ⟨hμs, hws⟩
        have hφz : φ z = Real.log (μ z / w z) := ite_eq_left ⟨hμz, hwz⟩
        have hratio_eq :
            (F s z / μ z) / (w s / inWeight A w z) =
              (inWeight A w z / outWeight A w s) * ((μ s / w s) / (μ z / w z)) := by
          simp only [F, wWalk, ite_eq_left hAsz]
          field_simp [hμz.ne', hws.ne', hcs.ne', hATpos.ne', hwz.ne']
        have hlog_eq :
            Real.log ((F s z / μ z) / (w s / inWeight A w z)) =
              Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z := by
          rw [hratio_eq, Real.log_mul (div_pos hATpos hcs).ne'
            (div_pos (div_pos hμs hws) (div_pos hμz hwz)).ne',
            Real.log_div hATpos.ne' hcs.ne',
            Real.log_div (div_pos hμs hws).ne' (div_pos hμz hwz).ne', hφs, hφz]
          ring
        rw [hlog_eq]
        field_simp [hμz.ne']
      · have hnp : ¬ (0 < revKernel A w μ z s) := by
          rw [hrev_eq]; intro hpos
          have hFpos : 0 < F s z := by
            have := mul_pos hpos hμz
            rwa [div_mul_cancel₀ _ hμz.ne'] at this
          exact hF hFpos
        rw [ite_eq_right hnp, ite_eq_right hF, mul_zero]
    · rw [ite_eq_right hAsz]
      have hF0 : F s z = 0 := by simp [F, wWalk, hAsz]
      rw [ite_eq_right (by linarith : ¬ (0 < F s z))]
  -- Also note `F s z = 0` whenever `z ∉ suppSet μ`:
  have hF_zero_outside : ∀ z ∉ suppSet μ, ∀ s, F s z = 0 := by
    intro z hz s
    have hμz0 : μ z = 0 := le_antisymm (not_lt.mp (fun h => hz (mem_filter.mpr ⟨mem_univ z, h⟩))) (hstat.nonneg z)
    have hle : F s z ≤ ∑ u, F u z :=
      single_le_sum (fun u _ => mul_nonneg (hstat.nonneg u) (hPnn u z)) (mem_univ s)
    rw [show ∑ u, F u z = μ z from hstat.balance z, hμz0] at hle
    exact le_antisymm hle (mul_nonneg (hstat.nonneg s) (hPnn s z))
  -- Rewrite the full sum over `z ∈ suppSet μ` as a double sum over `univ × univ`:
  have htot :
      ∑ z ∈ suppSet μ, μ z * backwardKL A w μ z =
        ∑ z, ∑ s, F s z * (Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z) := by
    rw [sum_congr rfl hkl_expand]
    have hsupp_eq :
        ∑ z ∈ suppSet μ, ∑ s,
          (if 0 < F s z then F s z * (Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z) else 0) =
        ∑ z, ∑ s, F s z * (Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z) := by
      unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases hμz : 0 < μ z
      · rw [ite_eq_left hμz]
        refine sum_congr rfl (fun s _ => ?_)
        by_cases hF : 0 < F s z
        · rw [ite_eq_left hF]
        · have hF0 : F s z = 0 := le_antisymm (not_lt.mp hF) (mul_nonneg (hstat.nonneg s) (hPnn s z))
          rw [ite_eq_right hF, hF0, zero_mul]
      · rw [ite_eq_right hμz]
        symm
        refine sum_eq_zero (fun s _ => ?_)
        have hF0 := hF_zero_outside z (fun h => hμz (mem_filter.mp h).2) s
        simp [hF0]
    exact hsupp_eq
  -- Split the double sum into four telescoping pieces:
  have h4 :
      (∑ z, ∑ s, F s z * (Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z)) =
        (∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z)) -
        (∑ s ∈ suppSet μ, μ s * Real.log (outWeight A w s)) := by
    have hsplit : ∀ z s,
        F s z * (Real.log (inWeight A w z) - Real.log (outWeight A w s) + φ s - φ z) =
          F s z * Real.log (inWeight A w z) - F s z * Real.log (outWeight A w s) +
          F s z * φ s - F s z * φ z := fun z s => by ring
    simp_rw [hsplit]
    simp only [sum_sub_distrib, sum_add_distrib]
    have h1 : (∑ z, ∑ s, F s z * Real.log (inWeight A w z)) =
        ∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z) := by
      have hrow : ∀ z, ∑ s, F s z * Real.log (inWeight A w z) = μ z * Real.log (inWeight A w z) := fun z => by
        rw [← sum_mul]; exact congrArg (· * _) (hstat.balance z)
      simp_rw [hrow]; unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases hμz : 0 < μ z
      · rw [ite_eq_left hμz]
      · have h0 : μ z = 0 := le_antisymm (not_lt.mp hμz) (hstat.nonneg z)
        rw [ite_eq_right hμz, h0, zero_mul]
    have h2 : (∑ z, ∑ s, F s z * Real.log (outWeight A w s)) =
        ∑ s ∈ suppSet μ, μ s * Real.log (outWeight A w s) := by
      rw [sum_comm]
      have hcol : ∀ s, ∑ z, F s z * Real.log (outWeight A w s) = μ s * Real.log (outWeight A w s) := fun s => by
        rw [← sum_mul]
        have hs : ∑ z, F s z = μ s := by dsimp only [F]; rw [← mul_sum, hProw s, mul_one]
        rw [hs]
      simp_rw [hcol]; unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun s _ => ?_)
      by_cases hμs : 0 < μ s
      · rw [ite_eq_left hμs]
      · have h0 : μ s = 0 := le_antisymm (not_lt.mp hμs) (hstat.nonneg s)
        rw [ite_eq_right hμs, h0, zero_mul]
    have h3 : (∑ z, ∑ s, F s z * φ s) = ∑ s, μ s * φ s := by
      rw [sum_comm]
      refine sum_congr rfl (fun s _ => ?_)
      rw [← sum_mul]
      have hs : ∑ z, F s z = μ s := by dsimp only [F]; rw [← mul_sum, hProw s, mul_one]
      rw [hs]
    have h4' : (∑ z, ∑ s, F s z * φ z) = ∑ z, μ z * φ z := by
      refine sum_congr rfl (fun z _ => ?_)
      rw [← sum_mul]; exact congrArg (· * _) (hstat.balance z)
    rw [h1, h2, h3, h4']; ring
  linarith

/-- **Corollary (`geometric_mean_t1`)**:
Strict geometric-mean sharpening of `T1` for EVERY finite digraph `A`:
  `∑ x ∈ suppSet μ, μ x * log (Aw)_x ≤ ∑ z ∈ suppSet μ, μ z * log (A^T w)_z`. -/
theorem geometric_mean_t1 (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    ∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x) ≤
      ∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z) := by
  have hid := forward_backward_log_weight_identity A w μ hw hc hstat
  have hnn : 0 ≤ ∑ z ∈ suppSet μ, μ z * backwardKL A w μ z :=
    sum_nonneg (fun z hz => mul_nonneg (hstat.nonneg z) (backwardKL_nonneg A w μ hw hc hstat (mem_filter.mp hz).2))
  linarith

/-- **Theorem 2 (`t1_pythagorean_bregman_decomposition`)**:
Exact Pythagorean Bregman decomposition of `T1` on EVERY finite digraph `A`:
  `∑ z, μ z * (A^T w)_z = 1 + ∑_{μ_x > 0} μ_x log c_x + ∑_{μ_z > 0} μ_z Φ((A^T w)_z) + ∑_{μ_z > 0} μ_z D_KL(p_z ‖ wtilde_z)`,
with both `Φ((A^T w)_z) ≥ 0` and `D_KL(p_z ‖ wtilde_z) ≥ 0` at every `z ∈ suppSet μ`. -/
theorem t1_pythagorean_bregman_decomposition (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    (∑ z, μ z * inWeight A w z =
      1 + (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
      (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
      (∑ z ∈ suppSet μ, μ z * backwardKL A w μ z)) ∧
    (∀ z ∈ suppSet μ, 0 ≤ bregmanPhi (inWeight A w z)) ∧
    (∀ z ∈ suppSet μ, 0 ≤ backwardKL A w μ z) := by
  have hid := forward_backward_log_weight_identity A w μ hw hc hstat
  have hμ_supp_sum : ∑ z ∈ suppSet μ, μ z = 1 := by
    rw [← hstat.sum_one]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · rw [ite_eq_right hμz]; exact (le_antisymm (not_lt.mp hμz) (hstat.nonneg z)).symm
  have hAT_supp : ∑ z, μ z * inWeight A w z = ∑ z ∈ suppSet μ, μ z * inWeight A w z := by
    unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · have h0 : μ z = 0 := le_antisymm (not_lt.mp hμz) (hstat.nonneg z)
      rw [ite_eq_right hμz, h0, zero_mul]
  have hphi_expand :
      ∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z) =
        (∑ z ∈ suppSet μ, μ z * inWeight A w z) - 1 -
        (∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z)) := by
    unfold bregmanPhi
    have hsplit : ∀ z, μ z * (inWeight A w z - 1 - Real.log (inWeight A w z)) =
        μ z * inWeight A w z - μ z - μ z * Real.log (inWeight A w z) := fun z => by ring
    simp_rw [hsplit, sum_sub_distrib, hμ_supp_sum]
  refine ⟨by linarith, fun z hz => bregmanPhi_nonneg (stationary_supp_inWeight_pos hw hstat (mem_filter.mp hz).2),
    fun z hz => backwardKL_nonneg A w μ hw hc hstat (mem_filter.mp hz).2⟩

/-! ## Section 4: `HALF A`, `HALF B`, and All-`q` `Log-UC_k` Reductions -/

/-- **Theorem 3a (`half_a_implies_uc2_cum`)**:
`HALF A` (`1 ≤ E_μ[log c + Φ(A^T w) + B^T w]`) implies cumulative `UC_2` (`2 ≤ μ^T (A + B)^T w`). -/
theorem half_a_implies_uc2_cum (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ)
    (hA : 1 ≤ (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
              (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
              (∑ z, μ z * secondInWeight A w z)) :
    2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
  obtain ⟨hdec, _, hkl⟩ := t1_pythagorean_bregman_decomposition A w μ hw hc hstat
  have hkl_nn : 0 ≤ ∑ z ∈ suppSet μ, μ z * backwardKL A w μ z :=
    sum_nonneg (fun z hz => mul_nonneg (hstat.nonneg z) (hkl z hz))
  have hsplit : ∑ z, μ z * (inWeight A w z + secondInWeight A w z) =
      (∑ z, μ z * inWeight A w z) + (∑ z, μ z * secondInWeight A w z) := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
  linarith

/-- **Theorem 3b (`half_b_implies_uc2_cum`)**:
`HALF B` (`1 ≤ E_μ[log (A^T w) + B^T w]`) implies cumulative `UC_2` (`2 ≤ μ^T (A + B)^T w`). -/
theorem half_b_implies_uc2_cum (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ)
    (hB : 1 ≤ (∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z)) +
              (∑ z, μ z * secondInWeight A w z)) :
    2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
  obtain ⟨hdec, hphi, _⟩ := t1_pythagorean_bregman_decomposition A w μ hw hc hstat
  have hid := forward_backward_log_weight_identity A w μ hw hc hstat
  have hphi_nn : 0 ≤ ∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z) :=
    sum_nonneg (fun z hz => mul_nonneg (hstat.nonneg z) (hphi z hz))
  have hsplit : ∑ z, μ z * (inWeight A w z + secondInWeight A w z) =
      (∑ z, μ z * inWeight A w z) + (∑ z, μ z * secondInWeight A w z) := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
  linarith

/-- **Theorem 3c (`log_avg_implies_linear_avg` — All-`q` `Log-UC_k ⟹ UC_k`)**:
For ANY nonnegative function `f : V → ℝ` positive on `suppSet μ` and any `c > 0`,
`log c ≤ ∑_{z ∈ suppSet μ} μ_z log (f z)` implies `c ≤ ∑_z μ_z * f z`.
In particular, `Log-UC_k` (`log k ≤ E_μ[log(B_{≤k}^T w)]`) implies `UC_k` (`k ≤ μ^T B_{≤k}^T w`)! -/
theorem log_avg_implies_linear_avg (μ f : V → ℝ) (c : ℝ) (hc : 0 < c)
    (hμnn : ∀ z, 0 ≤ μ z) (hμsum : ∑ z, μ z = 1)
    (hfpos : ∀ z ∈ suppSet μ, 0 < f z)
    (hlog : Real.log c ≤ ∑ z ∈ suppSet μ, μ z * Real.log (f z)) :
    c ≤ ∑ z, μ z * f z := by
  have hpt : ∀ z ∈ suppSet μ,
      μ z * (1 + Real.log (f z) - Real.log c) ≤ μ z * (f z / c) := by
    intro z hz
    have hf := hfpos z hz
    have hdiv : 0 < f z / c := div_pos hf hc
    have hle := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div hf.ne' hc.ne'] at hle
    exact mul_le_mul_of_nonneg_left (by linarith) (hμnn z)
  have hsum := sum_le_sum hpt
  have hμ_supp : ∑ z ∈ suppSet μ, μ z = 1 := by
    rw [← hμsum]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · rw [ite_eq_right hμz]; exact (le_antisymm (not_lt.mp hμz) (hμnn z)).symm
  have hlhs : ∑ z ∈ suppSet μ, μ z * (1 + Real.log (f z) - Real.log c) =
      1 + (∑ z ∈ suppSet μ, μ z * Real.log (f z)) - Real.log c := by
    have h1 : ∀ z, μ z * (1 + Real.log (f z) - Real.log c) =
        μ z + μ z * Real.log (f z) - μ z * Real.log c := fun z => by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← sum_mul, hμ_supp, one_mul]
  have hrhs : ∑ z ∈ suppSet μ, μ z * (f z / c) = (∑ z, μ z * f z) / c := by
    have hfull : ∑ z ∈ suppSet μ, μ z * f z = ∑ z, μ z * f z := by
      unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases hμz : 0 < μ z
      · rw [ite_eq_left hμz]
      · have h0 : μ z = 0 := le_antisymm (not_lt.mp hμz) (hμnn z)
        rw [ite_eq_right hμz, h0, zero_mul]
    rw [← hfull, sum_div]
    exact sum_congr rfl (fun z _ => by ring)
  rw [hlhs, hrhs] at hsum
  have h1le : 1 ≤ (∑ z, μ z * f z) / c := by linarith
  exact (one_le_div hc).mp h1le

/-! ## Section 5: Exact Equalizer (`Aw = 1`) & `r`-Out-Regular Walk-Quadratic Power Identities -/

/-- **Theorem 4a (`exact_eq_walk_quad_eq_chiSq`)**:
Whenever `Aw = 1` EXACTLY (covering every `r`-out-regular digraph via `w ≡ 1/r` and every equalizer!),
the quadratic form `μ^T A μ` equals `∑_{w_z > 0} μ_z^2 / w_z` IDENTICALLY! -/
theorem exact_eq_walk_quad_eq_chiSq (A : V → V → Prop) (w μ : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (heq : ∀ x, outWeight A w x = 1)
    (hstat : IsStationary (wWalk A w) μ) :
    (∑ x, ∑ z, if A x z then μ x * μ z else 0) =
      ∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z := by
  have hbal_eq : ∀ z, μ z = w z * ∑ x, if A x z then μ x else 0 := by
    intro z
    rw [← hstat.balance z, mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    unfold wWalk
    by_cases hAxz : A x z
    · rw [ite_eq_left hAxz, ite_eq_left hAxz, heq x, div_one]; ring
    · rw [ite_eq_right hAxz, ite_eq_right hAxz]; ring
  rw [sum_comm]
  have hfilt : (∑ z ∈ univ.filter (fun z => 0 < w z), (μ z) ^ 2 / w z) =
      ∑ z, if 0 < w z then (μ z) ^ 2 / w z else 0 := sum_filter _ _
  rw [hfilt]
  refine sum_congr rfl (fun z _ => ?_)
  by_cases hwz : 0 < w z
  · rw [ite_eq_left hwz]
    have h1 := hbal_eq z
    have hsum_eq : (∑ x, if A x z then μ x * μ z else 0) =
        μ z * ∑ x, if A x z then μ x else 0 := by
      rw [mul_sum]; refine sum_congr rfl (fun x _ => by split <;> ring)
    rw [hsum_eq]
    have h2 : (∑ x, if A x z then μ x else (0 : ℝ)) = μ z / w z := by
      rw [eq_div_iff hwz.ne']; linarith
    rw [h2]; ring
  · rw [ite_eq_right hwz]
    have hw0 : w z = 0 := le_antisymm (not_lt.mp hwz) (hw z)
    have hμ0 : μ z = 0 := by rw [hbal_eq z, hw0, zero_mul]
    refine sum_eq_zero (fun x _ => by split <;> simp [hμ0])

/-- **Theorem 4b (`out_regular_matPow_quad_identity`)**:
On EVERY `r`-out-regular digraph (`∀ x, (outN A x).card = r`, `r ≥ 1`), for EVERY stationary
distribution `μ` of the simple random walk (`w ≡ 1/r`) and EVERY `k : ℕ`:
  `μ^T A^k μ = r^k * ∑_z (μ z)^2`. -/
theorem out_regular_matPow_quad_identity (A : V → V → Prop) (r : ℕ) (hr : 1 ≤ r)
    (hreg : ∀ x, (outN A x).card = r) (μ : V → ℝ)
    (hstat : IsStationary (wWalk A (fun _ => (1 : ℝ) / (r : ℝ))) μ) :
    ∀ k : ℕ, ∑ x, ∑ z, μ x * matPow (adjMat A) k x z * μ z =
      ((r : ℝ) ^ k) * ∑ z, (μ z) ^ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hceq : ∀ x, outWeight A (fun _ => (1 : ℝ) / (r : ℝ)) x = 1 := by
    intro x; unfold outWeight
    rw [sum_const, hreg x, nsmul_eq_mul, mul_one_div, div_self hrpos.ne']
  -- Left eigenvector equation: `∑ x, μ x * adjMat A x z = r * μ z`
  have heig : ∀ z, ∑ x, μ x * adjMat A x z = (r : ℝ) * μ z := by
    intro z
    have hbal := hstat.balance z
    have hmul : (r : ℝ) * ∑ x, μ x * wWalk A (fun _ => (1 : ℝ) / (r : ℝ)) x z = (r : ℝ) * μ z := by
      rw [hbal]
    rw [mul_sum] at hmul
    rw [← hmul]
    refine sum_congr rfl (fun x _ => ?_)
    unfold wWalk adjMat
    by_cases hAxz : A x z
    · rw [ite_eq_left hAxz, ite_eq_left hAxz, hceq x, div_one]
      field_simp [hrpos.ne']
    · rw [ite_eq_right hAxz, ite_eq_right hAxz]; ring
  -- Induction on `k`: `∑ x, μ x * matPow (adjMat A) k x z = r^k * μ z`
  have hpow_eig : ∀ k z, ∑ x, μ x * matPow (adjMat A) k x z = (r : ℝ) ^ k * μ z := by
    intro k
    induction k with
    | zero =>
        intro z
        simp only [matPow, pow_zero, one_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    | succ k ih =>
        intro z
        simp only [matPow]
        calc
          ∑ x, μ x * ∑ y, matPow (adjMat A) k x y * adjMat A y z
              = ∑ x, ∑ y, (μ x * matPow (adjMat A) k x y) * adjMat A y z :=
                sum_congr rfl (fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun y _ => by ring))
          _ = ∑ y, (∑ x, μ x * matPow (adjMat A) k x y) * adjMat A y z := by
                rw [sum_comm]; exact sum_congr rfl (fun y _ => (sum_mul _ _ _).symm)
          _ = ∑ y, ((r : ℝ) ^ k * μ y) * adjMat A y z :=
                sum_congr rfl (fun y _ => by rw [ih y])
          _ = (r : ℝ) ^ k * ∑ y, μ y * adjMat A y z := by
                rw [mul_sum]; exact sum_congr rfl (fun y _ => by ring)
          _ = (r : ℝ) ^ k * ((r : ℝ) * μ z) := by rw [heig z]
          _ = (r : ℝ) ^ (k + 1) * μ z := by rw [pow_succ]; ring
  intro k
  rw [sum_comm]
  calc
    ∑ z, ∑ x, μ x * matPow (adjMat A) k x z * μ z
        = ∑ z, (∑ x, μ x * matPow (adjMat A) k x z) * μ z :=
          sum_congr rfl (fun z _ => (sum_mul _ _ _).symm)
    _ = ∑ z, ((r : ℝ) ^ k * μ z) * μ z := sum_congr rfl (fun z _ => by rw [hpow_eig k z])
    _ = (r : ℝ) ^ k * ∑ z, (μ z) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl (fun z _ => by ring)

/-! ## Section 6: Exact Tournament `Log-Dom`, Domination Poset & Small-Domination `UC_2` Closure -/

/-- Exact tournament partition: `N^{--}(z) = N^+(z) \ D_z`, so `u_z + d_z = c_z`. -/
private lemma tournament_u_add_d_eq_c (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (z : V) :
    (∀ x, Second A x z ↔ A z x ∧ ¬ (∀ y, A x y → A z y)) ∧
      secondInWeight A w z + domOutWeight A w z = outWeight A w z := by
  have hiff : ∀ x, Second A x z ↔ A z x ∧ ¬ (∀ y, A x y → A z y) := by
    intro x; constructor
    · rintro ⟨hne, hnotxz, y, hxy, hyz⟩
      have hzx : A z x := (ht.2 x z hne).resolve_left hnotxz
      exact ⟨hzx, fun hall => ht.1.2 z y (hall y hxy) hyz⟩
    · rintro ⟨hzx, hnotall⟩
      push Not at hnotall
      obtain ⟨y, hxy, hnotzy⟩ := hnotall
      have hxz : ¬ A x z := ht.1.2 z x hzx
      have hne : x ≠ z := fun h => ht.1.1 z (h ▸ hzx)
      have hyz : A y z := (ht.2 y z (fun h => hxz (h ▸ hxy))).resolve_right hnotzy
      exact ⟨hne, hxz, y, hxy, hyz⟩
  refine ⟨hiff, ?_⟩
  unfold secondInWeight domOutWeight outWeight outN domOutN
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases hzx : A z x
  · by_cases hall : ∀ y, A x y → A z y
    · rw [ite_eq_right (fun h => ((hiff x).mp h).2 hall), ite_eq_left ⟨hzx, hall⟩, ite_eq_left hzx, zero_add]
    · rw [ite_eq_left ((hiff x).mpr ⟨hzx, hall⟩), ite_eq_right (fun h => hall h.2), ite_eq_left hzx, add_zero]
  · rw [ite_eq_right (fun h => hzx ((hiff x).mp h).1), ite_eq_right (fun h => hzx h.1), ite_eq_right hzx, add_zero]

/-- **Theorem 5a (`tournament_cum_cancellation`)**:
On EVERY finite tournament `T`, `c_z` cancels identically:
  `inWeight A w z + secondInWeight A w z = (∑ x, w x) - w z - domOutWeight A w z`. -/
theorem tournament_cum_cancellation (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (z : V) :
    inWeight A w z + secondInWeight A w z = (∑ x, w x) - w z - domOutWeight A w z := by
  have hud := (tournament_u_add_d_eq_c A ht w z).2
  have hpart : w z + inWeight A w z + outWeight A w z = ∑ x, w x := by
    have hpt : ∀ x : V,
        (if x = z then w x else 0) + (if A x z then w x else 0) + (if A z x then w x else 0) = w x := by
      intro x
      by_cases hxz : x = z
      · subst hxz; simp [ht.1.1 x]
      · rcases ht.2 x z hxz with hA | hB
        · simp [hxz, hA, ht.1.2 x z hA]
        · simp [hxz, hB, ht.1.2 z x hB]
    have hsum : (∑ x, ((if x = z then w x else 0) + (if A x z then w x else 0) + (if A z x then w x else 0))) =
        ∑ x, w x := sum_congr rfl (fun x _ => hpt x)
    simp only [sum_add_distrib] at hsum
    have h0 : (∑ x, if x = z then w x else 0) = w z := by simp
    have h1 : (∑ x, if A x z then w x else 0) = inWeight A w z := by
      unfold inWeight inN; rw [← sum_filter]
    have h2 : (∑ x, if A z x then w x else 0) = outWeight A w z := by
      unfold outWeight outN; rw [← sum_filter]
    linarith
  linarith

/-- **Theorem 5b (`tournament_domOutN_poset_and_inWeight_mono`)**:
On EVERY finite tournament `T`:
1. Domination `x ∈ D_z` is a strict partial order (irreflexive, asymmetric, transitive),
2. Every `x ∈ D_z` satisfies `inWeight A w z + w z ≤ inWeight A w x` (when `w ≥ 0`). -/
theorem tournament_domOutN_poset_and_inWeight_mono (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∀ z, z ∉ domOutN A z) ∧
    (∀ z x y, x ∈ domOutN A z → y ∈ domOutN A x → y ∈ domOutN A z) ∧
    (∀ z x, x ∈ domOutN A z → inWeight A w z + w z ≤ inWeight A w x) := by
  refine ⟨fun z hz => ht.1.1 z (mem_filter.mp hz).2.1, ?_, ?_⟩
  · intro z x y hxz hyx
    have hzx : A z x := (mem_filter.mp hxz).2.1
    have hsub_x : ∀ u, A x u → A z u := (mem_filter.mp hxz).2.2
    have hxy : A x y := (mem_filter.mp hyx).2.1
    have hsub_y : ∀ u, A y u → A x u := (mem_filter.mp hyx).2.2
    exact mem_filter.mpr ⟨mem_univ y, hsub_x y hxy, fun u hyu => hsub_x u (hsub_y u hyu)⟩
  · intro z x hxz
    have hzx : A z x := (mem_filter.mp hxz).2.1
    have hsub_x : ∀ u, A x u → A z u := (mem_filter.mp hxz).2.2
    have hsub_in : insert z (inN A z) ⊆ inN A x := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hsz_mem
      · exact mem_filter.mpr ⟨mem_univ s, hzx⟩
      · have hsz : A s z := (mem_filter.mp hsz_mem).2
        have hne : s ≠ x := fun h => ht.1.2 z x hzx (h ▸ hsz)
        have hsx : A s x := (ht.2 s x hne).resolve_right (fun hxs => ht.1.2 s z hsz (hsub_x s hxs))
        exact mem_filter.mpr ⟨mem_univ s, hsx⟩
    have hz_not_in : z ∉ inN A z := fun h => ht.1.1 z (mem_filter.mp h).2
    have hle := sum_le_sum_of_subset_of_nonneg hsub_in (fun s _ _ => hw s)
    rw [sum_insert hz_not_in] at hle
    unfold inWeight
    linarith

/-- Sharp finite-`D` tournament domination law:
`w(D_z) ≤ w(D_z) * u_z + (w(D_z)^2 - ∑_{x ∈ D_z} w_x^2) / 2`. -/
private lemma tournament_sharp_dom_quadratic (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) (z : V) :
    domOutWeight A w z ≤
      domOutWeight A w z * secondInWeight A w z +
        ((domOutWeight A w z) ^ 2 - ∑ x ∈ domOutN A z, (w x) ^ 2) / 2 := by
  set D := domOutN A z
  set wD := domOutWeight A w z
  set u := secondInWeight A w z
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
          by_cases hxy : x = y
          · subst hxy; simp [ht.1.1 x]
          · rcases ht.2 x y hxy with hA | hB
            · simp [hxy, hA, ht.1.2 x y hA]
            · simp [hxy, hB, ht.1.2 y x hB]
        rw [hsplit]
        have her := add_sum_erase D (fun y => w x * w y) hx
        have hite : (∑ y ∈ D, if x = y then 0 else w x * w y) = ∑ y ∈ D.erase x, w x * w y := by
          rw [← add_sum_erase D (fun y => if x = y then 0 else w x * w y) hx]
          simp only [↓reduceIte, zero_add]
          exact sum_congr rfl (fun y hy => ite_eq_right (mem_erase.mp hy).1.symm)
        rw [hite]; linarith [sq (w x)]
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
      rw [sum_comm]; exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by split <;> ring))
    have hmul : (∑ x ∈ D, w x * ∑ y ∈ D, if A x y then w y else 0) =
        ∑ x ∈ D, ∑ y ∈ D, if A x y then w x * w y else 0 :=
      sum_congr rfl (fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun y _ => by split <;> ring))
    linarith
  have hout_le : ∀ x ∈ D, 1 ≤ u + ∑ y ∈ D, if A x y then w y else 0 := by
    intro x hx
    have hsub_z : ∀ y, A x y → A z y := (mem_filter.mp hx).2.2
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
        · have hsec : Second A y z :=
            ((tournament_u_add_d_eq_c A ht w z).1 y).mpr
              ⟨hzy, fun hall => hyD (mem_filter.mpr ⟨mem_univ y, hzy, hall⟩)⟩
          rw [ite_eq_left hsec]
          have hnn : 0 ≤ if y ∈ D ∧ A x y then w y else 0 := by split <;> [exact hw y; exact le_rfl]
          linarith
      · rw [ite_eq_right hxy]
        exact add_nonneg (by split <;> [exact hw y; exact le_rfl]) (by split <;> [exact hw y; exact le_rfl])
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
      have hfeq : univ.filter (fun y => y ∈ D ∧ A x y) = D.filter (fun y => A x y) := by ext y; simp
      rw [hfeq, sum_filter]
    linarith [hc x]
  have hsum := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hout_le x hx) (hw x))
  have hl : ∑ x ∈ D, w x * 1 = wD := by simp [wD, domOutWeight, D]
  have hr : ∑ x ∈ D, w x * (u + ∑ y ∈ D, if A x y then w y else 0) =
      wD * u + ∑ x ∈ D, w x * ∑ y ∈ D, if A x y then w y else 0 := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul]; rfl
  linarith

/-- **Theorem 5c (`tournament_pointwise_log_dom`)**:
For EVERY finite tournament `T`, EVERY `w ≥ 0` with `Aw ≥ 1`, and EVERY vertex `z`:
  `-logDefectPhi (w(D_z) / 2) ≤ log c_z + (B^T w)_z - 1`. -/
theorem tournament_pointwise_log_dom (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) (z : V) :
    -logDefectPhi (domOutWeight A w z / 2) ≤
      Real.log (outWeight A w z) + secondInWeight A w z - 1 := by
  have hud := (tournament_u_add_d_eq_c A ht w z).2
  have hquad := tournament_sharp_dom_quadratic A ht w hw hc z
  have hwDnn : 0 ≤ domOutWeight A w z := sum_nonneg (fun x _ => hw x)
  have hsqnn : 0 ≤ ∑ x ∈ domOutN A z, (w x) ^ 2 := sum_nonneg (fun x _ => sq_nonneg (w x))
  -- From `hquad`, show `1 + w(D_z) / 2 ≤ outWeight A w z`
  have hcle : 1 + domOutWeight A w z / 2 ≤ outWeight A w z := by
    by_cases hwDpos : 0 < domOutWeight A w z
    · have h2 : domOutWeight A w z * 2 ≤ domOutWeight A w z * (2 * secondInWeight A w z + domOutWeight A w z) := by
        nlinarith
      have h3 : 2 ≤ 2 * secondInWeight A w z + domOutWeight A w z := by nlinarith
      linarith
    · have hwD0 : domOutWeight A w z = 0 := le_antisymm (not_lt.mp hwDpos) hwDnn
      linarith [hc z]
  have hlog_mono : Real.log (1 + domOutWeight A w z / 2) ≤ Real.log (outWeight A w z) :=
    Real.log_le_log (by linarith) hcle
  unfold logDefectPhi
  linarith

/-- Elementary inequality `t ≤ log (1 + 2 * t)` for `0 ≤ t ≤ 1`. -/
private lemma le_log_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ Real.log (1 + 2 * t) := by
  have h1 : 1 - t / 6 ≤ Real.exp (-t / 6) := by
    have := Real.add_one_le_exp (-t / 6); linarith
  have hnn : 0 ≤ 1 - t / 6 := by linarith
  have hpow : (1 - t / 6) ^ 6 ≤ Real.exp (-t) := by
    calc
      (1 - t / 6) ^ 6 ≤ (Real.exp (-t / 6)) ^ 6 := pow_le_pow_left₀ hnn h1 6
      _ = Real.exp ((6 : ℕ) * (-t / 6)) := (Real.exp_nat_mul (-t / 6) 6).symm
      _ = Real.exp (-t) := by congr 1; push_cast; ring
  have hpoly : 1 ≤ (1 - t / 6) ^ 6 * (1 + 2 * t) := by
    set u := 1 - t
    have hu0 : 0 ≤ u := by linarith
    have hid : (1 - t / 6) ^ 6 * (1 + 2 * t) - 1 =
        (t / 46656) * (219 + 25219 * u + 15844 * u ^ 2 + 4594 * u ^ 3 +
          719 * u ^ 4 + 59 * u ^ 5 + 2 * u ^ 6) := by
      dsimp only [u]; ring
    have hge0 : 0 ≤ (t / 46656) * (219 + 25219 * u + 15844 * u ^ 2 + 4594 * u ^ 3 +
        719 * u ^ 4 + 59 * u ^ 5 + 2 * u ^ 6) := by positivity
    linarith
  have hexp_le : Real.exp t ≤ 1 + 2 * t := by
    have hmul : 1 ≤ Real.exp (-t) * (1 + 2 * t) := by
      have hpos2 : 0 ≤ 1 + 2 * t := by linarith
      nlinarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos t).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul2
    exact hmul2
  have hlog := Real.log_le_log (Real.exp_pos t) hexp_le
  rwa [Real.log_exp] at hlog

/-- **Theorem 5d (`tournament_small_dom_pointwise_log_add_secondIn`)**:
On EVERY finite tournament `T` with `Aw ≥ 1`, at EVERY vertex `z` with `(domOutN A z).card ≤ 3`:
  `1 ≤ log (outWeight A w z) + secondInWeight A w z` holds POINTWISE! -/
theorem tournament_small_dom_pointwise_log_add_secondIn (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (z : V) (hcard : (domOutN A z).card ≤ 3) :
    1 ≤ Real.log (outWeight A w z) + secondInWeight A w z := by
  have hud := (tournament_u_add_d_eq_c A ht w z).2
  have hquad := tournament_sharp_dom_quadratic A ht w hw hc z
  have hwDnn : 0 ≤ domOutWeight A w z := sum_nonneg (fun x _ => hw x)
  have hunn : 0 ≤ secondInWeight A w z := sum_nonneg (fun x _ => hw x)
  by_cases hu1 : 1 ≤ secondInWeight A w z
  · have hlog0 : 0 ≤ Real.log (outWeight A w z) := Real.log_nonneg (hc z)
    linarith
  · push Not at hu1
    set t := 1 - secondInWeight A w z
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have hwDpos : 0 < domOutWeight A w z := by
      by_contra! hle
      have hwD0 : domOutWeight A w z = 0 := le_antisymm hle hwDnn
      linarith [hc z]
    -- Cauchy-Schwarz on `D = domOutN A z`: `w(D)^2 ≤ |D| * ∑_{x ∈ D} w_x^2 ≤ 3 * ∑ w_x^2`
    have hcs : (domOutWeight A w z) ^ 2 ≤ 3 * ∑ x ∈ domOutN A z, (w x) ^ 2 := by
      have hdiff_nn : 0 ≤ ∑ x ∈ domOutN A z, ∑ y ∈ domOutN A z, (w x - w y) ^ 2 :=
        sum_nonneg (fun x _ => sum_nonneg (fun y _ => sq_nonneg _))
      have hexp : (∑ x ∈ domOutN A z, ∑ y ∈ domOutN A z, (w x - w y) ^ 2) =
          2 * (((domOutN A z).card : ℝ) * ∑ x ∈ domOutN A z, (w x) ^ 2 - (domOutWeight A w z) ^ 2) := by
        have hpt : ∀ x y : V, (w x - w y) ^ 2 = (w x) ^ 2 + (w y) ^ 2 - 2 * (w x * w y) := fun x y => by ring
        simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        have h1 : (∑ x ∈ domOutN A z, ((domOutN A z).card : ℝ) * (w x) ^ 2) =
            ((domOutN A z).card : ℝ) * ∑ x ∈ domOutN A z, (w x) ^ 2 := (mul_sum _ _ _).symm
        have h2 : (∑ x ∈ domOutN A z, w x * ∑ y ∈ domOutN A z, w y) = (domOutWeight A w z) ^ 2 := by
          unfold domOutWeight
          rw [← sum_mul, sq]
        rw [h1, h2]; ring
      have hcard_r : ((domOutN A z).card : ℝ) ≤ 3 := by exact_mod_cast hcard
      have hsq_nn : 0 ≤ ∑ x ∈ domOutN A z, (w x) ^ 2 := sum_nonneg (fun x _ => sq_nonneg (w x))
      nlinarith
    -- Substitute `∑ w_x^2 ≥ wD^2 / 3` into `hquad`: `wD ≤ wD * u + wD^2 / 3`, hence `3 * t ≤ wD`!
    have h3t : 3 * t ≤ domOutWeight A w z := by
      have hmul : domOutWeight A w z * (3 * t) ≤ domOutWeight A w z * domOutWeight A w z := by
        nlinarith
      nlinarith
    have hc_ge : 1 + 2 * t ≤ outWeight A w z := by linarith
    have hlog_ge : t ≤ Real.log (outWeight A w z) :=
      le_trans (le_log_one_add_two_mul ht0 ht1) (Real.log_le_log (by linarith) hc_ge)
    linarith

/-- **Theorem 5e (`tournament_small_dom_uc2_cum` — Unconditional `UC_2`, `HALF A`, `HALF B` for `|D_z| ≤ 3`)**:
For EVERY finite tournament `T` with `∀ z, (domOutN A z).card ≤ 3` (in particular EVERY tournament
on `≤ 6` vertices, including `T6_HAND_KILLER`!), EVERY `w ≥ 0` with `Aw ≥ 1` (arbitrary slack!),
and EVERY stationary `μ` of `wWalk A w`:
  `1 ≤ E_μ[log c + Φ(A^T w) + B^T w]` (`HALF A`),
  `1 ≤ E_μ[log(A^T w) + B^T w]` (`HALF B`), and
  `2 ≤ μ^T (A + B)^T w` (`UC_2`)! -/
theorem tournament_small_dom_uc2_cum (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ)
    (hcard : ∀ z, (domOutN A z).card ≤ 3) :
    1 ≤ (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
        (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
        (∑ z, μ z * secondInWeight A w z) ∧
    1 ≤ (∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z)) +
        (∑ z, μ z * secondInWeight A w z) ∧
    2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
  have hcpos : ∀ x, 0 < outWeight A w x := fun x => lt_of_lt_of_le zero_lt_one (hc x)
  have hμ_supp : ∑ z ∈ suppSet μ, μ z = 1 := by
    rw [← hstat.sum_one]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · rw [ite_eq_right hμz]; exact (le_antisymm (not_lt.mp hμz) (hstat.nonneg z)).symm
  have hB_supp : ∑ z, μ z * secondInWeight A w z = ∑ z ∈ suppSet μ, μ z * secondInWeight A w z := by
    unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · have h0 : μ z = 0 := le_antisymm (not_lt.mp hμz) (hstat.nonneg z)
      rw [ite_eq_right hμz, h0, zero_mul]
  have hlogc_add_B : 1 ≤ (∑ z ∈ suppSet μ, μ z * Real.log (outWeight A w z)) +
      (∑ z, μ z * secondInWeight A w z) := by
    rw [hB_supp, ← sum_add_distrib]
    calc
      1 = ∑ z ∈ suppSet μ, μ z * 1 := by simp [hμ_supp]
      _ ≤ ∑ z ∈ suppSet μ, μ z * (Real.log (outWeight A w z) + secondInWeight A w z) :=
          sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
            (tournament_small_dom_pointwise_log_add_secondIn A ht w hw hc z (hcard z)) (hstat.nonneg z))
      _ = ∑ z ∈ suppSet μ, (μ z * Real.log (outWeight A w z) + μ z * secondInWeight A w z) :=
          sum_congr rfl (fun z _ => by ring)
  obtain ⟨_, hphi, _⟩ := t1_pythagorean_bregman_decomposition A w μ hw hcpos hstat
  have hphi_nn : 0 ≤ ∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z) :=
    sum_nonneg (fun z hz => mul_nonneg (hstat.nonneg z) (hphi z hz))
  have hgeo := geometric_mean_t1 A w μ hw hcpos hstat
  have hA : 1 ≤ (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
      (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
      (∑ z, μ z * secondInWeight A w z) := by linarith
  have hB : 1 ≤ (∑ z ∈ suppSet μ, μ z * Real.log (inWeight A w z)) +
      (∑ z, μ z * secondInWeight A w z) := by linarith
  exact ⟨hA, hB, half_a_implies_uc2_cum A w μ hw hcpos hstat hA⟩

/-- **Theorem 5f (`tournament_kl_dom_implies_uc2_cum` — Master Tournament `UC_2` Reduction)**:
On ANY finite tournament `T` with `Aw ≥ 1`, if the total `T1` Bregman/KL surplus dominates
the quadratic domination defect:
  `∑_{z ∈ suppSet μ} μ_z * Φ_log(w(D_z) / 2) ≤ ∑_{z ∈ suppSet μ} μ_z * (Φ((A^T w)_z) + D_KL(p_z ‖ wtilde_z))`,
then cumulative `UC_2` (`2 ≤ μ^T (A + B)^T w`) holds immediately! -/
theorem tournament_kl_dom_implies_uc2_cum (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ)
    (hkl_dom : ∑ z ∈ suppSet μ, μ z * logDefectPhi (domOutWeight A w z / 2) ≤
      (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
      (∑ z ∈ suppSet μ, μ z * backwardKL A w μ z)) :
    2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z) := by
  have hcpos : ∀ x, 0 < outWeight A w x := fun x => lt_of_lt_of_le zero_lt_one (hc x)
  obtain ⟨hdec, _, _⟩ := t1_pythagorean_bregman_decomposition A w μ hw hcpos hstat
  have hμ_supp : ∑ z ∈ suppSet μ, μ z = 1 := by
    rw [← hstat.sum_one]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · rw [ite_eq_right hμz]; exact (le_antisymm (not_lt.mp hμz) (hstat.nonneg z)).symm
  have hB_supp : ∑ z, μ z * secondInWeight A w z = ∑ z ∈ suppSet μ, μ z * secondInWeight A w z := by
    unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hμz : 0 < μ z
    · rw [ite_eq_left hμz]
    · have h0 : μ z = 0 := le_antisymm (not_lt.mp hμz) (hstat.nonneg z)
      rw [ite_eq_right hμz, h0, zero_mul]
  have hdom_sum :
      1 - ∑ z ∈ suppSet μ, μ z * logDefectPhi (domOutWeight A w z / 2) ≤
        (∑ z ∈ suppSet μ, μ z * Real.log (outWeight A w z)) +
        (∑ z, μ z * secondInWeight A w z) := by
    rw [hB_supp, ← sum_add_distrib]
    have hpt := fun z => tournament_pointwise_log_dom A ht w hw hc z
    have hle := sum_le_sum (fun z (_ : z ∈ suppSet μ) =>
      mul_le_mul_of_nonneg_left (hpt z) (hstat.nonneg z))
    have hl : ∑ z ∈ suppSet μ, μ z * (-logDefectPhi (domOutWeight A w z / 2)) =
        -(∑ z ∈ suppSet μ, μ z * logDefectPhi (domOutWeight A w z / 2)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl (fun z _ => by ring)
    have hr : ∑ z ∈ suppSet μ, μ z * (Real.log (outWeight A w z) + secondInWeight A w z - 1) =
        (∑ z ∈ suppSet μ, (μ z * Real.log (outWeight A w z) + μ z * secondInWeight A w z)) - 1 := by
      have h1 : ∀ z, μ z * (Real.log (outWeight A w z) + secondInWeight A w z - 1) =
          (μ z * Real.log (outWeight A w z) + μ z * secondInWeight A w z) - μ z := fun z => by ring
      simp_rw [h1, sum_sub_distrib, hμ_supp]
    linarith
  have hsplit : ∑ z, μ z * (inWeight A w z + secondInWeight A w z) =
      (∑ z, μ z * inWeight A w z) + (∑ z, μ z * secondInWeight A w z) := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
  linarith

/-! ## Section 6: Global `CBQ`, Eulerian Average Seymour, All-`q` Shortcut-Free `CH(q, ∀r)`, & All-`q` Pruning Seeds -/

/-- Second out-neighborhood weight `(Bw)_x = ∑_{z ∈ N^{++}(x)} w_z`. -/
def secondOutWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => Second A x z), w z

/-- Transitive-triangle-free (TTF) oriented graph: oriented with no `x → y → z` and `x → z`. -/
def IsTTF (A : V → V → Prop) : Prop :=
  IsOriented A ∧ ∀ x y z, A x y → A y z → ¬ A x z

/-- Directed walk of exact step length `j` from `x` to `z`. -/
def HasWalk (A : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, z => x = z
  | j + 1, x, z => ∃ y, HasWalk A j x y ∧ A y z

/-- Exact shortest directed distance `j` from `x` to `z`. -/
def ExactDist (A : V → V → Prop) (j : ℕ) (x z : V) : Prop :=
  HasWalk A j x z ∧ ∀ m, m < j → ¬ HasWalk A m x z

/-- `q`-free digraph: no directed closed walk of length `1 .. q`. -/
def IsQFree (A : V → V → Prop) (q : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ q → ∀ x, ¬ HasWalk A j x x

/-- Shortcut-free up to step `k`: no shorter positive-length walk whenever a length-`j` walk (`j ≤ k`) exists. -/
def IsShortcutFree (A : V → V → Prop) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∀ x z, HasWalk A j x z → ∀ m, 1 ≤ m → m < j → ¬ HasWalk A m x z

/-- Weight of the exact distance-`j` out-shell `N^{(j)}(x)`. -/
def shellOutWeight (A : V → V → Prop) (w : V → ℝ) (j : ℕ) (x : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => ExactDist A j x z), w z

/-- Weight of the cumulative out-ball `B_{≤k}(x) = ⋃_{1 ≤ j ≤ k} N^{(j)}(x)`. -/
def ballOutWeight (A : V → V → Prop) (w : V → ℝ) (k : ℕ) (x : V) : ℝ :=
  ∑ z ∈ univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ k ∧ ExactDist A j x z), w z

/-- Backward ball of radius `< q₁` ending at `v`: `{x | ∃ t < q₁, HasWalk A t x v}`. -/
def leftBall (A : V → V → Prop) (q₁ : ℕ) (v : V) : Finset V :=
  univ.filter (fun x => ∃ t, t < q₁ ∧ HasWalk A t x v)

/-- Forward ball of radius `< q₂` starting at `v`: `{y | ∃ s < q₂, HasWalk A s v y}`. -/
def rightBall (A : V → V → Prop) (q₂ : ℕ) (v : V) : Finset V :=
  univ.filter (fun y => ∃ s, s < q₂ ∧ HasWalk A s v y)

/-- No backward arc from `C` into `R` (`∀ y ∈ C, ∀ x ∈ R, ¬ A y x`). -/
def NoBackArc (A : V → V → Prop) (R C : Finset V) : Prop :=
  ∀ y ∈ C, ∀ x ∈ R, ¬ A y x

/-- Left pruning candidate set `{x | ∀ y ∈ Q, ¬ A y x}`. -/
def leftCandidate (A : V → V → Prop) (Q : Finset V) : Finset V :=
  univ.filter (fun x => ∀ y ∈ Q, ¬ A y x)

/-- Right pruning candidate set `{y | ∀ x ∈ P, ¬ A y x}`. -/
def rightCandidate (A : V → V → Prop) (P : Finset V) : Finset V :=
  univ.filter (fun y => ∀ x ∈ P, ¬ A y x)

private lemma sum_w_secondOut_eq_sum_w_secondIn (A : V → V → Prop) (w : V → ℝ) :
    ∑ x, w x * secondOutWeight A w x = ∑ z, w z * secondInWeight A w z := by
  unfold secondOutWeight secondInWeight
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => sum_congr rfl (fun x _ => ?_))
  split <;> ring

omit [Fintype V] in
private lemma hasWalk_trans (A : V → V → Prop) :
    ∀ {a b : ℕ} {x y z : V}, HasWalk A a x y → HasWalk A b y z → HasWalk A (a + b) x z
  | _, 0, _, _, _, h1, rfl => by simpa using h1
  | a, b + 1, x, y, z, h1, ⟨u, h2, huz⟩ =>
      ⟨u, hasWalk_trans A h1 h2, huz⟩

omit [Fintype V] in
private lemma hasWalk_cons (A : V → V → Prop) {j : ℕ} {x y z : V}
    (hxy : A x y) (hyz : HasWalk A j y z) : HasWalk A (j + 1) x z := by
  have h1 : HasWalk A 1 x y := ⟨x, rfl, hxy⟩
  have h := hasWalk_trans A h1 hyz
  rwa [Nat.add_comm] at h

/-- **Theorem 6a (`tournament_balanced_weights_cbq`)**:
On EVERY finite tournament `T` and EVERY `w ≥ 0` with `Aw = A^T w`:
1. Every vertex `z` with `0 < w z` has EMPTY dominated out-neighborhood (`domOutN A z = ∅`)
   and satisfies `secondInWeight A w z = outWeight A w z`;
2. `w^T B w = w^T A w` identically (`CBQ` holds with exact equality!). -/
theorem tournament_balanced_weights_cbq (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hbal : ∀ x, outWeight A w x = inWeight A w x) :
    (∀ z, 0 < w z → domOutN A z = ∅ ∧ secondInWeight A w z = outWeight A w z) ∧
    ∑ x, w x * secondOutWeight A w x = ∑ x, w x * outWeight A w x := by
  have hdom_empty : ∀ z, 0 < w z → domOutN A z = ∅ := by
    intro z hwz
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hmono := (tournament_domOutN_poset_and_inWeight_mono A ht w hw).2.2 z x hx
    have hsub : outN A x ⊆ outN A z := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hx).2.2 y (mem_filter.mp hy).2⟩
    have hout_le : outWeight A w x ≤ outWeight A w z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw y)
    have hbz := hbal z
    have hbx := hbal x
    linarith
  have hpt : ∀ z, 0 < w z → domOutN A z = ∅ ∧ secondInWeight A w z = outWeight A w z := by
    intro z hwz
    have hemp := hdom_empty z hwz
    have hud := (tournament_u_add_d_eq_c A ht w z).2
    have hd0 : domOutWeight A w z = 0 := by unfold domOutWeight; rw [hemp, sum_empty]
    exact ⟨hemp, by linarith⟩
  refine ⟨hpt, ?_⟩
  rw [sum_w_secondOut_eq_sum_w_secondIn]
  refine sum_congr rfl (fun z _ => ?_)
  by_cases hwz : 0 < w z
  · rw [(hpt z hwz).2]
  · have h0 : w z = 0 := le_antisymm (not_lt.mp hwz) (hw z)
    rw [h0, zero_mul, zero_mul]

/-- Core circulation-Bregman inequality: for ANY digraph `A` and `w ≥ 0` with `Aw = A^T w`,
`∑_{x} w_x * c_x ≤ ∑_{x → y} w_x * w_y * (c_y / c_x)`. -/
private lemma balanced_circulation_ratio_ge (A : V → V → Prop) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hbal : ∀ x, outWeight A w x = inWeight A w x) :
    ∑ x, w x * outWeight A w x ≤
      ∑ x, ∑ y, if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0 := by
  have hpos_of_edge : ∀ x y, A x y → 0 < w x * w y → 0 < outWeight A w x ∧ 0 < outWeight A w y := by
    intro x y hxy hprod
    have hwx : 0 < w x := by
      by_contra! hle
      have : w x = 0 := le_antisymm hle (hw x)
      rw [this, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hwy : 0 < w y := by
      by_contra! hle
      have : w y = 0 := le_antisymm hle (hw y)
      rw [this, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have hcx : w y ≤ outWeight A w x := by
      unfold outWeight
      exact single_le_sum (fun u _ => hw u) (mem_filter.mpr ⟨mem_univ y, hxy⟩)
    have hcy : w x ≤ outWeight A w y := by
      rw [hbal y]
      unfold inWeight
      exact single_le_sum (fun u _ => hw u) (mem_filter.mpr ⟨mem_univ x, hxy⟩)
    exact ⟨lt_of_lt_of_le hwy hcx, lt_of_lt_of_le hwx hcy⟩
  have hpt : ∀ x y : V,
      (if A x y then w x * w y * (Real.log (outWeight A w y) - Real.log (outWeight A w x)) else 0) ≤
      (if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) -
      (if A x y then w x * w y else 0) := by
    intro x y
    by_cases hxy : A x y
    · simp only [hxy, ↓reduceIte]
      by_cases hprod : 0 < w x * w y
      · obtain ⟨hcx, hcy⟩ := hpos_of_edge x y hxy hprod
        have hlog := Real.log_le_sub_one_of_pos (div_pos hcy hcx)
        rw [Real.log_div hcy.ne' hcx.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hprod.le
        linarith
      · have h0 : w x * w y = 0 := le_antisymm (not_lt.mp hprod) (mul_nonneg (hw x) (hw y))
        rw [h0]; simp
    · simp [hxy]
  have hsum :
      (∑ x, ∑ y, if A x y then w x * w y * (Real.log (outWeight A w y) - Real.log (outWeight A w x)) else 0) ≤
      ∑ x, ∑ y, ((if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) -
        (if A x y then w x * w y else 0)) :=
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => hpt x y))
  have hzero :
      (∑ x, ∑ y, if A x y then w x * w y * (Real.log (outWeight A w y) - Real.log (outWeight A w x)) else 0) = 0 := by
    have hsplit : ∀ x y : V,
        (if A x y then w x * w y * (Real.log (outWeight A w y) - Real.log (outWeight A w x)) else 0) =
        (if A x y then w x * w y * Real.log (outWeight A w y) else 0) -
        (if A x y then w x * w y * Real.log (outWeight A w x) else 0) := by
      intro x y; by_cases hxy : A x y <;> simp [hxy, mul_sub]
    simp_rw [hsplit, sum_sub_distrib]
    have h1 : (∑ x, ∑ y, if A x y then w x * w y * Real.log (outWeight A w y) else 0) =
        ∑ y, w y * inWeight A w y * Real.log (outWeight A w y) := by
      rw [sum_comm]
      refine sum_congr rfl (fun y _ => ?_)
      have hfactor : ∀ x : V,
          (if A x y then w x * w y * Real.log (outWeight A w y) else 0) =
          (if A x y then w x else 0) * (w y * Real.log (outWeight A w y)) := by
        intro x; by_cases hxy : A x y <;> simp [hxy]; ring
      simp_rw [hfactor, ← sum_mul]
      have hin : (∑ x, if A x y then w x else 0) = inWeight A w y := by
        unfold inWeight inN; rw [← sum_filter]
      rw [hin]; ring
    have h2 : (∑ x, ∑ y, if A x y then w x * w y * Real.log (outWeight A w x) else 0) =
        ∑ x, w x * outWeight A w x * Real.log (outWeight A w x) := by
      refine sum_congr rfl (fun x _ => ?_)
      have hfactor : ∀ y : V,
          (if A x y then w x * w y * Real.log (outWeight A w x) else 0) =
          (if A x y then w y else 0) * (w x * Real.log (outWeight A w x)) := by
        intro y; by_cases hxy : A x y <;> simp [hxy]; ring
      simp_rw [hfactor, ← sum_mul]
      have hout : (∑ y, if A x y then w y else 0) = outWeight A w x := by
        unfold outWeight outN; rw [← sum_filter]
      rw [hout]; ring
    rw [h1, h2]
    have heq : (∑ y, w y * inWeight A w y * Real.log (outWeight A w y)) =
        ∑ x, w x * outWeight A w x * Real.log (outWeight A w x) :=
      sum_congr rfl (fun x _ => by rw [hbal x])
    linarith
  have hbase : (∑ x, ∑ y, if A x y then w x * w y else 0) = ∑ x, w x * outWeight A w x := by
    refine sum_congr rfl (fun x _ => ?_)
    have hfactor : ∀ y : V, (if A x y then w x * w y else 0) = w x * (if A x y then w y else 0) := by
      intro y; by_cases hxy : A x y <;> simp [hxy]
    simp_rw [hfactor, ← mul_sum]
    congr 1; unfold outWeight outN; rw [← sum_filter]
  simp_rw [sum_sub_distrib] at hsum
  linarith

/-- **Theorem 6b (`ttf_cbq_and_eulerian_average_seymour`)**:
For EVERY finite transitive-triangle-free (TTF) oriented graph `A` and EVERY `w ≥ 0` with `Aw = A^T w`:
1. **Bregman-sharpened `H1`**: `w^T A w ≤ ∑_{x → y} w_x w_y (c_y / c_x) ≤ w^T B w`,
2. **`CBQ`**: `w^T A w ≤ w^T B w`,
3. **Unweighted Eulerian TTF Average Seymour**: if `∀ x, (outN A x).card = (inN A x).card`,
   then `∑ x, (outN A x).card ≤ ∑ x, (univ.filter (fun z => Second A x z)).card`! -/
theorem ttf_cbq_and_eulerian_average_seymour (A : V → V → Prop) (httf : IsTTF A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hbal : ∀ x, outWeight A w x = inWeight A w x) :
    (∑ x, w x * outWeight A w x ≤
      ∑ x, ∑ y, if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) ∧
    ((∑ x, ∑ y, if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) ≤
      ∑ x, w x * secondOutWeight A w x) ∧
    (∑ x, w x * outWeight A w x ≤ ∑ x, w x * secondOutWeight A w x) := by
  have h1 := balanced_circulation_ratio_ge A w hw hbal
  have h2 : ∑ x, ∑ y, (if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) ≤
      ∑ x, w x * secondOutWeight A w x := by
    refine sum_le_sum (fun x _ => ?_)
    have hsub_le : ∀ y, A x y → outWeight A w y ≤ secondOutWeight A w x := by
      intro y hxy
      have hsub : outN A y ⊆ univ.filter (fun z => Second A x z) := by
        intro z hz
        have hyz : A y z := (mem_filter.mp hz).2
        have hne : x ≠ z := fun h => httf.1.2 x y hxy (h ▸ hyz)
        have hnxz : ¬ A x z := httf.2 x y z hxy hyz
        exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y, hxy, hyz⟩
      exact sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
    by_cases hcx : 0 < outWeight A w x
    · have hrow : ∑ y, (if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) ≤
          ∑ y, (if A x y then w x * w y * (secondOutWeight A w x / outWeight A w x) else 0) := by
        refine sum_le_sum (fun y _ => ?_)
        by_cases hxy : A x y
        · simp only [hxy, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hsub_le y hxy) hcx.le) (mul_nonneg (hw x) (hw y))
        · simp [hxy]
      have hcoll : (∑ y, if A x y then w x * w y * (secondOutWeight A w x / outWeight A w x) else 0) =
          w x * secondOutWeight A w x := by
        have hfac : ∀ y : V,
            (if A x y then w x * w y * (secondOutWeight A w x / outWeight A w x) else 0) =
            (if A x y then w y else 0) * (w x * (secondOutWeight A w x / outWeight A w x)) := by
          intro y; by_cases hxy : A x y <;> simp [hxy]; ring
        simp_rw [hfac, ← sum_mul]
        have hout : (∑ y, if A x y then w y else 0) = outWeight A w x := by
          unfold outWeight outN; rw [← sum_filter]
        rw [hout]
        field_simp [hcx.ne']
      linarith
    · have hcx0 : outWeight A w x = 0 := le_antisymm (not_lt.mp hcx) (sum_nonneg (fun y _ => hw y))
      have hl0 : (∑ y, if A x y then w x * w y * (outWeight A w y / outWeight A w x) else 0) = 0 := by
        simp [hcx0]
      have hrnn : 0 ≤ w x * secondOutWeight A w x :=
        mul_nonneg (hw x) (sum_nonneg (fun z _ => hw z))
      linarith
  exact ⟨h1, h2, le_trans h1 h2⟩

/-- Corollary of `ttf_cbq_and_eulerian_average_seymour`: Unweighted Eulerian TTF Average Seymour. -/
theorem eulerian_ttf_average_seymour (A : V → V → Prop) (httf : IsTTF A)
    (heul : ∀ x, (outN A x).card = (inN A x).card) :
    ∑ x, (outN A x).card ≤ ∑ x, (univ.filter (fun z => Second A x z)).card := by
  have hbal : ∀ x, outWeight A (fun _ => (1 : ℝ)) x = inWeight A (fun _ => (1 : ℝ)) x := by
    intro x; unfold outWeight inWeight; simp [heul x]
  have hcbq := (ttf_cbq_and_eulerian_average_seymour A httf (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hbal).2.2
  have hl : (∑ x, (1 : ℝ) * outWeight A (fun _ => (1 : ℝ)) x) = ((∑ x, (outN A x).card : ℕ) : ℝ) := by
    unfold outWeight; simp
  have hr : (∑ x, (1 : ℝ) * secondOutWeight A (fun _ => (1 : ℝ)) x) =
      ((∑ x, (univ.filter (fun z => Second A x z)).card : ℕ) : ℝ) := by
    unfold secondOutWeight; simp
  rw [hl, hr] at hcbq
  exact_mod_cast hcbq

/-- **Theorem 6c (`shortcut_free_all_q_cbq`)**:
On EVERY finite `k`-free shortcut-free digraph `A` and EVERY `w ≥ 0` with `Aw = A^T w`:
1. **Per-shell all-`q` `CBQ`**: for EVERY `1 ≤ j ≤ k`,
   `∑ x, w x * outWeight A w x ≤ ∑ x, w x * shellOutWeight A w j x`,
2. **Cumulative all-`q` `CBQ_k`**:
   `(k : ℝ) * (∑ x, w x * outWeight A w x) ≤ ∑ x, w x * ballOutWeight A w k x`! -/
theorem shortcut_free_all_q_cbq (A : V → V → Prop) (k : ℕ)
    (hqfree : IsQFree A k) (hsf : IsShortcutFree A k)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hbal : ∀ x, outWeight A w x = inWeight A w x) :
    (∀ j, 1 ≤ j → j ≤ k → ∑ x, w x * outWeight A w x ≤ ∑ x, w x * shellOutWeight A w j x) ∧
    ((k : ℝ) * (∑ x, w x * outWeight A w x) ≤ ∑ x, w x * ballOutWeight A w k x) := by
  set S : Finset V := univ.filter (fun x => 0 < w x * outWeight A w x)
  have hmemS_iff : ∀ x, x ∈ S ↔ 0 < w x ∧ 0 < outWeight A w x := by
    intro x; simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have hwx : 0 < w x := by
        by_contra! hle
        have : w x = 0 := le_antisymm hle (hw x)
        rw [this, zero_mul] at h; exact lt_irrefl 0 h
      have hcx : 0 < outWeight A w x := by
        by_contra! hle
        have : outWeight A w x = 0 := le_antisymm hle (sum_nonneg (fun y _ => hw y))
        rw [this, mul_zero] at h; exact lt_irrefl 0 h
      exact ⟨hwx, hcx⟩
    · intro ⟨h1, h2⟩; exact mul_pos h1 h2
  have hedge_S : ∀ x y, A x y → 0 < w x * w y → x ∈ S ∧ y ∈ S := by
    intro x y hxy hprod
    have hwx : 0 < w x := by
      by_contra! hle
      have : w x = 0 := le_antisymm hle (hw x)
      rw [this, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hwy : 0 < w y := by
      by_contra! hle
      have : w y = 0 := le_antisymm hle (hw y)
      rw [this, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have hcx : w y ≤ outWeight A w x := by
      unfold outWeight
      exact single_le_sum (fun u _ => hw u) (mem_filter.mpr ⟨mem_univ y, hxy⟩)
    have hcy : w x ≤ outWeight A w y := by
      rw [hbal y]; unfold inWeight
      exact single_le_sum (fun u _ => hw u) (mem_filter.mpr ⟨mem_univ x, hxy⟩)
    exact ⟨(hmemS_iff x).mpr ⟨hwx, lt_of_lt_of_le hwy hcx⟩,
           (hmemS_iff y).mpr ⟨hwy, lt_of_lt_of_le hwx hcy⟩⟩
  have hstep_shell : ∀ j, 1 ≤ j → j + 1 ≤ k → ∀ x y, A x y →
      shellOutWeight A w j y ≤ shellOutWeight A w (j + 1) x := by
    intro j hj1 hjk x y hxy
    have hsub : univ.filter (fun z => ExactDist A j y z) ⊆
        univ.filter (fun z => ExactDist A (j + 1) x z) := by
      intro z hz
      have hyz : HasWalk A j y z := (mem_filter.mp hz).2.1
      have hxz : HasWalk A (j + 1) x z := hasWalk_cons A hxy hyz
      refine mem_filter.mpr ⟨mem_univ z, hxz, fun m hm hwm => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0
        have heq : x = z := hwm
        subst heq
        exact hqfree (j + 1) (by omega) hjk x hxz
      · exact hsf (j + 1) (by omega) hjk x z hxz m (by omega) hm hwm
    exact sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
  have hshell1 : 1 ≤ k → ∀ x, shellOutWeight A w 1 x = outWeight A w x := by
    intro hk1 x
    unfold shellOutWeight outWeight outN
    refine sum_congr (Finset.ext fun z => ?_) (fun _ _ => rfl)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ExactDist]
    constructor
    · rintro ⟨⟨y, rfl, hyz⟩, _⟩; exact hyz
    · intro hxz
      refine ⟨⟨x, rfl, hxz⟩, fun m hm hwm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      have heq : x = z := hwm
      subst heq
      exact hqfree 1 le_rfl hk1 x ⟨x, rfl, hxz⟩
  have hshell_pos : ∀ j, 1 ≤ j → j ≤ k → ∀ x ∈ S, 0 < shellOutWeight A w j x := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      intro x hx
      by_cases hj0 : j = 0
      · subst hj0
        rw [hshell1 hjk x]
        exact ((hmemS_iff x).mp hx).2
      · have hcx : 0 < outWeight A w x := ((hmemS_iff x).mp hx).2
        have hwx : 0 < w x := ((hmemS_iff x).mp hx).1
        have hex : ∃ y ∈ outN A x, 0 < w y := by
          by_contra! hall
          have hle0 : outWeight A w x ≤ 0 := sum_nonpos (fun y hy => hall y hy)
          linarith
        obtain ⟨y, hy_mem, hwy⟩ := hex
        have hxy : A x y := (mem_filter.mp hy_mem).2
        have hyS : y ∈ S := (hedge_S x y hxy (mul_pos hwx hwy)).2
        have hpos_y : 0 < shellOutWeight A w j y := ih (by omega) (by omega) y hyS
        exact lt_of_lt_of_le hpos_y (hstep_shell j (by omega) hjk x y hxy)
  have hlog_step : ∀ j, 1 ≤ j → j + 1 ≤ k →
      ∑ x ∈ S, (w x * outWeight A w x) * Real.log (shellOutWeight A w j x) ≤
      ∑ x ∈ S, (w x * outWeight A w x) * Real.log (shellOutWeight A w (j + 1) x) := by
    intro j hj1 hjk
    have hrow_out : ∀ x ∈ S, (∑ y ∈ S, if A x y then w x * w y else 0) = w x * outWeight A w x := by
      intro x hx
      have hwx : 0 < w x := ((hmemS_iff x).mp hx).1
      rw [← sum_filter]
      have hsub : S.filter (fun y => A x y) ⊆ outN A x := fun y hy =>
        mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩
      have hzero_diff : ∀ y ∈ outN A x, y ∉ S.filter (fun y => A x y) → w x * w y = 0 := by
        intro y hy hny
        have hxy : A x y := (mem_filter.mp hy).2
        have hnotS : y ∉ S := fun hyS => hny (mem_filter.mpr ⟨hyS, hxy⟩)
        by_contra! hne
        have hpos : 0 < w x * w y := lt_of_le_of_ne (mul_nonneg (hw x) (hw y)) (Ne.symm hne)
        exact hnotS (hedge_S x y hxy hpos).2
      rw [sum_subset hsub hzero_diff, ← mul_sum]; rfl
    have hrow_in : ∀ y ∈ S, (∑ x ∈ S, if A x y then w x * w y else 0) = w y * outWeight A w y := by
      intro y hy
      have hwy : 0 < w y := ((hmemS_iff y).mp hy).1
      rw [hbal y, ← sum_filter]
      have hsub : S.filter (fun x => A x y) ⊆ inN A y := fun x hx =>
        mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
      have hzero_diff : ∀ x ∈ inN A y, x ∉ S.filter (fun x => A x y) → w x * w y = 0 := by
        intro x hx hnx
        have hxy : A x y := (mem_filter.mp hx).2
        have hnotS : x ∉ S := fun hxS => hnx (mem_filter.mpr ⟨hxS, hxy⟩)
        by_contra! hne
        have hpos : 0 < w x * w y := lt_of_le_of_ne (mul_nonneg (hw x) (hw y)) (Ne.symm hne)
        exact hnotS (hedge_S x y hxy hpos).1
      rw [sum_subset hsub hzero_diff]
      have hcomm : (∑ x ∈ inN A y, w x * w y) = w y * ∑ x ∈ inN A y, w x := by
        rw [mul_sum]; exact sum_congr rfl (fun x _ => by ring)
      rw [hcomm]; rfl
    have hL : (∑ y ∈ S, (w y * outWeight A w y) * Real.log (shellOutWeight A w j y)) =
        ∑ x ∈ S, ∑ y ∈ S, if A x y then w x * w y * Real.log (shellOutWeight A w j y) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun y hy => ?_)
      rw [← hrow_in y hy, sum_mul]
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hxy : A x y <;> simp [hxy]
    have hR : (∑ x ∈ S, (w x * outWeight A w x) * Real.log (shellOutWeight A w (j + 1) x)) =
        ∑ x ∈ S, ∑ y ∈ S, if A x y then w x * w y * Real.log (shellOutWeight A w (j + 1) x) else 0 := by
      refine sum_congr rfl (fun x hx => ?_)
      rw [← hrow_out x hx, sum_mul]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases hxy : A x y <;> simp [hxy]
    rw [hL, hR]
    refine sum_le_sum (fun x hx => sum_le_sum (fun y hy => ?_))
    by_cases hxy : A x y
    · simp only [hxy, ↓reduceIte]
      have hpos_y : 0 < shellOutWeight A w j y := hshell_pos j hj1 (by omega) y hy
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos_y (hstep_shell j hj1 hjk x y hxy)) (mul_nonneg (hw x) (hw y))
    · simp [hxy]
  have hlog_ge : ∀ j, 1 ≤ j → j ≤ k →
      ∑ x ∈ S, (w x * outWeight A w x) * Real.log (outWeight A w x) ≤
      ∑ x ∈ S, (w x * outWeight A w x) * Real.log (shellOutWeight A w j x) := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        exact le_of_eq (sum_congr rfl (fun x _ => by rw [hshell1 hjk x]))
      · exact le_trans (ih (by omega) (by omega)) (hlog_step j (by omega) hjk)
  have hpershell : ∀ j, 1 ≤ j → j ≤ k →
      ∑ x, w x * outWeight A w x ≤ ∑ x, w x * shellOutWeight A w j x := by
    intro j hj1 hjk
    have hpt : ∀ x ∈ S,
        (w x * outWeight A w x) * Real.log (shellOutWeight A w j x) -
        (w x * outWeight A w x) * Real.log (outWeight A w x) ≤
        w x * shellOutWeight A w j x - w x * outWeight A w x := by
      intro x hx
      have hwx : 0 < w x := ((hmemS_iff x).mp hx).1
      have hcx : 0 < outWeight A w x := ((hmemS_iff x).mp hx).2
      have hsj : 0 < shellOutWeight A w j x := hshell_pos j hj1 hjk x hx
      have hlog := Real.log_le_sub_one_of_pos (div_pos hsj hcx)
      rw [Real.log_div hsj.ne' hcx.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hwx hcx).le
      have hsimp : (w x * outWeight A w x) * (shellOutWeight A w j x / outWeight A w x - 1) =
          w x * shellOutWeight A w j x - w x * outWeight A w x := by
        field_simp [hcx.ne']
      linarith
    have hsumS := sum_le_sum hpt
    simp_rw [sum_sub_distrib] at hsumS
    have hlogj := hlog_ge j hj1 hjk
    have hS_le : ∑ x ∈ S, w x * outWeight A w x ≤ ∑ x ∈ S, w x * shellOutWeight A w j x := by
      linarith
    have hL_eq : ∑ x, w x * outWeight A w x = ∑ x ∈ S, w x * outWeight A w x := by
      symm
      refine sum_subset (subset_univ S) (fun x _ hxS => ?_)
      have hnn : 0 ≤ w x * outWeight A w x := mul_nonneg (hw x) (sum_nonneg (fun y _ => hw y))
      have hnot : ¬ (0 < w x * outWeight A w x) := fun h => hxS (mem_filter.mpr ⟨mem_univ x, h⟩)
      exact le_antisymm (not_lt.mp hnot) hnn
    have hR_le : ∑ x ∈ S, w x * shellOutWeight A w j x ≤ ∑ x, w x * shellOutWeight A w j x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun x _ _ => mul_nonneg (hw x) (sum_nonneg (fun z _ => hw z)))
    linarith
  refine ⟨hpershell, ?_⟩
  have hball_eq : ∀ x, ballOutWeight A w k x = ∑ j ∈ Icc 1 k, shellOutWeight A w j x := by
    intro x
    unfold ballOutWeight shellOutWeight
    rw [← sum_biUnion]
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext z; simp [and_assoc]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hzi hzj
      have hi := (mem_filter.mp hzi).2
      have hj := (mem_filter.mp hzj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hj.2 i hlt hi.1
      · exact hi.2 j hgt hj.1
  calc
    (k : ℝ) * (∑ x, w x * outWeight A w x)
        = ∑ _j ∈ Icc 1 k, ∑ x, w x * outWeight A w x := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ ∑ j ∈ Icc 1 k, ∑ x, w x * shellOutWeight A w j x :=
          sum_le_sum (fun j hj => hpershell j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    _ = ∑ x, ∑ j ∈ Icc 1 k, w x * shellOutWeight A w j x := sum_comm
    _ = ∑ x, w x * ballOutWeight A w k x :=
          sum_congr rfl (fun x _ => by rw [← mul_sum, hball_eq x])

/-- **Corollary (`eulerian_shortcut_free_ch_all_q`)**:
**ALL-`q` Caccetta–Häggkvist `CH(q, ∀r)` for EVERY Eulerian `q`-free shortcut-free digraph!**
For ANY `q ≥ 2`, ANY finite `q`-free digraph `A` that is shortcut-free up to `q - 1`, and ANY
Eulerian degree condition `∀ x, (outN A x).card = (inN A x).card` with minimum out-degree `r`:
  `q * r + 1 ≤ Fintype.card V` (whenever `Nonempty V`)! -/
theorem eulerian_shortcut_free_ch_all_q (A : V → V → Prop) (q r : ℕ) [Nonempty V]
    (hq : 2 ≤ q) (hqfree : IsQFree A q) (hsf : IsShortcutFree A (q - 1))
    (heul : ∀ x, (outN A x).card = (inN A x).card)
    (hmin : ∀ x, r ≤ (outN A x).card) :
    q * r + 1 ≤ Fintype.card V := by
  have hqfree' : IsQFree A (q - 1) := fun j hj1 hjk => hqfree j hj1 (by omega)
  have hbal : ∀ x, outWeight A (fun _ => (1 : ℝ)) x = inWeight A (fun _ => (1 : ℝ)) x := by
    intro x; unfold outWeight inWeight; simp [heul x]
  have hcbq := (shortcut_free_all_q_cbq A (q - 1) hqfree' hsf (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) hbal).2
  have hcard_disj : ∀ x : V,
      1 + (inN A x).card + (univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j x z)).card ≤
        Fintype.card V := by
    intro x
    set B := univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j x z)
    have hx_not_in : x ∉ inN A x := fun h => hqfree 1 (by omega) (by omega) x ⟨x, rfl, (mem_filter.mp h).2⟩
    have hx_not_B : x ∉ B := by
      intro h
      rcases (mem_filter.mp h).2 with ⟨j, hj1, hjq, hwx, _⟩
      exact hqfree j hj1 (by omega) x hwx
    have hdisj : Disjoint (insert x (inN A x)) B := by
      rw [Finset.disjoint_left]
      intro z hz1 hzB
      rcases (mem_filter.mp hzB).2 with ⟨j, hj1, hjq, hxz, _⟩
      rcases mem_insert.mp hz1 with rfl | hzin
      · exact hqfree j hj1 (by omega) z hxz
      · have hzx : A z x := (mem_filter.mp hzin).2
        exact hqfree (j + 1) (by omega) (by omega) x ⟨z, hxz, hzx⟩
    have hcard_union : (insert x (inN A x) ∪ B).card ≤ Fintype.card V := card_le_univ _
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hx_not_in] at hcard_union
    omega
  have hsum_nat :
      Fintype.card V + (∑ x, (inN A x).card) +
        (∑ x, (univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j x z)).card) ≤
        Fintype.card V * Fintype.card V := by
    have h1 := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hcard_disj x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    exact h1
  have hcbq_nat : (q - 1) * (∑ x, (outN A x).card) ≤
      ∑ x, (univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j x z)).card := by
    have hl : (∑ x, (1 : ℝ) * outWeight A (fun _ => (1 : ℝ)) x) = ((∑ x, (outN A x).card : ℕ) : ℝ) := by
      unfold outWeight; simp
    have hr : (∑ x, (1 : ℝ) * ballOutWeight A (fun _ => (1 : ℝ)) (q - 1) x) =
        ((∑ x, (univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j x z)).card : ℕ) : ℝ) := by
      unfold ballOutWeight; simp
    rw [hl, hr] at hcbq
    exact_mod_cast hcbq
  have hmin_sum : Fintype.card V * r ≤ ∑ x, (outN A x).card := by
    calc
      Fintype.card V * r = ∑ _x : V, r := by simp
      _ ≤ ∑ x : V, (outN A x).card := Finset.sum_le_sum (fun x _ => hmin x)
  have hin_eq : ∑ x, (inN A x).card = ∑ x, (outN A x).card :=
    Finset.sum_congr rfl (fun x _ => (heul x).symm)
  have htotal : Fintype.card V * (q * r + 1) ≤ Fintype.card V * Fintype.card V := by
    have hqsplit : q = 1 + (q - 1) := by omega
    calc
      Fintype.card V * (q * r + 1)
          = Fintype.card V + (Fintype.card V * r) + (q - 1) * (Fintype.card V * r) := by
            conv_lhs => rw [hqsplit]
            ring
      _ ≤ Fintype.card V + (∑ x, (inN A x).card) +
            (∑ x, (univ.filter (fun z => ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j x z)).card) := by
            have hmul : (q - 1) * (Fintype.card V * r) ≤ (q - 1) * (∑ x, (outN A x).card) :=
              Nat.mul_le_mul_left (q - 1) hmin_sum
            omega
      _ ≤ Fintype.card V * Fintype.card V := hsum_nat
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left htotal hpos

/-- **Theorem 6d (`all_q_pruning_seed_preservation`)**:
All-`q` lift of OAI's `ExtremalCompatibility` seed preservation (generalizing `q = 2` to ALL `q ≥ 2`):
For EVERY `q`-free digraph `A` (`q ≥ 2`), ANY split `q₁ + q₂ = q + 1` (`1 ≤ q₁`, `1 ≤ q₂`), and ANY `v : V`:
1. `leftBall A q₁ v ∩ rightBall A q₂ v = {v}`,
2. `NoBackArc A (leftBall A q₁ v) (rightBall A q₂ v)` (no arc from `Q_v` back into `P_v`),
3. For ANY pruned pair `(R', C')` with `R' ⊆ leftCandidate A (rightBall A q₂ v)`,
   `C' ⊆ rightCandidate A (leftBall A q₁ v)`, and `NoBackArc A R' C'`,
   ALL THREE pairs `(R', Q_v)`, `(P_v, C')`, and `(R', C')` satisfy `NoBackArc`! -/
theorem all_q_pruning_seed_preservation (A : V → V → Prop) (q q₁ q₂ : ℕ) (v : V)
    (hqfree : IsQFree A q) (hsplit : q₁ + q₂ = q + 1) (hq1 : 1 ≤ q₁) (hq2 : 1 ≤ q₂) :
    (leftBall A q₁ v ∩ rightBall A q₂ v = {v}) ∧
    NoBackArc A (leftBall A q₁ v) (rightBall A q₂ v) ∧
    (∀ R' C' : Finset V,
      R' ⊆ leftCandidate A (rightBall A q₂ v) →
      C' ⊆ rightCandidate A (leftBall A q₁ v) →
      NoBackArc A R' C' →
      NoBackArc A R' (rightBall A q₂ v) ∧
      NoBackArc A (leftBall A q₁ v) C' ∧
      NoBackArc A R' C') := by
  have hinter : leftBall A q₁ v ∩ rightBall A q₂ v = {v} := by
    ext u
    simp only [mem_inter, mem_singleton, leftBall, rightBall, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨t, ht, htu⟩, ⟨s, hs, hsu⟩⟩
      by_contra hne
      have hs0 : 1 ≤ s := by
        by_contra! h0
        have hs' : s = 0 := by omega
        subst hs'; exact hne hsu.symm
      have ht0 : 1 ≤ t := by
        by_contra! h0
        have ht' : t = 0 := by omega
        subst ht'; exact hne htu
      have hloop : HasWalk A (s + t) v v := hasWalk_trans A hsu htu
      exact hqfree (s + t) (by omega) (by omega) v hloop
    · rintro rfl
      exact ⟨⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
  have hnoback : NoBackArc A (leftBall A q₁ v) (rightBall A q₂ v) := by
    intro y hy x hx hyx
    rcases (mem_filter.mp hx).2 with ⟨t, ht, htx⟩
    rcases (mem_filter.mp hy).2 with ⟨s, hs, hsy⟩
    have hvyx : HasWalk A (s + 1) v x := ⟨y, hsy, hyx⟩
    have hloop : HasWalk A (s + 1 + t) v v := hasWalk_trans A hvyx htx
    exact hqfree (s + 1 + t) (by omega) (by omega) v hloop
  refine ⟨hinter, hnoback, fun R' C' hR' hC' hRC => ⟨?_, ?_, hRC⟩⟩
  · intro y hy x hx
    exact (mem_filter.mp (hR' hx)).2 y hy
  · intro y hy x hx
    exact (mem_filter.mp (hC' hy)).2 x hx

omit [Fintype V] in
/-- Independent-set blowup of `A` along a projection `π : W → V`: `A_blow u₁ u₂ ↔ A (π u₁) (π u₂)`.
Preserves `q`-freeness for EVERY `q : ℕ` (allowing rational weight reductions on `q`-free digraphs)! -/
theorem qFree_blowup {W : Type*} (A : V → V → Prop) (π : W → V) (q : ℕ)
    (hqfree : IsQFree A q) :
    IsQFree (fun u₁ u₂ => A (π u₁) (π u₂)) q := by
  have hproj : ∀ j u₁ u₂, HasWalk (fun a b => A (π a) (π b)) j u₁ u₂ → HasWalk A j (π u₁) (π u₂) := by
    intro j
    induction j with
    | zero => intro u₁ u₂ h; exact congrArg π h
    | succ j ih =>
      rintro u₁ u₂ ⟨w, hw, hwu⟩
      exact ⟨π w, ih u₁ w hw, hwu⟩
  intro j hj1 hjq u hloop
  exact hqfree j hj1 hjq (π u) (hproj j u u hloop)

/-! ## Section 7: Eulerian `Δ ≤ 2` Average Seymour (with TTs), Tournament `S2-CH_2`, & Domination-Poset `UC_2` -/

/-- Dominator in-neighborhood `P_x = {z : x ∈ D_z}`. -/
def domInN (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun z => x ∈ domOutN A z)

/-- Dominator in-weight `w(P_x) = ∑_{z : x ∈ D_z} w_z`. -/
def domInWeight (A : V → V → Prop) (w : V → ℝ) (x : V) : ℝ :=
  ∑ z ∈ domInN A x, w z

/-- **Theorem 7a (`eulerian_maxDeg2_average_seymour`)**:
On EVERY finite Eulerian oriented graph `A` with `∀ x, (outN A x).card = (inN A x).card` and
`∀ x, (outN A x).card ≤ 2` (allowing ARBITRARY transitive triangles!):
  `∑ x, (outN A x).card ≤ ∑ x, (univ.filter (fun z => Second A x z)).card`! -/
theorem eulerian_maxDeg2_average_seymour (A : V → V → Prop) (hor : IsOriented A)
    (heul : ∀ x, (outN A x).card = (inN A x).card)
    (hmax : ∀ x, (outN A x).card ≤ 2) :
    ∑ x, (outN A x).card ≤ ∑ x, (univ.filter (fun z => Second A x z)).card := by
  let secN : V → Finset V := fun x => univ.filter (fun z => Second A x z)
  have hdeg1_ge : ∀ x y, outN A x = {y} → (outN A y).card ≤ (secN x).card := by
    intro x y hxy_eq
    have hy_mem : y ∈ outN A x := by rw [hxy_eq]; exact mem_singleton_self y
    have hxy : A x y := (mem_filter.mp hy_mem).2
    have hsub : outN A y ⊆ secN x := by
      intro z hz
      have hyz : A y z := (mem_filter.mp hz).2
      have hne : x ≠ z := fun h => hor.2 x y hxy (h ▸ hyz)
      have hnxz : ¬ A x z := by
        intro hxz
        have hz_mem : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hxy_eq, mem_singleton] at hz_mem
        subst hz_mem
        exact hor.1 z hyz
      exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y, hxy, hyz⟩
    exact card_le_card hsub
  let badSet : Finset V := univ.filter (fun x => (outN A x).card = 2 ∧ (secN x).card < 2)
  let goodSet : Finset V := univ.filter (fun x => (outN A x).card = 1 ∧ 2 ≤ (secN x).card)
  have hbad_prop : ∀ x ∈ badSet, ∃ y, A x y ∧ y ∈ goodSet ∧ inN A y = {x} ∧ 1 ≤ (secN x).card := by
    intro x hx
    have hcard2 : (outN A x).card = 2 := (mem_filter.mp hx).2.1
    have hsec_lt : (secN x).card < 2 := (mem_filter.mp hx).2.2
    obtain ⟨y₁, y₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hy1_mem : y₁ ∈ outN A x := by rw [hpair]; simp
    have hy2_mem : y₂ ∈ outN A x := by rw [hpair]; simp
    have hxy1 : A x y₁ := (mem_filter.mp hy1_mem).2
    have hxy2 : A x y₂ := (mem_filter.mp hy2_mem).2
    have hno12 : ¬ A y₁ y₂ := by
      intro h12
      have hsub_in : ({x, y₁} : Finset V) ⊆ inN A y₂ := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu1
        · exact mem_filter.mpr ⟨mem_univ u, hxy2⟩
        · rw [mem_singleton.mp hu1]; exact mem_filter.mpr ⟨mem_univ y₁, h12⟩
      have hne_xy1 : x ≠ y₁ := fun h => hor.1 x (h ▸ hxy1)
      have hcard_in : 2 ≤ (inN A y₂).card := by
        have h2 : ({x, y₁} : Finset V).card = 2 := card_pair hne_xy1
        exact h2 ▸ card_le_card hsub_in
      have hcard_out2 : (outN A y₂).card = 2 := by
        have := heul y₂; have := hmax y₂; omega
      have hsub_sec : outN A y₂ ⊆ secN x := by
        intro z hz
        have hy2z : A y₂ z := (mem_filter.mp hz).2
        have hnez : x ≠ z := fun h => hor.2 x y₂ hxy2 (h ▸ hy2z)
        have hnxz : ¬ A x z := by
          intro hxz
          have hz_mem : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
          rw [hpair, mem_insert, mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl
          · exact hor.2 z y₂ h12 hy2z
          · exact hor.1 z hy2z
        exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₂, hxy2, hy2z⟩
      have := card_le_card hsub_sec
      omega
    have hno21 : ¬ A y₂ y₁ := by
      intro h21
      have hsub_in : ({x, y₂} : Finset V) ⊆ inN A y₁ := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu2
        · exact mem_filter.mpr ⟨mem_univ u, hxy1⟩
        · rw [mem_singleton.mp hu2]; exact mem_filter.mpr ⟨mem_univ y₂, h21⟩
      have hne_xy2 : x ≠ y₂ := fun h => hor.1 x (h ▸ hxy2)
      have hcard_in : 2 ≤ (inN A y₁).card := by
        have h2 : ({x, y₂} : Finset V).card = 2 := card_pair hne_xy2
        exact h2 ▸ card_le_card hsub_in
      have hcard_out1 : (outN A y₁).card = 2 := by
        have := heul y₁; have := hmax y₁; omega
      have hsub_sec : outN A y₁ ⊆ secN x := by
        intro z hz
        have hy1z : A y₁ z := (mem_filter.mp hz).2
        have hnez : x ≠ z := fun h => hor.2 x y₁ hxy1 (h ▸ hy1z)
        have hnxz : ¬ A x z := by
          intro hxz
          have hz_mem : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
          rw [hpair, mem_insert, mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl
          · exact hor.1 z hy1z
          · exact hor.2 z y₁ h21 hy1z
        exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₁, hxy1, hy1z⟩
      have := card_le_card hsub_sec
      omega
    have hsub1 : outN A y₁ ⊆ secN x := by
      intro z hz
      have hy1z : A y₁ z := (mem_filter.mp hz).2
      have hnez : x ≠ z := fun h => hor.2 x y₁ hxy1 (h ▸ hy1z)
      have hnxz : ¬ A x z := by
        intro hxz
        have hz_mem : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hpair, mem_insert, mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl
        · exact hor.1 z hy1z
        · exact hno12 hy1z
      exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₁, hxy1, hy1z⟩
    have hsub2 : outN A y₂ ⊆ secN x := by
      intro z hz
      have hy2z : A y₂ z := (mem_filter.mp hz).2
      have hnez : x ≠ z := fun h => hor.2 x y₂ hxy2 (h ▸ hy2z)
      have hnxz : ¬ A x z := by
        intro hxz
        have hz_mem : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hpair, mem_insert, mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl
        · exact hno21 hy2z
        · exact hor.1 z hy2z
      exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₂, hxy2, hy2z⟩
    have hin1_pos : 1 ≤ (inN A y₁).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy1⟩⟩
    have hin2_pos : 1 ≤ (inN A y₂).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy2⟩⟩
    have hcard_y1 : (outN A y₁).card = 1 := by
      have := card_le_card hsub1; have := heul y₁; omega
    have hcard_y2 : (outN A y₂).card = 1 := by
      have := card_le_card hsub2; have := heul y₂; omega
    obtain ⟨z₁, hz1_eq⟩ := Finset.card_eq_one.mp hcard_y1
    obtain ⟨z₂, hz2_eq⟩ := Finset.card_eq_one.mp hcard_y2
    have hsec_ge1 : 1 ≤ (secN x).card := by
      have := card_le_card hsub1; omega
    have hz12 : z₁ = z₂ := by
      by_contra hnez
      have hsub_pair : ({z₁, z₂} : Finset V) ⊆ secN x := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu2
        · exact hsub1 (by rw [hz1_eq]; exact mem_singleton_self u)
        · rw [mem_singleton.mp hu2]; exact hsub2 (by rw [hz2_eq]; exact mem_singleton_self z₂)
      have h2 : 2 ≤ (secN x).card := by
        have := card_pair hnez; exact this ▸ card_le_card hsub_pair
      omega
    subst hz12
    have hz1_m1 : z₁ ∈ outN A y₁ := by rw [hz1_eq]; exact mem_singleton_self z₁
    have hz1_m2 : z₁ ∈ outN A y₂ := by rw [hz2_eq]; exact mem_singleton_self z₁
    have hy1z1 : A y₁ z₁ := (mem_filter.mp hz1_m1).2
    have hy2z1 : A y₂ z₁ := (mem_filter.mp hz1_m2).2
    have hsub_inz : ({y₁, y₂} : Finset V) ⊆ inN A z₁ := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu2
      · exact mem_filter.mpr ⟨mem_univ u, hy1z1⟩
      · rw [mem_singleton.mp hu2]; exact mem_filter.mpr ⟨mem_univ y₂, hy2z1⟩
    have hcard_outz : 2 ≤ (outN A z₁).card := by
      have h2 : 2 ≤ (inN A z₁).card := (card_pair hne12) ▸ card_le_card hsub_inz
      have := heul z₁; omega
    have hsec_y1 : 2 ≤ (secN y₁).card := le_trans hcard_outz (hdeg1_ge y₁ z₁ hz1_eq)
    have hiny1_eq : inN A y₁ = {x} := by
      have hcard_in1 : (inN A y₁).card = 1 := by rw [← heul y₁, hcard_y1]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_in1
      have hx_in : x ∈ inN A y₁ := mem_filter.mpr ⟨mem_univ x, hxy1⟩
      rw [hu_eq, mem_singleton] at hx_in
      rw [hu_eq, hx_in]
    exact ⟨y₁, hxy1, mem_filter.mpr ⟨mem_univ y₁, hcard_y1, hsec_y1⟩, hiny1_eq, hsec_ge1⟩
  -- Build an injection `badSet → goodSet` via `Classical.choose`
  let f : V → V := fun x => if hx : x ∈ badSet then Classical.choose (hbad_prop x hx) else x
  have hmaps : Set.MapsTo f (badSet : Set V) (goodSet : Set V) := by
    intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp only [f, dite_eq_left hx]
    exact (Classical.choose_spec (hbad_prop x hx)).2.1
  have hinj : Set.InjOn f (badSet : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe] at hx₁ hx₂
    simp only [f, dite_eq_left hx₁, dite_eq_left hx₂] at heq
    have hs1 := (Classical.choose_spec (hbad_prop x₁ hx₁)).2.2.1
    have hs2 := (Classical.choose_spec (hbad_prop x₂ hx₂)).2.2.1
    have hmem : x₁ ∈ ({x₂} : Finset V) := by
      rw [← hs2, ← heq, hs1]; exact mem_singleton_self x₁
    exact mem_singleton.mp hmem
  have hcard_le : badSet.card ≤ goodSet.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  -- Vertex-wise balance: `(outN A x).card + (if x ∈ goodSet then 1 else 0) ≤ (secN x).card + (if x ∈ badSet then 1 else 0)`
  have hpt : ∀ x : V,
      (outN A x).card + (if x ∈ goodSet then 1 else 0) ≤
        (secN x).card + (if x ∈ badSet then 1 else 0) := by
    intro x
    by_cases hbad : x ∈ badSet
    · have hnotg : x ∉ goodSet := by
        intro hg
        have h1 := (mem_filter.mp hbad).2.1
        have h2 := (mem_filter.mp hg).2.1
        omega
      have hcard2 := (mem_filter.mp hbad).2.1
      obtain ⟨_, _, _, _, hsec1⟩ := hbad_prop x hbad
      simp only [hbad, hnotg, ↓reduceIte]; omega
    · by_cases hgood : x ∈ goodSet
      · have h1 := (mem_filter.mp hgood).2.1
        have h2 := (mem_filter.mp hgood).2.2
        simp only [hbad, hgood, ↓reduceIte]; omega
      · simp only [hbad, hgood, ↓reduceIte, add_zero]
        have hle2 := hmax x
        by_cases hd0 : (outN A x).card = 0
        · omega
        · by_cases hd1 : (outN A x).card = 1
          · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hd1
            have hy_mem : y ∈ outN A x := by rw [hy_eq]; exact mem_singleton_self y
            have hxy : A x y := (mem_filter.mp hy_mem).2
            have hiny : 1 ≤ (inN A y).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy⟩⟩
            have hge := hdeg1_ge x y hy_eq
            have := heul y
            omega
          · have hd2 : (outN A x).card = 2 := by omega
            by_contra hlt
            exact hbad (mem_filter.mpr ⟨mem_univ x, hd2, by omega⟩)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hpt x)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  have hfg : (univ.filter (fun x => x ∈ goodSet)).card = goodSet.card := by
    congr 1; ext x; simp
  have hfb : (univ.filter (fun x => x ∈ badSet)).card = badSet.card := by
    congr 1; ext x; simp
  rw [hfg, hfb] at hsum
  change ∑ x, (outN A x).card ≤ ∑ x, (secN x).card
  omega

/-- **Theorem 7b (`tournament_fisher_s2_ch2`)**:
On EVERY finite tournament `A`, EVERY Fisher lottery `π : V → ℝ` (`π ≥ 0`, `A^T π ≤ A π`)
automatically satisfies `S2-CH_2`:
  `∀ u, 2 * inWeight A π u ≤ outWeight A π u + secondInWeight A π u`
(in fact with exact surplus `domOutWeight A π u ≤ outWeight A π u - inWeight A π u`)! -/
theorem tournament_fisher_s2_ch2 (A : V → V → Prop) (ht : IsTournament A)
    (π : V → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (hfish : ∀ u, inWeight A π u ≤ outWeight A π u) (u : V) :
    domOutWeight A π u ≤ outWeight A π u - inWeight A π u ∧
    2 * inWeight A π u ≤ outWeight A π u + secondInWeight A π u := by
  -- First show `π x * outWeight A π x = π x * inWeight A π x` for every `x`
  have hskew : ∑ x, π x * (outWeight A π x - inWeight A π x) = 0 := by
    have h1 : (∑ x, π x * outWeight A π x) = ∑ x, π x * inWeight A π x := by
      unfold outWeight inWeight outN inN
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      by_cases hxy : A y x <;> simp [hxy]; ring
    simp_rw [mul_sub, sum_sub_distrib, h1, sub_self]
  have hcomp : ∀ x, π x * outWeight A π x = π x * inWeight A π x := by
    intro x
    have hnn : ∀ y ∈ (univ : Finset V), 0 ≤ π y * (outWeight A π y - inWeight A π y) :=
      fun y _ => mul_nonneg (hπ y) (sub_nonneg.mpr (hfish y))
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp hskew x (mem_univ x)
    linarith
  set S := domOutN A u
  set wS := domOutWeight A π u
  -- For every `x ∈ S`: `inN A u ⊆ inN A x \ S`, and `outN A x ⊆ (outN A u \ S) ∪ (outN A x ∩ S)`
  have hrow : ∀ x ∈ S,
      π x * (inWeight A π u + wS) + ∑ y ∈ S, (if A y x then π x * π y else 0) ≤
        π x * outWeight A π u + ∑ y ∈ S, (if A x y then π x * π y else 0) := by
    intro x hx
    have hux : A u x := (mem_filter.mp hx).2.1
    have hsub_u : ∀ y, A x y → A u y := (mem_filter.mp hx).2.2
    -- Lower bound on `inWeight A π x`
    have hin_le : inWeight A π u + (∑ y ∈ S, if A y x then π y else 0) ≤ inWeight A π x := by
      have hdisj : Disjoint (inN A u) (S.filter (fun y => A y x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hyu : A y u := (mem_filter.mp hy1).2
        have huy : A u y := (mem_filter.mp (mem_filter.mp hy2).1).2.1
        exact ht.1.2 y u hyu huy
      have hsub_in : inN A u ∪ S.filter (fun y => A y x) ⊆ inN A x := by
        intro y hy
        rcases mem_union.mp hy with hy1 | hy2
        · have hyu : A y u := (mem_filter.mp hy1).2
          have hne : y ≠ x := fun h => ht.1.2 u x hux (h ▸ hyu)
          have hyx : A y x := (ht.2 y x hne).resolve_right (fun hxy => ht.1.2 y u hyu (hsub_u y hxy))
          exact mem_filter.mpr ⟨mem_univ y, hyx⟩
        · exact mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy2).2⟩
      have hle := sum_le_sum_of_subset_of_nonneg hsub_in (fun y _ _ => hπ y)
      rw [sum_union hdisj, sum_filter] at hle
      exact hle
    -- Upper bound on `outWeight A π x`
    have hout_le : outWeight A π x ≤ outWeight A π u - wS + (∑ y ∈ S, if A x y then π y else 0) := by
      have hS_sub : S ⊆ outN A u := fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩
      have hdisj2 : Disjoint (outN A u \ S) (S.filter (fun y => A x y)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (mem_sdiff.mp hy1).2 (mem_filter.mp hy2).1
      have hsub_out : outN A x ⊆ (outN A u \ S) ∪ S.filter (fun y => A x y) := by
        intro y hy
        have hxy : A x y := (mem_filter.mp hy).2
        by_cases hyS : y ∈ S
        · exact mem_union_right _ (mem_filter.mpr ⟨hyS, hxy⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ y, hsub_u y hxy⟩, hyS⟩)
      have hle := sum_le_sum_of_subset_of_nonneg hsub_out (fun y _ _ => hπ y)
      rw [sum_union hdisj2, sum_filter, sum_sdiff_eq_sub hS_sub] at hle
      exact hle
    have hmul_in := mul_le_mul_of_nonneg_left hin_le (hπ x)
    have hmul_out := mul_le_mul_of_nonneg_left hout_le (hπ x)
    have hcx := hcomp x
    have hf1 : π x * (∑ y ∈ S, if A y x then π y else 0) = ∑ y ∈ S, if A y x then π x * π y else 0 := by
      rw [mul_sum]; refine sum_congr rfl (fun y _ => ?_); by_cases h : A y x <;> simp [h]
    have hf2 : π x * (∑ y ∈ S, if A x y then π y else 0) = ∑ y ∈ S, if A x y then π x * π y else 0 := by
      rw [mul_sum]; refine sum_congr rfl (fun y _ => ?_); by_cases h : A x y <;> simp [h]
    linarith
  have hsum := sum_le_sum hrow
  simp_rw [sum_add_distrib] at hsum
  have hswap : (∑ x ∈ S, ∑ y ∈ S, if A y x then π x * π y else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if A x y then π x * π y else 0 := by
    rw [sum_comm]; refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    by_cases h : A x y <;> simp [h]; ring
  have hL : ∑ x ∈ S, π x * (inWeight A π u + wS) = wS * (inWeight A π u + wS) := by
    rw [← sum_mul]; rfl
  have hR : ∑ x ∈ S, π x * outWeight A π u = wS * outWeight A π u := by
    rw [← sum_mul]; rfl
  have hmain : wS ≤ outWeight A π u - inWeight A π u := by
    by_cases hwS : 0 < wS
    · have : wS * (inWeight A π u + wS) ≤ wS * outWeight A π u := by linarith
      nlinarith
    · have hwS0 : wS = 0 := le_antisymm (not_lt.mp hwS) (sum_nonneg (fun x _ => hπ x))
      linarith [hfish u]
  have hmain' : domOutWeight A π u ≤ outWeight A π u - inWeight A π u := hmain
  have hdom_nn : 0 ≤ domOutWeight A π u := sum_nonneg (fun x _ => hπ x)
  have hud := (tournament_u_add_d_eq_c A ht π u).2
  exact ⟨hmain', by linarith⟩

/-- **Theorem 7c (`tournament_dom_poset_sum_bound` & `tournament_large_dom_uc2_cum`)**:
On EVERY finite tournament `A`, EVERY `w ≥ 0` with `Aw ≥ 1`, and EVERY stationary `μ` of `wWalk A w`:
1. Exact pointwise decomposition `(A^T w)_x = w(P_x) + (Bw)_x` (`A = B^T + A_D`),
2. Domination-poset monotonicity:
   `∑ z, μ z * d_z + ∑ z, μ z * w z * (d_z / c_z) ≤ ∑ x, μ x * w(P_x) ≤ ∑ x, μ x * (A^T w)_x`,
3. **Unconditional `UC_2` whenever `2 ≤ ∑ z, μ z * d_z`**! -/
theorem tournament_dom_poset_sum_bound (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    (∀ x, inWeight A w x = domInWeight A w x + secondOutWeight A w x) ∧
    (∑ z, μ z * domOutWeight A w z +
      ∑ z, μ z * w z * (domOutWeight A w z / outWeight A w z) ≤
      ∑ x, μ x * domInWeight A w x) ∧
    (∑ z, μ z * domOutWeight A w z ≤ ∑ x, μ x * inWeight A w x) ∧
    (2 ≤ ∑ z, μ z * domOutWeight A w z →
      2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)) := by
  have hcpos : ∀ x, 0 < outWeight A w x := fun x => lt_of_lt_of_le zero_lt_one (hc x)
  -- 1. Pointwise decomposition `inWeight A w x = domInWeight A w x + secondOutWeight A w x`
  have hdecomp : ∀ x, inWeight A w x = domInWeight A w x + secondOutWeight A w x := by
    intro x
    unfold inWeight inN domInWeight domInN secondOutWeight
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    have hsec_iff : Second A x s ↔ A s x ∧ x ∉ domOutN A s := by
      have h1 := (tournament_u_add_d_eq_c A ht w s).1 x
      rw [h1]
      unfold domOutN; simp only [mem_filter, mem_univ, true_and, not_and]
      constructor
      · rintro ⟨hsx, hnot⟩; exact ⟨hsx, fun _ => hnot⟩
      · rintro ⟨hsx, hnot⟩; exact ⟨hsx, hnot hsx⟩
    by_cases hsx : A s x
    · by_cases hdom : x ∈ domOutN A s
      · have hnotsec : ¬ Second A x s := fun h => (hsec_iff.mp h).2 hdom
        rw [ite_eq_left hsx, ite_eq_left hdom, ite_eq_right hnotsec, add_zero]
      · have hsec : Second A x s := hsec_iff.mpr ⟨hsx, hdom⟩
        rw [ite_eq_left hsx, ite_eq_right hdom, ite_eq_left hsec, zero_add]
    · have hnotdom : x ∉ domOutN A s := fun h => hsx (mem_filter.mp h).2.1
      have hnotsec : ¬ Second A x s := fun h => hsx (hsec_iff.mp h).1
      rw [ite_eq_right hsx, ite_eq_right hnotdom, ite_eq_right hnotsec, add_zero]
  -- 2. Stationarity factorization: `μ x = w x * ∑_{s ∈ inN A x} (μ s / outWeight A w s)`
  have hstat_fac : ∀ x, μ x = w x * ∑ s ∈ inN A x, (μ s / outWeight A w s) := by
    intro x
    have hb := (hstat.balance x).symm
    rw [hb]
    unfold wWalk inN
    rw [mul_sum, sum_filter]
    refine sum_congr rfl (fun s _ => ?_)
    by_cases hsx : A s x
    · simp only [hsx, ↓reduceIte]; ring
    · simp [hsx]
  -- 3. Pairwise monotonicity: for every `x ∈ domOutN A z`, `μ z * w x + μ z * w z * w x / c z ≤ μ x * w z`
  have hpair : ∀ z x, x ∈ domOutN A z →
      μ z * w x + μ z * w z * (w x / outWeight A w z) ≤ μ x * w z := by
    intro z x hxz
    have hzx : A z x := (mem_filter.mp hxz).2.1
    have hsub_x : ∀ u, A x u → A z u := (mem_filter.mp hxz).2.2
    have hsub_in : insert z (inN A z) ⊆ inN A x := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hsz_mem
      · exact mem_filter.mpr ⟨mem_univ s, hzx⟩
      · have hsz : A s z := (mem_filter.mp hsz_mem).2
        have hne : s ≠ x := fun h => ht.1.2 z x hzx (h ▸ hsz)
        have hsx : A s x := (ht.2 s x hne).resolve_right (fun hxs => ht.1.2 s z hsz (hsub_x s hxs))
        exact mem_filter.mpr ⟨mem_univ s, hsx⟩
    have hz_not_in : z ∉ inN A z := fun h => ht.1.1 z (mem_filter.mp h).2
    have hle := sum_le_sum_of_subset_of_nonneg hsub_in
      (fun s _ _ => div_nonneg (hstat.nonneg s) (hcpos s).le)
    rw [sum_insert hz_not_in] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hw z) (hw x))
    have hfz := hstat_fac z
    have hfx := hstat_fac x
    have hL : w z * w x * (μ z / outWeight A w z + ∑ s ∈ inN A z, μ s / outWeight A w s) =
        μ z * w x + μ z * w z * (w x / outWeight A w z) := by
      rw [hfz]; ring
    have hR : w z * w x * ∑ s ∈ inN A x, μ s / outWeight A w s = μ x * w z := by
      rw [hfx]; ring
    linarith
  have hsum_dom :
      ∑ z, μ z * domOutWeight A w z +
        ∑ z, μ z * w z * (domOutWeight A w z / outWeight A w z) ≤
      ∑ x, μ x * domInWeight A w x := by
    have hpt : ∀ z x : V,
        (if x ∈ domOutN A z then μ z * w x + μ z * w z * (w x / outWeight A w z) else 0) ≤
        (if x ∈ domOutN A z then μ x * w z else 0) := by
      intro z x
      by_cases hxz : x ∈ domOutN A z
      · simp only [hxz, ↓reduceIte]; exact hpair z x hxz
      · simp [hxz]
    have hle :
        (∑ z, ∑ x, if x ∈ domOutN A z then μ z * w x + μ z * w z * (w x / outWeight A w z) else 0) ≤
        ∑ z, ∑ x, if x ∈ domOutN A z then μ x * w z else 0 :=
      sum_le_sum (fun z _ => sum_le_sum (fun x _ => hpt z x))
    have hL : (∑ z, ∑ x, if x ∈ domOutN A z then μ z * w x + μ z * w z * (w x / outWeight A w z) else 0) =
        ∑ z, μ z * domOutWeight A w z + ∑ z, μ z * w z * (domOutWeight A w z / outWeight A w z) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun z _ => ?_)
      have hsplit : ∀ x : V,
          (if x ∈ domOutN A z then μ z * w x + μ z * w z * (w x / outWeight A w z) else 0) =
          (if x ∈ domOutN A z then μ z * w x else 0) +
          (if x ∈ domOutN A z then μ z * w z * (w x / outWeight A w z) else 0) := by
        intro x; by_cases h : x ∈ domOutN A z <;> simp [h]
      simp_rw [hsplit, sum_add_distrib, ← sum_filter]
      have hfeq : univ.filter (fun x => x ∈ domOutN A z) = domOutN A z := by ext x; simp
      rw [hfeq]
      have h1 : (∑ x ∈ domOutN A z, μ z * w x) = μ z * domOutWeight A w z := (mul_sum _ _ _).symm
      have h2 : (∑ x ∈ domOutN A z, μ z * w z * (w x / outWeight A w z)) =
          μ z * w z * (domOutWeight A w z / outWeight A w z) := by
        unfold domOutWeight
        rw [sum_div, mul_sum]
      rw [h1, h2]
    have hR : (∑ z, ∑ x, if x ∈ domOutN A z then μ x * w z else 0) = ∑ x, μ x * domInWeight A w x := by
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      unfold domInWeight domInN
      rw [mul_sum, sum_filter]
    linarith
  have hextra_nn : 0 ≤ ∑ z, μ z * w z * (domOutWeight A w z / outWeight A w z) :=
    sum_nonneg (fun z _ => mul_nonneg (mul_nonneg (hstat.nonneg z) (hw z))
      (div_nonneg (sum_nonneg (fun x _ => hw x)) (hcpos z).le))
  have hdom_le_in : ∑ z, μ z * domOutWeight A w z ≤ ∑ x, μ x * inWeight A w x := by
    have hle2 : ∑ x, μ x * domInWeight A w x ≤ ∑ x, μ x * inWeight A w x := by
      refine sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hstat.nonneg x))
      rw [hdecomp x]
      have hnn : 0 ≤ secondOutWeight A w x := sum_nonneg (fun y _ => hw y)
      linarith
    linarith
  refine ⟨hdecomp, hsum_dom, hdom_le_in, fun hlarge => ?_⟩
  -- For `2 ≤ ∑ μ_z d_z`, combine `∑ μ_z u_z ≥ 1 - (1/2) ∑ μ_z d_z` with `∑ μ_z r_z ≥ ∑ μ_z d_z`!
  have hu_pt : ∀ z, 1 - domOutWeight A w z / 2 ≤ secondInWeight A w z := by
    intro z
    have hud := (tournament_u_add_d_eq_c A ht w z).2
    have hquad := tournament_sharp_dom_quadratic A ht w hw hc z
    have hwDnn : 0 ≤ domOutWeight A w z := sum_nonneg (fun x _ => hw x)
    have hsqnn : 0 ≤ ∑ x ∈ domOutN A z, (w x) ^ 2 := sum_nonneg (fun x _ => sq_nonneg (w x))
    by_cases hwDpos : 0 < domOutWeight A w z
    · have : domOutWeight A w z * 2 ≤ domOutWeight A w z * (2 * secondInWeight A w z + domOutWeight A w z) := by
        nlinarith
      nlinarith
    · have hwD0 : domOutWeight A w z = 0 := le_antisymm (not_lt.mp hwDpos) hwDnn
      linarith [hc z]
  have hu_sum : 1 - (∑ z, μ z * domOutWeight A w z) / 2 ≤ ∑ z, μ z * secondInWeight A w z := by
    have hle := sum_le_sum (fun z (_ : z ∈ (univ : Finset V)) =>
      mul_le_mul_of_nonneg_left (hu_pt z) (hstat.nonneg z))
    have hL : (∑ z, μ z * (1 - domOutWeight A w z / 2)) = 1 - (∑ z, μ z * domOutWeight A w z) / 2 := by
      have hpt2 : ∀ z, μ z * (1 - domOutWeight A w z / 2) = μ z - (μ z * domOutWeight A w z) / 2 :=
        fun z => by ring
      simp_rw [hpt2, sum_sub_distrib, ← sum_div, hstat.sum_one]
    linarith
  have hsplit : ∑ z, μ z * (inWeight A w z + secondInWeight A w z) =
      (∑ z, μ z * inWeight A w z) + (∑ z, μ z * secondInWeight A w z) := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun z _ => by ring)
  linarith

/-! ## Section 8: Global Non-Regular All-`q` `S2-CH_k`, `Geom-S2-CH_2`, & All-`q` `CH(q, ∀r)` (Shortcut-Free) -/

/-- **Theorem 8a (`ttf_geom_and_linear_s2_ch2`)**:
On EVERY finite TTF oriented graph `A`, EVERY `w ≥ 0` with `∀ x, 0 < (Aw)_x`, and EVERY stationary
distribution `μ` of `wWalk A w`, there exists `v ∈ suppSet μ` satisfying BOTH:
1. **Geometric-Mean `S2-CH_2`**: `(Aw)_v ^ 2 ≤ (A^T w)_v * (Bw)_v`, and
2. **Linear `S2-CH_2`**: `2 * (Aw)_v ≤ (A^T w)_v + (Bw)_v`! -/
theorem ttf_geom_and_linear_s2_ch2 (A : V → V → Prop) (httf : IsTTF A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hcpos : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    ∃ v ∈ suppSet μ,
      (outWeight A w v) ^ 2 ≤ inWeight A w v * secondOutWeight A w v ∧
      2 * outWeight A w v ≤ inWeight A w v + secondOutWeight A w v := by
  have hgeo := geometric_mean_t1 A w μ hw hcpos hstat
  have hμ_supp : ∑ x ∈ suppSet μ, μ x = 1 := by
    rw [← hstat.sum_one]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : 0 < μ x
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (le_antisymm (not_lt.mp h) (hstat.nonneg x)).symm
  have hsub_bw : ∀ x y, A x y → outWeight A w y ≤ secondOutWeight A w x := by
    intro x y hxy
    have hsub : outN A y ⊆ univ.filter (fun z => Second A x z) := by
      intro z hz
      have hyz : A y z := (mem_filter.mp hz).2
      have hne : x ≠ z := fun h => httf.1.2 x y hxy (h ▸ hyz)
      have hnxz : ¬ A x z := httf.2 x y z hxy hyz
      exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y, hxy, hyz⟩
    exact sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
  have hbw_pos : ∀ x, 0 < secondOutWeight A w x := by
    intro x
    have hex : ∃ y ∈ outN A x, 0 < w y := by
      by_contra! hall
      have hle0 : outWeight A w x ≤ 0 := sum_nonpos (fun y hy => hall y hy)
      linarith [hcpos x]
    obtain ⟨y, hy, _⟩ := hex
    exact lt_of_lt_of_le (hcpos y) (hsub_bw x y (mem_filter.mp hy).2)
  have hin_pos : ∀ z ∈ suppSet μ, 0 < inWeight A w z := by
    intro z hz
    have hμz : 0 < μ z := (mem_filter.mp hz).2
    have hb := hstat.balance z
    have hex : ∃ s, 0 < μ s * wWalk A w s z := by
      by_contra! hall
      have := sum_nonpos (fun s (_ : s ∈ (univ : Finset V)) => hall s)
      linarith
    obtain ⟨s, hs⟩ := hex
    have hsz : A s z := by
      by_contra hnsz
      have : wWalk A w s z = 0 := by unfold wWalk; simp [hnsz]
      rw [this, mul_zero] at hs; exact lt_irrefl 0 hs
    have hμs : 0 < μ s := by
      by_contra! hle
      have h0 : μ s = 0 := le_antisymm hle (hstat.nonneg s)
      rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
    -- Also `0 < w s` because `0 < μ s = ∑ t, μ t * wWalk A w t s`!
    have hws : 0 < w s := by
      have hbs := hstat.balance s
      by_contra! hle
      have h0 : w s = 0 := le_antisymm hle (hw s)
      have hall0 : ∀ t, μ t * wWalk A w t s = 0 := by
        intro t; unfold wWalk; by_cases hts : A t s <;> simp [hts, h0]
      have hsum0 : ∑ t, μ t * wWalk A w t s = 0 := sum_eq_zero (fun t _ => hall0 t)
      linarith
    exact lt_of_lt_of_le hws (single_le_sum (fun u _ => hw u) (mem_filter.mpr ⟨mem_univ s, hsz⟩))
  -- Show `∑_{x ∈ supp μ} μ x * log (outWeight A w x) ≤ ∑_{x ∈ supp μ} μ x * log (secondOutWeight A w x)`
  have hlog_bw : ∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x) ≤
      ∑ x ∈ suppSet μ, μ x * Real.log (secondOutWeight A w x) := by
    have hrow : ∀ x : V,
        ∑ y, μ x * wWalk A w x y * Real.log (outWeight A w y) ≤
          μ x * Real.log (secondOutWeight A w x) := by
      intro x
      have hle : ∑ y, μ x * wWalk A w x y * Real.log (outWeight A w y) ≤
          ∑ y, μ x * wWalk A w x y * Real.log (secondOutWeight A w x) := by
        refine sum_le_sum (fun y _ => ?_)
        unfold wWalk
        by_cases hxy : A x y
        · simp only [hxy, ↓reduceIte]
          have hnn : 0 ≤ μ x * (w y / outWeight A w x) :=
            mul_nonneg (hstat.nonneg x) (div_nonneg (hw y) (hcpos x).le)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (hcpos y) (hsub_bw x y hxy)) hnn
        · simp [hxy]
      have hrow_sum : ∑ y, wWalk A w x y = 1 := by
        unfold wWalk; rw [← sum_filter, ← sum_div]
        have heq : ∑ y ∈ univ.filter (fun y => A x y), w y = outWeight A w x := rfl
        rw [heq, div_self (hcpos x).ne']
      have hcoll : ∑ y, μ x * wWalk A w x y * Real.log (secondOutWeight A w x) =
          μ x * Real.log (secondOutWeight A w x) := by
        have hfac : ∀ y, μ x * wWalk A w x y * Real.log (secondOutWeight A w x) =
            wWalk A w x y * (μ x * Real.log (secondOutWeight A w x)) := fun y => by ring
        simp_rw [hfac, ← sum_mul, hrow_sum, one_mul]
      linarith
    have hsum_all := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hrow x)
    have hL : (∑ x, ∑ y, μ x * wWalk A w x y * Real.log (outWeight A w y)) =
        ∑ y ∈ suppSet μ, μ y * Real.log (outWeight A w y) := by
      rw [sum_comm]
      have h1 : (∑ y, ∑ x, μ x * wWalk A w x y * Real.log (outWeight A w y)) =
          ∑ y, μ y * Real.log (outWeight A w y) := by
        refine sum_congr rfl (fun y _ => ?_)
        rw [← sum_mul, hstat.balance y]
      rw [h1]; unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases h : 0 < μ y
      · rw [ite_eq_left h]
      · have h0 : μ y = 0 := le_antisymm (not_lt.mp h) (hstat.nonneg y)
        rw [ite_eq_right h, h0, zero_mul]
    have hR : (∑ x, μ x * Real.log (secondOutWeight A w x)) =
        ∑ x ∈ suppSet μ, μ x * Real.log (secondOutWeight A w x) := by
      unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun x _ => ?_)
      by_cases h : 0 < μ x
      · rw [ite_eq_left h]
      · have h0 : μ x = 0 := le_antisymm (not_lt.mp h) (hstat.nonneg x)
        rw [ite_eq_right h, h0, zero_mul]
    linarith
  -- Combined log expectation: `0 ≤ ∑_{v ∈ supp μ} μ v * (log r_v + log (Bw)_v - 2 * log c_v)`
  have hcomb : 0 ≤ ∑ v ∈ suppSet μ,
      μ v * (Real.log (inWeight A w v) + Real.log (secondOutWeight A w v) - 2 * Real.log (outWeight A w v)) := by
    have hpt : ∀ v,
        μ v * (Real.log (inWeight A w v) + Real.log (secondOutWeight A w v) - 2 * Real.log (outWeight A w v)) =
        (μ v * Real.log (inWeight A w v) + μ v * Real.log (secondOutWeight A w v)) -
        2 * (μ v * Real.log (outWeight A w v)) := fun v => by ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linarith
  -- Extract witness `v ∈ suppSet μ` where `2 * log c_v ≤ log r_v + log (Bw)_v`
  have hex : ∃ v ∈ suppSet μ,
      2 * Real.log (outWeight A w v) ≤ Real.log (inWeight A w v) + Real.log (secondOutWeight A w v) := by
    by_contra! hall
    have hne : (suppSet μ).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sum_empty] at hμ_supp
      linarith
    have hlt : ∑ v ∈ suppSet μ,
        μ v * (Real.log (inWeight A w v) + Real.log (secondOutWeight A w v) - 2 * Real.log (outWeight A w v)) < 0 := by
      have h0 : (0 : ℝ) = ∑ _v ∈ suppSet μ, (0 : ℝ) := by simp
      rw [h0]
      refine sum_lt_sum_of_nonempty hne (fun v hv => ?_)
      have hμv : 0 < μ v := (mem_filter.mp hv).2
      have hdiff : Real.log (inWeight A w v) + Real.log (secondOutWeight A w v) - 2 * Real.log (outWeight A w v) < 0 := by
        linarith [hall v hv]
      nlinarith
    linarith
  obtain ⟨v, hv, hlog_v⟩ := hex
  have hrv : 0 < inWeight A w v := hin_pos v hv
  have hbwv : 0 < secondOutWeight A w v := hbw_pos v
  have hcv : 0 < outWeight A w v := hcpos v
  have hgeom : (outWeight A w v) ^ 2 ≤ inWeight A w v * secondOutWeight A w v := by
    have hlog_sq : Real.log ((outWeight A w v) ^ 2) ≤ Real.log (inWeight A w v * secondOutWeight A w v) := by
      rw [Real.log_pow, Real.log_mul hrv.ne' hbwv.ne']; push_cast; linarith
    have hexp := Real.exp_le_exp.mpr hlog_sq
    rwa [Real.exp_log (pow_pos hcv 2), Real.exp_log (mul_pos hrv hbwv)] at hexp
  have hlin : 2 * outWeight A w v ≤ inWeight A w v + secondOutWeight A w v := by
    have hsq : 0 ≤ (inWeight A w v - secondOutWeight A w v) ^ 2 := sq_nonneg _
    have hsum_sq : 4 * (outWeight A w v) ^ 2 ≤ (inWeight A w v + secondOutWeight A w v) ^ 2 := by nlinarith
    have hnn : 0 ≤ inWeight A w v + secondOutWeight A w v := by linarith
    nlinarith
  exact ⟨v, hv, hgeom, hlin⟩

/-- **Theorem 8b (`shortcut_free_all_q_s2_chk`)**:
**ALL-`q` WEIGHTED `S2-CH_k`** for EVERY `k`-free shortcut-free digraph `A` (`k ≥ 2`), EVERY `w ≥ 0`
with `∀ x, 0 < (Aw)_x`, and EVERY stationary distribution `μ` of `wWalk A w`:
  `∃ v ∈ suppSet μ, (k : ℝ) * outWeight A w v ≤ inWeight A w v + ∑ j ∈ Icc 2 k, shellOutWeight A w j v`! -/
theorem shortcut_free_all_q_s2_chk (A : V → V → Prop) (k : ℕ) (hk : 2 ≤ k)
    (hqfree : IsQFree A k) (hsf : IsShortcutFree A k)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hcpos : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) :
    ∃ v ∈ suppSet μ,
      (k : ℝ) * outWeight A w v ≤ inWeight A w v + ∑ j ∈ Icc 2 k, shellOutWeight A w j v := by
  have hgeo := geometric_mean_t1 A w μ hw hcpos hstat
  have hμ_supp : ∑ x ∈ suppSet μ, μ x = 1 := by
    rw [← hstat.sum_one]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : 0 < μ x
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (le_antisymm (not_lt.mp h) (hstat.nonneg x)).symm
  have hstep_shell : ∀ j, 1 ≤ j → j + 1 ≤ k → ∀ x y, A x y →
      shellOutWeight A w j y ≤ shellOutWeight A w (j + 1) x := by
    intro j hj1 hjk x y hxy
    have hsub : univ.filter (fun z => ExactDist A j y z) ⊆
        univ.filter (fun z => ExactDist A (j + 1) x z) := by
      intro z hz
      have hyz : HasWalk A j y z := (mem_filter.mp hz).2.1
      have hxz : HasWalk A (j + 1) x z := hasWalk_cons A hxy hyz
      refine mem_filter.mpr ⟨mem_univ z, hxz, fun m hm hwm => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; have heq : x = z := hwm; subst heq
        exact hqfree (j + 1) (by omega) hjk x hxz
      · exact hsf (j + 1) (by omega) hjk x z hxz m (by omega) hm hwm
    exact sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)
  have hshell1 : ∀ x, shellOutWeight A w 1 x = outWeight A w x := by
    intro x
    unfold shellOutWeight outWeight outN
    refine sum_congr (Finset.ext fun z => ?_) (fun _ _ => rfl)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ExactDist]
    constructor
    · rintro ⟨⟨y, rfl, hyz⟩, _⟩; exact hyz
    · intro hxz
      refine ⟨⟨x, rfl, hxz⟩, fun m hm hwm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0; have heq : x = z := hwm; subst heq
      exact hqfree 1 le_rfl (by omega) x ⟨x, rfl, hxz⟩
  have hshell_pos : ∀ j, 1 ≤ j → j ≤ k → ∀ x, 0 < shellOutWeight A w j x := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      intro x
      by_cases hj0 : j = 0
      · subst hj0; rw [hshell1 x]; exact hcpos x
      · have hex : ∃ y ∈ outN A x, 0 < w y := by
          by_contra! hall
          have hle0 : outWeight A w x ≤ 0 := sum_nonpos (fun y hy => hall y hy)
          linarith [hcpos x]
        obtain ⟨y, hy, _⟩ := hex
        exact lt_of_lt_of_le (ih (by omega) (by omega) y)
          (hstep_shell j (by omega) hjk x y (mem_filter.mp hy).2)
  have hin_pos : ∀ z ∈ suppSet μ, 0 < inWeight A w z := by
    intro z hz
    have hμz : 0 < μ z := (mem_filter.mp hz).2
    have hb := hstat.balance z
    have hex : ∃ s, 0 < μ s * wWalk A w s z := by
      by_contra! hall
      have := sum_nonpos (fun s (_ : s ∈ (univ : Finset V)) => hall s)
      linarith
    obtain ⟨s, hs⟩ := hex
    have hsz : A s z := by
      by_contra hnsz
      have : wWalk A w s z = 0 := by unfold wWalk; simp [hnsz]
      rw [this, mul_zero] at hs; exact lt_irrefl 0 hs
    have hμs : 0 < μ s := by
      by_contra! hle
      have h0 : μ s = 0 := le_antisymm hle (hstat.nonneg s)
      rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
    have hws : 0 < w s := by
      have hbs := hstat.balance s
      by_contra! hle
      have h0 : w s = 0 := le_antisymm hle (hw s)
      have hall0 : ∀ t, μ t * wWalk A w t s = 0 := by
        intro t; unfold wWalk; by_cases hts : A t s <;> simp [hts, h0]
      have hsum0 : ∑ t, μ t * wWalk A w t s = 0 := sum_eq_zero (fun t _ => hall0 t)
      linarith
    exact lt_of_lt_of_le hws (single_le_sum (fun u _ => hw u) (mem_filter.mpr ⟨mem_univ s, hsz⟩))
  have hlog_step : ∀ j, 1 ≤ j → j + 1 ≤ k →
      ∑ x ∈ suppSet μ, μ x * Real.log (shellOutWeight A w j x) ≤
      ∑ x ∈ suppSet μ, μ x * Real.log (shellOutWeight A w (j + 1) x) := by
    intro j hj1 hjk
    have hrow : ∀ x : V,
        ∑ y, μ x * wWalk A w x y * Real.log (shellOutWeight A w j y) ≤
          μ x * Real.log (shellOutWeight A w (j + 1) x) := by
      intro x
      have hle : ∑ y, μ x * wWalk A w x y * Real.log (shellOutWeight A w j y) ≤
          ∑ y, μ x * wWalk A w x y * Real.log (shellOutWeight A w (j + 1) x) := by
        refine sum_le_sum (fun y _ => ?_)
        unfold wWalk
        by_cases hxy : A x y
        · simp only [hxy, ↓reduceIte]
          have hnn : 0 ≤ μ x * (w y / outWeight A w x) :=
            mul_nonneg (hstat.nonneg x) (div_nonneg (hw y) (hcpos x).le)
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (hshell_pos j hj1 (by omega) y) (hstep_shell j hj1 hjk x y hxy)) hnn
        · simp [hxy]
      have hrow_sum : ∑ y, wWalk A w x y = 1 := by
        unfold wWalk; rw [← sum_filter, ← sum_div]
        have heq : ∑ y ∈ univ.filter (fun y => A x y), w y = outWeight A w x := rfl
        rw [heq, div_self (hcpos x).ne']
      have hcoll : ∑ y, μ x * wWalk A w x y * Real.log (shellOutWeight A w (j + 1) x) =
          μ x * Real.log (shellOutWeight A w (j + 1) x) := by
        have hfac : ∀ y, μ x * wWalk A w x y * Real.log (shellOutWeight A w (j + 1) x) =
            wWalk A w x y * (μ x * Real.log (shellOutWeight A w (j + 1) x)) := fun y => by ring
        simp_rw [hfac, ← sum_mul, hrow_sum, one_mul]
      linarith
    have hsum_all := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hrow x)
    have hL : (∑ x, ∑ y, μ x * wWalk A w x y * Real.log (shellOutWeight A w j y)) =
        ∑ y ∈ suppSet μ, μ y * Real.log (shellOutWeight A w j y) := by
      rw [sum_comm]
      have h1 : (∑ y, ∑ x, μ x * wWalk A w x y * Real.log (shellOutWeight A w j y)) =
          ∑ y, μ y * Real.log (shellOutWeight A w j y) := by
        refine sum_congr rfl (fun y _ => ?_)
        rw [← sum_mul, hstat.balance y]
      rw [h1]; unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun y _ => ?_)
      by_cases h : 0 < μ y
      · rw [ite_eq_left h]
      · have h0 : μ y = 0 := le_antisymm (not_lt.mp h) (hstat.nonneg y)
        rw [ite_eq_right h, h0, zero_mul]
    have hR : (∑ x, μ x * Real.log (shellOutWeight A w (j + 1) x)) =
        ∑ x ∈ suppSet μ, μ x * Real.log (shellOutWeight A w (j + 1) x) := by
      unfold suppSet; rw [sum_filter]
      refine sum_congr rfl (fun x _ => ?_)
      by_cases h : 0 < μ x
      · rw [ite_eq_left h]
      · have h0 : μ x = 0 := le_antisymm (not_lt.mp h) (hstat.nonneg x)
        rw [ite_eq_right h, h0, zero_mul]
    linarith
  have hlog_ge : ∀ j, 1 ≤ j → j ≤ k →
      ∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x) ≤
      ∑ x ∈ suppSet μ, μ x * Real.log (shellOutWeight A w j x) := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; exact le_of_eq (sum_congr rfl (fun x _ => by rw [hshell1 x]))
      · exact le_trans (ih (by omega) (by omega)) (hlog_step j (by omega) hjk)
  -- Sum over `r` and shells `j = 2 .. k`
  have hsum_shells : ((k - 1 : ℕ) : ℝ) * (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) ≤
      ∑ x ∈ suppSet μ, μ x * (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j x)) := by
    calc
      ((k - 1 : ℕ) : ℝ) * (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x))
          = ∑ _j ∈ Icc 2 k, ∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x) := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 1
      _ ≤ ∑ j ∈ Icc 2 k, ∑ x ∈ suppSet μ, μ x * Real.log (shellOutWeight A w j x) :=
            sum_le_sum (fun j hj => hlog_ge j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2)
      _ = ∑ x ∈ suppSet μ, ∑ j ∈ Icc 2 k, μ x * Real.log (shellOutWeight A w j x) := sum_comm
      _ = ∑ x ∈ suppSet μ, μ x * (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j x)) :=
            sum_congr rfl (fun x _ => (mul_sum _ _ _).symm)
  have hcomb : 0 ≤ ∑ v ∈ suppSet μ,
      μ v * (Real.log (inWeight A w v) + (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j v)) -
        (k : ℝ) * Real.log (outWeight A w v)) := by
    have hkcast : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
      have : k = 1 + (k - 1) := by omega
      exact_mod_cast this
    have hpt : ∀ v,
        μ v * (Real.log (inWeight A w v) + (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j v)) -
          (k : ℝ) * Real.log (outWeight A w v)) =
        (μ v * Real.log (inWeight A w v) + μ v * (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j v))) -
        (k : ℝ) * (μ v * Real.log (outWeight A w v)) := fun v => by ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hkcast]; linarith
  have hex : ∃ v ∈ suppSet μ,
      (k : ℝ) * Real.log (outWeight A w v) ≤
        Real.log (inWeight A w v) + ∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j v) := by
    by_contra! hall
    have hne : (suppSet μ).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sum_empty] at hμ_supp
      linarith
    have hlt : ∑ v ∈ suppSet μ,
        μ v * (Real.log (inWeight A w v) + (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j v)) -
          (k : ℝ) * Real.log (outWeight A w v)) < 0 := by
      have h0 : (0 : ℝ) = ∑ _v ∈ suppSet μ, (0 : ℝ) := by simp
      rw [h0]
      refine sum_lt_sum_of_nonempty hne (fun v hv => ?_)
      have hμv : 0 < μ v := (mem_filter.mp hv).2
      have hdiff := hall v hv
      nlinarith
    linarith
  obtain ⟨v, hv, hlog_v⟩ := hex
  have hrv : 0 < inWeight A w v := hin_pos v hv
  have hcv : 0 < outWeight A w v := hcpos v
  -- Apply `log(t) ≤ t - 1` to `r_v / c_v` and each `s_j(v) / c_v` (`j ∈ Icc 2 k`)!
  have hlog_r : Real.log (inWeight A w v) - Real.log (outWeight A w v) ≤
      inWeight A w v / outWeight A w v - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hrv hcv)
    rwa [Real.log_div hrv.ne' hcv.ne'] at h
  have hlog_s : ∑ j ∈ Icc 2 k, (Real.log (shellOutWeight A w j v) - Real.log (outWeight A w v)) ≤
      ∑ j ∈ Icc 2 k, (shellOutWeight A w j v / outWeight A w v - 1) := by
    refine sum_le_sum (fun j hj => ?_)
    have hsj := hshell_pos j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2 v
    have h := Real.log_le_sub_one_of_pos (div_pos hsj hcv)
    rwa [Real.log_div hsj.ne' hcv.ne'] at h
  have hcard_icc : ((Icc 2 k).card : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.card_Icc]; have : k + 1 - 2 = k - 1 := by omega
    rw [this]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hL_eval : (Real.log (inWeight A w v) - Real.log (outWeight A w v)) +
      ∑ j ∈ Icc 2 k, (Real.log (shellOutWeight A w j v) - Real.log (outWeight A w v)) =
      Real.log (inWeight A w v) + (∑ j ∈ Icc 2 k, Real.log (shellOutWeight A w j v)) -
        (k : ℝ) * Real.log (outWeight A w v) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_icc]; ring
  have hR_eval : (inWeight A w v / outWeight A w v - 1) +
      ∑ j ∈ Icc 2 k, (shellOutWeight A w j v / outWeight A w v - 1) =
      (inWeight A w v + ∑ j ∈ Icc 2 k, shellOutWeight A w j v) / outWeight A w v - (k : ℝ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_icc, ← sum_div, add_div]; ring
  have hratio_ge : (k : ℝ) ≤ (inWeight A w v + ∑ j ∈ Icc 2 k, shellOutWeight A w j v) / outWeight A w v := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hratio_ge hcv.le
  rw [div_mul_cancel₀ _ hcv.ne'] at hmul
  exact ⟨v, hv, hmul⟩

/-- **Corollary (`shortcut_free_nonregular_ch_all_q`)**:
**ALL-`q` Caccetta–Häggkvist `CH(q, ∀r)` (`q * r + 1 ≤ |V|`) for EVERY FINITE `q`-FREE
SHORTCUT-FREE DIGRAPH (ARBITRARY NON-REGULAR OUT-DEGREES `∀ x, r ≤ d^+(x)`, ZERO EULERIAN ASSUMPTION!)**
For ANY `q ≥ 3`, ANY `r ≥ 1`, ANY `q`-free digraph `A` that is shortcut-free up to `q - 1`
with `∀ x, r ≤ (outN A x).card` and ANY stationary distribution `μ` of the uniform out-walk `wWalk A 1`:
  `q * r + 1 ≤ Fintype.card V`! -/
theorem shortcut_free_nonregular_ch_all_q (A : V → V → Prop) (q r : ℕ)
    (hq : 3 ≤ q) (hr : 1 ≤ r)
    (hqfree : IsQFree A q) (hsf : IsShortcutFree A (q - 1))
    (hmin : ∀ x, r ≤ (outN A x).card)
    (μ : V → ℝ) (hstat : IsStationary (wWalk A (fun _ => (1 : ℝ))) μ) :
    q * r + 1 ≤ Fintype.card V := by
  have hqfree' : IsQFree A (q - 1) := fun j hj1 hjk => hqfree j hj1 (by omega)
  have hcpos : ∀ x, 0 < outWeight A (fun _ => (1 : ℝ)) x := by
    intro x; unfold outWeight; simp; exact Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (hmin x))
  obtain ⟨v, _, hv_bound⟩ := shortcut_free_all_q_s2_chk A (q - 1) (by omega) hqfree' hsf
    (fun _ => (1 : ℝ)) μ (fun _ => zero_le_one) hcpos hstat
  -- Convert `hv_bound` back to `ℕ` cardinalities!
  set B2 := univ.filter (fun z => ∃ j, 2 ≤ j ∧ j ≤ q - 1 ∧ ExactDist A j v z)
  have hB2_eq : (∑ j ∈ Icc 2 (q - 1), shellOutWeight A (fun _ => (1 : ℝ)) j v) = (B2.card : ℝ) := by
    have hbi : B2 = (Icc 2 (q - 1)).biUnion (fun j => univ.filter (fun z => ExactDist A j v z)) := by
      ext z; simp [B2, and_assoc]
    have hdisj : Set.PairwiseDisjoint (↑(Icc 2 (q - 1)) : Set ℕ)
        (fun j => univ.filter (fun z => ExactDist A j v z)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hzi hzj
      have hi := (mem_filter.mp hzi).2
      have hj := (mem_filter.mp hzj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hj.2 i hlt hi.1
      · exact hi.2 j hgt hj.1
    have hcard : B2.card = ∑ j ∈ Icc 2 (q - 1), (univ.filter (fun z => ExactDist A j v z)).card := by
      rw [hbi, card_biUnion hdisj]
    rw [hcard]; push_cast
    refine sum_congr rfl (fun j _ => ?_)
    unfold shellOutWeight; simp
  have hout_v : outWeight A (fun _ => (1 : ℝ)) v = ((outN A v).card : ℝ) := by unfold outWeight; simp
  have hin_v : inWeight A (fun _ => (1 : ℝ)) v = ((inN A v).card : ℝ) := by unfold inWeight; simp
  rw [hout_v, hin_v, hB2_eq] at hv_bound
  have hv_nat : (q - 1) * (outN A v).card ≤ (inN A v).card + B2.card := by exact_mod_cast hv_bound
  -- `{v}`, `inN A v`, `outN A v`, `B2` are ALL PAIRWISE DISJOINT by `q`-freeness!
  have hv_not_in : v ∉ inN A v := fun h =>
    hqfree 1 (by omega) (by omega) v ⟨v, rfl, (mem_filter.mp h).2⟩
  have hv_not_out : v ∉ outN A v := fun h =>
    hqfree 1 (by omega) (by omega) v ⟨v, rfl, (mem_filter.mp h).2⟩
  have hdisj_in_out : Disjoint (inN A v) (outN A v) := by
    rw [Finset.disjoint_left]
    intro z hzin hzout
    exact hqfree 2 (by omega) (by omega) v ⟨z, ⟨v, rfl, (mem_filter.mp hzout).2⟩, (mem_filter.mp hzin).2⟩
  have hdisj_v_in_out : Disjoint (insert v (inN A v)) (outN A v) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases mem_insert.mp hz1 with rfl | hzin
    · exact hv_not_out hz2
    · exact Finset.disjoint_left.mp hdisj_in_out hzin hz2
  have hdisj_B2 : Disjoint (insert v (inN A v) ∪ outN A v) B2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hzB2
    rcases (mem_filter.mp hzB2).2 with ⟨j, hj2, hjq, hvz, hmin_j⟩
    rcases mem_union.mp hz1 with hvin | hzout
    · rcases mem_insert.mp hvin with rfl | hzin
      · exact hqfree j (by omega) (by omega) z hvz
      · exact hqfree (j + 1) (by omega) (by omega) v ⟨z, hvz, (mem_filter.mp hzin).2⟩
    · exact hmin_j 1 (by omega) ⟨v, rfl, (mem_filter.mp hzout).2⟩
  have hcard_tot : ((insert v (inN A v) ∪ outN A v) ∪ B2).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj_B2, card_union_of_disjoint hdisj_v_in_out,
      card_insert_of_notMem hv_not_in] at hcard_tot
  have hdv : r ≤ (outN A v).card := hmin v
  have hqsplit : q = 1 + (q - 1) := by omega
  have hmul : q * r ≤ q * (outN A v).card := Nat.mul_le_mul_left q hdv
  have hqexp : q * (outN A v).card = (outN A v).card + (q - 1) * (outN A v).card := by
    conv_lhs => rw [hqsplit]
    ring
  omega

/-- **Theorem 8c (`maxOutDeg2_s2_ch2`)**:
Unweighted `S2-CH_2` for EVERY finite oriented graph with `Δ^+ ≤ 2` (WITH ARBITRARY TRANSITIVE TRIANGLES!):
  `∃ v, 2 * (outN A v).card ≤ (inN A v).card + (univ.filter (fun z => Second A v z)).card`! -/
theorem maxOutDeg2_s2_ch2 (A : V → V → Prop) [Nonempty V] (hor : IsOriented A)
    (hmax : ∀ x, (outN A x).card ≤ 2) :
    ∃ v : V, 2 * (outN A v).card ≤ (inN A v).card + (univ.filter (fun z => Second A v z)).card := by
  set secN : V → Finset V := fun x => univ.filter (fun z => Second A x z)
  by_contra! hall
  have hall' : ∀ x : V, (inN A x).card + (secN x).card < 2 * (outN A x).card := hall
  -- Step 1: No vertex can have `d^+(x) = 0`
  have hpos : ∀ x, 1 ≤ (outN A x).card := by
    intro x
    have hx := hall x
    omega
  -- Step 2: No vertex can have `d^+(x) = 1`
  have hno1 : ∀ x, (outN A x).card ≠ 1 := by
    intro x h1
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1
    have hy_mem : y ∈ outN A x := by rw [hy_eq]; exact mem_singleton_self y
    have hxy : A x y := (mem_filter.mp hy_mem).2
    have hsub : outN A y ⊆ secN x := by
      intro z hz
      have hyz : A y z := (mem_filter.mp hz).2
      have hne : x ≠ z := fun h => hor.2 x y hxy (h ▸ hyz)
      have hnxz : ¬ A x z := by
        intro hxz
        have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hy_eq, mem_singleton] at hzm
        subst hzm
        exact hor.1 z hyz
      exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y, hxy, hyz⟩
    have hsec_x : (outN A y).card ≤ (secN x).card := card_le_card hsub
    have hx_bad := hall' x
    have hy_pos := hpos y
    -- Forces `(outN A y).card = 1`!
    have hy1 : (outN A y).card = 1 := by omega
    -- Apply the exact same reasoning to `y`: forces `(inN A y).card = 0`, contradicting `A x y`!
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hy1
    have hz_mem : z ∈ outN A y := by rw [hz_eq]; exact mem_singleton_self z
    have hyz : A y z := (mem_filter.mp hz_mem).2
    have hsub_y : outN A z ⊆ secN y := by
      intro u hu
      have hzu : A z u := (mem_filter.mp hu).2
      have hne : y ≠ u := fun h => hor.2 y z hyz (h ▸ hzu)
      have hnyu : ¬ A y u := by
        intro hyu
        have hum : u ∈ outN A y := mem_filter.mpr ⟨mem_univ u, hyu⟩
        rw [hz_eq, mem_singleton] at hum
        subst hum
        exact hor.1 u hzu
      exact mem_filter.mpr ⟨mem_univ u, hne, hnyu, z, hyz, hzu⟩
    have hsec_y : 1 ≤ (secN y).card := le_trans (hpos z) (card_le_card hsub_y)
    have hiny : 1 ≤ (inN A y).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy⟩⟩
    have hy_bad := hall' y
    omega
  -- Step 3: Every vertex has `d^+(x) = 2`
  have hdeg2 : ∀ x, (outN A x).card = 2 := by
    intro x; have := hpos x; have := hno1 x; have := hmax x; omega
  -- Step 4: Every vertex has `2 ≤ (secN x).card` (via the sink of its 2-element out-neighborhood!)
  have hsec2 : ∀ x, 2 ≤ (secN x).card := by
    intro x
    obtain ⟨y₁, y₂, hne12, hpair⟩ := Finset.card_eq_two.mp (hdeg2 x)
    have hy1_mem : y₁ ∈ outN A x := by rw [hpair]; simp
    have hy2_mem : y₂ ∈ outN A x := by rw [hpair]; simp
    have hxy1 : A x y₁ := (mem_filter.mp hy1_mem).2
    have hxy2 : A x y₂ := (mem_filter.mp hy2_mem).2
    by_cases h12 : A y₁ y₂
    · -- `y₂` is the sink: `outN A y₂ ⊆ secN x`
      have hsub : outN A y₂ ⊆ secN x := by
        intro z hz
        have hy2z : A y₂ z := (mem_filter.mp hz).2
        have hne : x ≠ z := fun h => hor.2 x y₂ hxy2 (h ▸ hy2z)
        have hnxz : ¬ A x z := by
          intro hxz
          have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
          rw [hpair, mem_insert, mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · exact hor.2 z y₂ h12 hy2z
          · exact hor.1 z hy2z
        exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y₂, hxy2, hy2z⟩
      have := card_le_card hsub
      have := hdeg2 y₂
      omega
    · -- `y₁` has no arc to `y₂`: `outN A y₁ ⊆ secN x`
      have hsub : outN A y₁ ⊆ secN x := by
        intro z hz
        have hy1z : A y₁ z := (mem_filter.mp hz).2
        have hne : x ≠ z := fun h => hor.2 x y₁ hxy1 (h ▸ hy1z)
        have hnxz : ¬ A x z := by
          intro hxz
          have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
          rw [hpair, mem_insert, mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · exact hor.1 z hy1z
          · exact h12 hy1z
        exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y₁, hxy1, hy1z⟩
      have := card_le_card hsub
      have := hdeg2 y₁
      omega
  -- Step 5: Handshaking `∑ d^-(x) = ∑ d^+(x) = 2 * |V|` contradicts `∀ x, d^-(x) < 2`!
  have hlt2 : ∀ x, (inN A x).card < 2 := by
    intro x; have := hall' x; have := hdeg2 x; have := hsec2 x; omega
  have hhand : ∑ x, (inN A x).card = ∑ x, (outN A x).card := by
    unfold inN outN
    simp_rw [card_filter]
    rw [sum_comm]
  have hsum_out : ∑ x, (outN A x).card = 2 * Fintype.card V := by
    simp_rw [hdeg2]; simp [mul_comm]
  have hsum_in : ∑ x, (inN A x).card < 2 * Fintype.card V := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := V)) (fun x _ => hlt2 x)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  omega

/-- **Corollary (`maxOutDeg2_ch3`)**:
Every finite `3`-free digraph with `∀ x, (outN A x).card = 2` (WITH ARBITRARY TRANSITIVE TRIANGLES!)
has `7 ≤ Fintype.card V` (1-line consequence of `maxOutDeg2_s2_ch2`)! -/
theorem maxOutDeg2_ch3 (A : V → V → Prop) [Nonempty V] (hq3 : IsQFree A 3)
    (hdeg2 : ∀ x, (outN A x).card = 2) :
    7 ≤ Fintype.card V := by
  have hor : IsOriented A :=
    ⟨fun x hx => hq3 1 (by omega) (by omega) x ⟨x, rfl, hx⟩,
     fun x y hxy hyx => hq3 2 (by omega) (by omega) x ⟨y, ⟨x, rfl, hxy⟩, hyx⟩⟩
  obtain ⟨v, hv⟩ := maxOutDeg2_s2_ch2 A hor (fun x => (hdeg2 x).le)
  set secV := univ.filter (fun z => Second A v z)
  have hv_not_in : v ∉ inN A v := fun h => hor.1 v (mem_filter.mp h).2
  have hv_not_out : v ∉ outN A v := fun h => hor.1 v (mem_filter.mp h).2
  have hdisj1 : Disjoint (inN A v) (outN A v) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact hor.2 v z (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hdisj2 : Disjoint (insert v (inN A v)) (outN A v) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases mem_insert.mp h1 with rfl | hzin
    · exact hv_not_out h2
    · exact Finset.disjoint_left.mp hdisj1 hzin h2
  have hdisj3 : Disjoint (insert v (inN A v) ∪ outN A v) secV := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases (mem_filter.mp h2).2 with ⟨hne, hnvz, y, hvy, hyz⟩
    rcases mem_union.mp h1 with hvin | hzout
    · rcases mem_insert.mp hvin with rfl | hzin
      · exact hne rfl
      · exact hq3 3 (by omega) (by omega) v ⟨z, ⟨y, ⟨v, rfl, hvy⟩, hyz⟩, (mem_filter.mp hzin).2⟩
    · exact hnvz (mem_filter.mp hzout).2
  have hcard := card_le_univ ((insert v (inN A v) ∪ outN A v) ∪ secV)
  rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2, card_insert_of_notMem hv_not_in] at hcard
  have hdv := hdeg2 v
  omega

/-- **Theorem 8d (`eulerian_maxDeg2_log_cbq`)**:
**`Log-CBQ` (Geometric-Mean Eulerian Average Seymour)** for EVERY finite Eulerian oriented graph
with `Δ ≤ 2` (WITH ARBITRARY TRANSITIVE TRIANGLES!):
  `0 ≤ ∑ x ∈ univ.filter (fun x => 0 < (outN A x).card), ((outN A x).card : ℝ) * Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / ((outN A x).card : ℝ))`!
Proof uses the exact `2-to-1` discharging pairing `x ∈ badSet ↦ {y₁, y₂} ⊆ goodSet`
(`-2 log 2 + log 2 + log 2 = 0` exact!). -/
theorem eulerian_maxDeg2_log_cbq (A : V → V → Prop) (hor : IsOriented A)
    (heul : ∀ x, (outN A x).card = (inN A x).card)
    (hmax : ∀ x, (outN A x).card ≤ 2) :
    0 ≤ ∑ x ∈ univ.filter (fun x => 0 < (outN A x).card),
      ((outN A x).card : ℝ) *
        Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / ((outN A x).card : ℝ)) := by
  set secN : V → Finset V := fun x => univ.filter (fun z => Second A x z)
  set posSet : Finset V := univ.filter (fun x => 0 < (outN A x).card)
  set badSet : Finset V := univ.filter (fun x => (outN A x).card = 2 ∧ (secN x).card < 2)
  set goodSet : Finset V := univ.filter (fun x => (outN A x).card = 1 ∧ 2 ≤ (secN x).card)
  have hdeg1_ge : ∀ x y, outN A x = {y} → (outN A y).card ≤ (secN x).card := by
    intro x y hxy_eq
    have hy_mem : y ∈ outN A x := by rw [hxy_eq]; exact mem_singleton_self y
    have hxy : A x y := (mem_filter.mp hy_mem).2
    have hsub : outN A y ⊆ secN x := by
      intro z hz
      have hyz : A y z := (mem_filter.mp hz).2
      have hne : x ≠ z := fun h => hor.2 x y hxy (h ▸ hyz)
      have hnxz : ¬ A x z := by
        intro hxz
        have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hxy_eq, mem_singleton] at hzm
        subst hzm
        exact hor.1 z hyz
      exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, y, hxy, hyz⟩
    exact card_le_card hsub
  -- Every `x ∈ badSet` has `secN x = 1` AND BOTH its out-neighbors `y₁ ≠ y₂` belong to `goodSet` with `inN = {x}`!
  have hbad_pair : ∀ x ∈ badSet,
      (secN x).card = 1 ∧
      ∀ y ∈ outN A x, y ∈ goodSet ∧ inN A y = {x} := by
    intro x hx
    have hcard2 : (outN A x).card = 2 := (mem_filter.mp hx).2.1
    have hsec_lt : (secN x).card < 2 := (mem_filter.mp hx).2.2
    obtain ⟨y₁, y₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hy1_mem : y₁ ∈ outN A x := by rw [hpair]; simp
    have hy2_mem : y₂ ∈ outN A x := by rw [hpair]; simp
    have hxy1 : A x y₁ := (mem_filter.mp hy1_mem).2
    have hxy2 : A x y₂ := (mem_filter.mp hy2_mem).2
    have hno12 : ¬ A y₁ y₂ := by
      intro h12
      have hsub_in : ({x, y₁} : Finset V) ⊆ inN A y₂ := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu1
        · exact mem_filter.mpr ⟨mem_univ u, hxy2⟩
        · rw [mem_singleton.mp hu1]; exact mem_filter.mpr ⟨mem_univ y₁, h12⟩
      have hne_xy1 : x ≠ y₁ := fun h => hor.1 x (h ▸ hxy1)
      have hcard_in : 2 ≤ (inN A y₂).card := (card_pair hne_xy1) ▸ card_le_card hsub_in
      have hcard_out2 : (outN A y₂).card = 2 := by have := heul y₂; have := hmax y₂; omega
      have hsub_sec : outN A y₂ ⊆ secN x := by
        intro z hz
        have hy2z : A y₂ z := (mem_filter.mp hz).2
        have hnez : x ≠ z := fun h => hor.2 x y₂ hxy2 (h ▸ hy2z)
        have hnxz : ¬ A x z := by
          intro hxz
          have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
          rw [hpair, mem_insert, mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · exact hor.2 z y₂ h12 hy2z
          · exact hor.1 z hy2z
        exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₂, hxy2, hy2z⟩
      have := card_le_card hsub_sec; omega
    have hno21 : ¬ A y₂ y₁ := by
      intro h21
      have hsub_in : ({x, y₂} : Finset V) ⊆ inN A y₁ := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu2
        · exact mem_filter.mpr ⟨mem_univ u, hxy1⟩
        · rw [mem_singleton.mp hu2]; exact mem_filter.mpr ⟨mem_univ y₂, h21⟩
      have hne_xy2 : x ≠ y₂ := fun h => hor.1 x (h ▸ hxy2)
      have hcard_in : 2 ≤ (inN A y₁).card := (card_pair hne_xy2) ▸ card_le_card hsub_in
      have hcard_out1 : (outN A y₁).card = 2 := by have := heul y₁; have := hmax y₁; omega
      have hsub_sec : outN A y₁ ⊆ secN x := by
        intro z hz
        have hy1z : A y₁ z := (mem_filter.mp hz).2
        have hnez : x ≠ z := fun h => hor.2 x y₁ hxy1 (h ▸ hy1z)
        have hnxz : ¬ A x z := by
          intro hxz
          have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
          rw [hpair, mem_insert, mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · exact hor.1 z hy1z
          · exact hor.2 z y₁ h21 hy1z
        exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₁, hxy1, hy1z⟩
      have := card_le_card hsub_sec; omega
    have hsub1 : outN A y₁ ⊆ secN x := by
      intro z hz
      have hy1z : A y₁ z := (mem_filter.mp hz).2
      have hnez : x ≠ z := fun h => hor.2 x y₁ hxy1 (h ▸ hy1z)
      have hnxz : ¬ A x z := by
        intro hxz
        have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hpair, mem_insert, mem_singleton] at hzm
        rcases hzm with rfl | rfl
        · exact hor.1 z hy1z
        · exact hno12 hy1z
      exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₁, hxy1, hy1z⟩
    have hsub2 : outN A y₂ ⊆ secN x := by
      intro z hz
      have hy2z : A y₂ z := (mem_filter.mp hz).2
      have hnez : x ≠ z := fun h => hor.2 x y₂ hxy2 (h ▸ hy2z)
      have hnxz : ¬ A x z := by
        intro hxz
        have hzm : z ∈ outN A x := mem_filter.mpr ⟨mem_univ z, hxz⟩
        rw [hpair, mem_insert, mem_singleton] at hzm
        rcases hzm with rfl | rfl
        · exact hno21 hy2z
        · exact hor.1 z hy2z
      exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, y₂, hxy2, hy2z⟩
    have hin1_pos : 1 ≤ (inN A y₁).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy1⟩⟩
    have hin2_pos : 1 ≤ (inN A y₂).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy2⟩⟩
    have hcard_y1 : (outN A y₁).card = 1 := by have := card_le_card hsub1; have := heul y₁; omega
    have hcard_y2 : (outN A y₂).card = 1 := by have := card_le_card hsub2; have := heul y₂; omega
    obtain ⟨z₁, hz1_eq⟩ := Finset.card_eq_one.mp hcard_y1
    obtain ⟨z₂, hz2_eq⟩ := Finset.card_eq_one.mp hcard_y2
    have hsec1 : (secN x).card = 1 := by have := card_le_card hsub1; omega
    have hz12 : z₁ = z₂ := by
      by_contra hnez
      have hsub_pair : ({z₁, z₂} : Finset V) ⊆ secN x := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu2
        · exact hsub1 (by rw [hz1_eq]; exact mem_singleton_self u)
        · rw [mem_singleton.mp hu2]; exact hsub2 (by rw [hz2_eq]; exact mem_singleton_self z₂)
      have h2 : 2 ≤ (secN x).card := (card_pair hnez) ▸ card_le_card hsub_pair
      omega
    subst hz12
    have hz1_m1 : z₁ ∈ outN A y₁ := by rw [hz1_eq]; exact mem_singleton_self z₁
    have hz1_m2 : z₁ ∈ outN A y₂ := by rw [hz2_eq]; exact mem_singleton_self z₁
    have hy1z1 : A y₁ z₁ := (mem_filter.mp hz1_m1).2
    have hy2z1 : A y₂ z₁ := (mem_filter.mp hz1_m2).2
    have hsub_inz : ({y₁, y₂} : Finset V) ⊆ inN A z₁ := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu2
      · exact mem_filter.mpr ⟨mem_univ u, hy1z1⟩
      · rw [mem_singleton.mp hu2]; exact mem_filter.mpr ⟨mem_univ y₂, hy2z1⟩
    have hcard_outz : 2 ≤ (outN A z₁).card := by
      have h2 : 2 ≤ (inN A z₁).card := (card_pair hne12) ▸ card_le_card hsub_inz
      have := heul z₁; omega
    have hsec_y1 : 2 ≤ (secN y₁).card := le_trans hcard_outz (hdeg1_ge y₁ z₁ hz1_eq)
    have hsec_y2 : 2 ≤ (secN y₂).card := le_trans hcard_outz (hdeg1_ge y₂ z₁ hz2_eq)
    have hiny1 : inN A y₁ = {x} := by
      have hc1 : (inN A y₁).card = 1 := by rw [← heul y₁, hcard_y1]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have hxin : x ∈ inN A y₁ := mem_filter.mpr ⟨mem_univ x, hxy1⟩
      rw [hu, mem_singleton] at hxin; rw [hu, hxin]
    have hiny2 : inN A y₂ = {x} := by
      have hc2 : (inN A y₂).card = 1 := by rw [← heul y₂, hcard_y2]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
      have hxin : x ∈ inN A y₂ := mem_filter.mpr ⟨mem_univ x, hxy2⟩
      rw [hu, mem_singleton] at hxin; rw [hu, hxin]
    refine ⟨hsec1, fun y hy => ?_⟩
    rw [hpair, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨mem_filter.mpr ⟨mem_univ y, hcard_y1, hsec_y1⟩, hiny1⟩
    · exact ⟨mem_filter.mpr ⟨mem_univ y, hcard_y2, hsec_y2⟩, hiny2⟩
  -- Prove `2 * badSet.card ≤ goodSet.card` via disjoint union `badSet.biUnion (outN A) ⊆ goodSet`!
  have h2bad_le_good : 2 * badSet.card ≤ goodSet.card := by
    have hbi_sub : badSet.biUnion (outN A) ⊆ goodSet := by
      intro y hy
      rcases mem_biUnion.mp hy with ⟨x, hx, hyx⟩
      exact ((hbad_pair x hx).2 y hyx).1
    have hdisj : Set.PairwiseDisjoint (↑badSet : Set V) (outN A) := by
      intro x₁ hx₁ x₂ hx₂ hne
      change Disjoint (outN A x₁) (outN A x₂)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hin1 := ((hbad_pair x₁ hx₁).2 y hy1).2
      have hin2 := ((hbad_pair x₂ hx₂).2 y hy2).2
      have hmem : x₁ ∈ ({x₂} : Finset V) := by rw [← hin2, hin1]; exact mem_singleton_self x₁
      exact hne (mem_singleton.mp hmem)
    have hcard_bi : (badSet.biUnion (outN A)).card = 2 * badSet.card := by
      rw [card_biUnion hdisj]
      have hconst : ∑ x ∈ badSet, (outN A x).card = ∑ _x ∈ badSet, 2 :=
        sum_congr rfl (fun x hx => (mem_filter.mp hx).2.1)
      rw [hconst, sum_const, smul_eq_mul, mul_comm]
    exact hcard_bi ▸ card_le_card hbi_sub
  -- Vertex-wise lower bound in terms of `Real.log 2`:
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpt : ∀ x ∈ posSet,
      ((if x ∈ goodSet then (1 : ℝ) else 0) - (if x ∈ badSet then (2 : ℝ) else 0)) * Real.log 2 ≤
        ((outN A x).card : ℝ) * Real.log (((secN x).card : ℝ) / ((outN A x).card : ℝ)) := by
    intro x hx
    have hd_pos : 0 < (outN A x).card := (mem_filter.mp hx).2
    by_cases hbad : x ∈ badSet
    · have hnotg : x ∉ goodSet := fun hg => by
        have := (mem_filter.mp hbad).2.1; have := (mem_filter.mp hg).2.1; omega
      have hcard2 := (mem_filter.mp hbad).2.1
      have hsec1 := (hbad_pair x hbad).1
      simp only [hbad, hnotg, ↓reduceIte, hcard2, hsec1]
      push_cast
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; linarith
    · by_cases hgood : x ∈ goodSet
      · have hcard1 := (mem_filter.mp hgood).2.1
        have hsec2 := (mem_filter.mp hgood).2.2
        simp only [hbad, hgood, ↓reduceIte, hcard1]
        push_cast
        rw [div_one, sub_zero, one_mul, one_mul]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hsec2)
      · simp only [hbad, hgood, ↓reduceIte, sub_self, zero_mul]
        -- Neither bad nor good: `d^+(x) ≤ d^{++}(x)`!
        have hle_sec : (outN A x).card ≤ (secN x).card := by
          have hle2 := hmax x
          by_cases hd1 : (outN A x).card = 1
          · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hd1
            have hy_mem : y ∈ outN A x := by rw [hy_eq]; exact mem_singleton_self y
            have hxy : A x y := (mem_filter.mp hy_mem).2
            have hiny : 1 ≤ (inN A y).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxy⟩⟩
            have := hdeg1_ge x y hy_eq; have := heul y; omega
          · have hd2 : (outN A x).card = 2 := by omega
            by_contra hlt
            exact hbad (mem_filter.mpr ⟨mem_univ x, hd2, by omega⟩)
        have hratio : (1 : ℝ) ≤ ((secN x).card : ℝ) / ((outN A x).card : ℝ) := by
          have hd_r : (0 : ℝ) < ((outN A x).card : ℝ) := by exact_mod_cast hd_pos
          rw [one_le_div hd_r]; exact_mod_cast hle_sec
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hratio)
  have hsum := sum_le_sum hpt
  have hL :
      (∑ x ∈ posSet, ((if x ∈ goodSet then (1 : ℝ) else 0) - (if x ∈ badSet then (2 : ℝ) else 0)) * Real.log 2) =
      ((goodSet.card : ℝ) - 2 * (badSet.card : ℝ)) * Real.log 2 := by
    rw [← sum_mul, sum_sub_distrib]
    have hg_sub : goodSet ⊆ posSet := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega⟩
    have hb_sub : badSet ⊆ posSet := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega⟩
    have h1 : (∑ x ∈ posSet, if x ∈ goodSet then (1 : ℝ) else 0) = (goodSet.card : ℝ) := by
      rw [← sum_filter]
      have hfeq : posSet.filter (fun x => x ∈ goodSet) = goodSet := by
        ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hg_sub h, h⟩⟩
      rw [hfeq]; simp
    have h2 : (∑ x ∈ posSet, if x ∈ badSet then (2 : ℝ) else 0) = 2 * (badSet.card : ℝ) := by
      rw [← sum_filter]
      have hfeq : posSet.filter (fun x => x ∈ badSet) = badSet := by
        ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hb_sub h, h⟩⟩
      rw [hfeq]; simp [mul_comm]
    rw [h1, h2]
  have hdiff_nn : (0 : ℝ) ≤ (goodSet.card : ℝ) - 2 * (badSet.card : ℝ) := by
    have : (2 * badSet.card : ℝ) ≤ (goodSet.card : ℝ) := by exact_mod_cast h2bad_le_good
    linarith
  have hprod_nn : 0 ≤ ((goodSet.card : ℝ) - 2 * (badSet.card : ℝ)) * Real.log 2 :=
    mul_nonneg hdiff_nn hlog2_nn
  linarith

/-- **Theorem 8e (`tournament_pointwise_bounded_defect`)**:
Sharp universal bounded tournament defect (never diverges as `d_z → ∞`!):
For EVERY finite tournament `A`, EVERY `w ≥ 0` with `Aw ≥ 1`, and EVERY vertex `z`:
  `-logDefectPhi (max 0 (1 - secondInWeight A w z)) ≤ Real.log (outWeight A w z) + secondInWeight A w z - 1`
(in particular `-(1 - Real.log 2) ≤ Real.log (outWeight A w z) + secondInWeight A w z - 1` ALWAYS!). -/
theorem tournament_pointwise_bounded_defect (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) (z : V) :
    -logDefectPhi (max 0 (1 - secondInWeight A w z)) ≤
      Real.log (outWeight A w z) + secondInWeight A w z - 1 := by
  have hud := (tournament_u_add_d_eq_c A ht w z).2
  have hquad := tournament_sharp_dom_quadratic A ht w hw hc z
  have hwDnn : 0 ≤ domOutWeight A w z := sum_nonneg (fun x _ => hw x)
  have hsqnn : 0 ≤ ∑ x ∈ domOutN A z, (w x) ^ 2 := sum_nonneg (fun x _ => sq_nonneg (w x))
  have hcle : 1 + domOutWeight A w z / 2 ≤ outWeight A w z := by
    by_cases hwDpos : 0 < domOutWeight A w z
    · have : domOutWeight A w z * 2 ≤ domOutWeight A w z * (2 * secondInWeight A w z + domOutWeight A w z) := by
        nlinarith
      nlinarith
    · have hwD0 : domOutWeight A w z = 0 := le_antisymm (not_lt.mp hwDpos) hwDnn
      linarith [hc z]
  by_cases hu1 : 1 ≤ secondInWeight A w z
  · have hmax0 : max (0 : ℝ) (1 - secondInWeight A w z) = 0 := max_eq_left (by linarith)
    rw [hmax0]; unfold logDefectPhi; simp only [add_zero, Real.log_one, sub_self, neg_zero]
    have hlog0 : 0 ≤ Real.log (outWeight A w z) := Real.log_nonneg (hc z)
    linarith
  · push Not at hu1
    have hmax1 : max (0 : ℝ) (1 - secondInWeight A w z) = 1 - secondInWeight A w z :=
      max_eq_right (by linarith)
    rw [hmax1]
    have hc_ge : 1 + (1 - secondInWeight A w z) ≤ outWeight A w z := by linarith
    have hlog_ge : Real.log (1 + (1 - secondInWeight A w z)) ≤ Real.log (outWeight A w z) :=
      Real.log_le_log (by linarith) hc_ge
    unfold logDefectPhi
    linarith

/-- **Theorem 8f (`weighted_maxOutDeg2_seymour`)**:
Weighted Seymour's Second Neighborhood Conjecture for EVERY finite oriented graph with `Δ^+ ≤ 2`
(WITH ARBITRARY TRANSITIVE TRIANGLES!) and EVERY `w ≥ 0`:
  `∃ v, outWeight A w v ≤ secondOutWeight A w v` (5-line proof at `argmin_x (outWeight A w x)`!). -/
theorem weighted_maxOutDeg2_seymour (A : V → V → Prop) [Nonempty V] (hor : IsOriented A)
    (hmax : ∀ x, (outN A x).card ≤ 2) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ v, outWeight A w v ≤ secondOutWeight A w v := by
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (univ : Finset V) (outWeight A w) univ_nonempty
  refine ⟨v, ?_⟩
  have hle2 := hmax v
  by_cases hc0 : (outN A v).card = 0
  · have hemp : outN A v = ∅ := card_eq_zero.mp hc0
    have hout0 : outWeight A w v = 0 := by unfold outWeight; rw [hemp, sum_empty]
    rw [hout0]
    exact sum_nonneg (fun z _ => hw z)
  · by_cases hc1 : (outN A v).card = 1
    · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc1
      have hy_mem : y ∈ outN A v := by rw [hy_eq]; exact mem_singleton_self y
      have hvy : A v y := (mem_filter.mp hy_mem).2
      have hsub : outN A y ⊆ univ.filter (fun z => Second A v z) := by
        intro z hz
        have hyz : A y z := (mem_filter.mp hz).2
        have hne : v ≠ z := fun h => hor.2 v y hvy (h ▸ hyz)
        have hnvz : ¬ A v z := by
          intro hvz
          have hzm : z ∈ outN A v := mem_filter.mpr ⟨mem_univ z, hvz⟩
          rw [hy_eq, mem_singleton] at hzm
          subst hzm
          exact hor.1 z hyz
        exact mem_filter.mpr ⟨mem_univ z, hne, hnvz, y, hvy, hyz⟩
      exact le_trans (hvmin y (mem_univ y)) (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z))
    · have hc2 : (outN A v).card = 2 := by omega
      obtain ⟨y₁, y₂, hne12, hpair⟩ := Finset.card_eq_two.mp hc2
      have hy1_mem : y₁ ∈ outN A v := by rw [hpair]; simp
      have hy2_mem : y₂ ∈ outN A v := by rw [hpair]; simp
      have hvy1 : A v y₁ := (mem_filter.mp hy1_mem).2
      have hvy2 : A v y₂ := (mem_filter.mp hy2_mem).2
      by_cases h12 : A y₁ y₂
      · have hsub : outN A y₂ ⊆ univ.filter (fun z => Second A v z) := by
          intro z hz
          have hy2z : A y₂ z := (mem_filter.mp hz).2
          have hne : v ≠ z := fun h => hor.2 v y₂ hvy2 (h ▸ hy2z)
          have hnvz : ¬ A v z := by
            intro hvz
            have hzm : z ∈ outN A v := mem_filter.mpr ⟨mem_univ z, hvz⟩
            rw [hpair, mem_insert, mem_singleton] at hzm
            rcases hzm with rfl | rfl
            · exact hor.2 z y₂ h12 hy2z
            · exact hor.1 z hy2z
          exact mem_filter.mpr ⟨mem_univ z, hne, hnvz, y₂, hvy2, hy2z⟩
        exact le_trans (hvmin y₂ (mem_univ y₂)) (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z))
      · have hsub : outN A y₁ ⊆ univ.filter (fun z => Second A v z) := by
          intro z hz
          have hy1z : A y₁ z := (mem_filter.mp hz).2
          have hne : v ≠ z := fun h => hor.2 v y₁ hvy1 (h ▸ hy1z)
          have hnvz : ¬ A v z := by
            intro hvz
            have hzm : z ∈ outN A v := mem_filter.mpr ⟨mem_univ z, hvz⟩
            rw [hpair, mem_insert, mem_singleton] at hzm
            rcases hzm with rfl | rfl
            · exact hor.1 z hy1z
            · exact h12 hy1z
          exact mem_filter.mpr ⟨mem_univ z, hne, hnvz, y₁, hvy1, hy1z⟩
        exact le_trans (hvmin y₁ (mem_univ y₁)) (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z))

/-- **Theorem 8g (`reg3_log_cbq`)**:
**`Log-CBQ` (Geometric-Mean Average Seymour)** for EVERY finite `3`-regular oriented graph
(WITH ARBITRARY TRANSITIVE TRIANGLES!):
  `0 ≤ ∑ x, (3 : ℝ) * Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / 3)`!
Proof: Every `x` has `2 ≤ d^{++}(x)`; every `x` with `d^{++}(x) = 2` has `outN A x` inducing a
directed `C_3` whose 3 vertices all have `4 ≤ d^{++}(u)` and `inN(u) ∩ Bad ≤ 2`, giving
`3 * |Bad| ≤ 2 * |Good|` and total log-sum `≥ (3/2) * |Bad| * log(256 / 243) ≥ 0`! -/
theorem reg3_log_cbq (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 3) (hin : ∀ x, (inN A x).card = 3) :
    0 ≤ ∑ x : V, (3 : ℝ) *
      Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / 3) := by
  set secN : V → Finset V := fun x => univ.filter (fun z => Second A x z)
  set badSet : Finset V := univ.filter (fun x => (secN x).card < 3)
  set goodSet : Finset V := univ.filter (fun x => 4 ≤ (secN x).card)
  -- Helper: for any `x` and any `u ∈ outN A x`, `outN A u \ outN A x ⊆ secN x`.
  have hdiff_sub : ∀ x u, u ∈ outN A x → outN A u \ outN A x ⊆ secN x := by
    intro x u hux z hz
    rw [mem_sdiff] at hz
    have hxu : A x u := (mem_filter.mp hux).2
    have huz : A u z := (mem_filter.mp hz.1).2
    have hne : x ≠ z := fun h => hor.2 x u hxu (h ▸ huz)
    have hnxz : ¬ A x z := fun hxz => hz.2 (mem_filter.mpr ⟨mem_univ z, hxz⟩)
    exact mem_filter.mpr ⟨mem_univ z, hne, hnxz, u, hxu, huz⟩
  -- Helper: in any oriented graph, `2 * ∑ u ∈ S, (outN A u ∩ S).card ≤ S.card * (S.card - 1)`.
  have hor_edge_bound : ∀ S : Finset V, 2 * ∑ u ∈ S, (outN A u ∩ S).card ≤ S.card * (S.card - 1) := by
    intro S
    have hsum_in : ∑ u ∈ S, (outN A u ∩ S).card = ∑ u ∈ S, (inN A u ∩ S).card := by
      have h1 : ∀ u ∈ S, (outN A u ∩ S).card = ∑ v ∈ S, if A u v then 1 else 0 := by
        intro u _
        have hfeq : outN A u ∩ S = S.filter (fun v => A u v) := by
          ext v; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      have h2 : ∀ v ∈ S, (inN A v ∩ S).card = ∑ u ∈ S, if A u v then 1 else 0 := by
        intro v _
        have hfeq : inN A v ∩ S = S.filter (fun u => A u v) := by
          ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hpt : ∀ u ∈ S, (outN A u ∩ S).card + (inN A u ∩ S).card ≤ S.card - 1 := by
      intro u hu
      have hdisj : Disjoint (outN A u ∩ S) (inN A u ∩ S) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact hor.2 u v (mem_filter.mp (mem_inter.mp hv1).1).2 (mem_filter.mp (mem_inter.mp hv2).1).2
      have hsub : (outN A u ∩ S) ∪ (inN A u ∩ S) ⊆ S.erase u := by
        intro v hv
        rcases mem_union.mp hv with hv1 | hv2
        · have hvS := (mem_inter.mp hv1).2
          have huv := (mem_filter.mp (mem_inter.mp hv1).1).2
          exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ huv), hvS⟩
        · have hvS := (mem_inter.mp hv2).2
          have hvu := (mem_filter.mp (mem_inter.mp hv2).1).2
          exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ hvu), hvS⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hu] at hc
      exact hc
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← hsum_in, sum_const, smul_eq_mul] at hsum
    omega
  -- Claim 1: Every vertex has `2 ≤ (secN x).card`.
  have hge2 : ∀ x, 2 ≤ (secN x).card := by
    intro x
    have hbd := hor_edge_bound (outN A x)
    rw [hout x] at hbd
    have hex : ∃ u ∈ outN A x, (outN A u ∩ outN A x).card ≤ 1 := by
      by_contra! hall
      have hsum : ∑ u ∈ outN A x, 2 ≤ ∑ u ∈ outN A x, (outN A u ∩ outN A x).card :=
        sum_le_sum (fun u hu => hall u hu)
      rw [sum_const, hout x, smul_eq_mul] at hsum
      omega
    obtain ⟨u, hux, hule1⟩ := hex
    have hcard := card_le_card (hdiff_sub x u hux)
    have hsdiff : (outN A u \ outN A x).card = (outN A u).card - (outN A u ∩ outN A x).card := by
      have := Finset.card_sdiff_add_card_inter (outN A u) (outN A x); omega
    have hou := hout u
    omega
  -- Claim 2: Every `x ∈ badSet` has `(secN x).card = 2`, and EVERY `u ∈ outN A x` satisfies
  -- `u ∈ goodSet` AND `∃ c ∈ outN A x, A c u`.
  have hbad_struct : ∀ x ∈ badSet,
      (secN x).card = 2 ∧
      ∀ u ∈ outN A x, u ∈ goodSet ∧ ∃ c ∈ outN A x, A c u := by
    intro x hx
    have hlt3 : (secN x).card < 3 := (mem_filter.mp hx).2
    have hsec2 : (secN x).card = 2 := by have := hge2 x; omega
    -- Every `u ∈ outN A x` has `(outN A u ∩ outN A x).card ≥ 1`.
    have hge1 : ∀ u ∈ outN A x, 1 ≤ (outN A u ∩ outN A x).card := by
      intro u hu
      have hcard := card_le_card (hdiff_sub x u hu)
      have hsdiff : (outN A u \ outN A x).card = (outN A u).card - (outN A u ∩ outN A x).card := by
        have := Finset.card_sdiff_add_card_inter (outN A u) (outN A x); omega
      have hou := hout u
      omega
    -- Since `∑_{u ∈ outN A x} (outN A u ∩ outN A x).card ≤ 3` and `(outN A x).card = 3`,
    -- EVERY `u ∈ outN A x` has `(outN A u ∩ outN A x).card = 1`!
    have heq1 : ∀ u ∈ outN A x, (outN A u ∩ outN A x).card = 1 := by
      have hbd := hor_edge_bound (outN A x)
      rw [hout x] at hbd
      have hsum_le3 : ∑ u ∈ outN A x, (outN A u ∩ outN A x).card ≤ 3 := by omega
      intro u hu
      by_contra hne1
      have hge2_u : 2 ≤ (outN A u ∩ outN A x).card := by have := hge1 u hu; omega
      have hrest : ∑ v ∈ (outN A x).erase u, 1 ≤ ∑ v ∈ (outN A x).erase u, (outN A v ∩ outN A x).card :=
        sum_le_sum (fun v hv => hge1 v (mem_of_mem_erase hv))
      rw [sum_const, card_erase_of_mem hu, hout x, smul_eq_mul] at hrest
      have hsplit := Finset.add_sum_erase (outN A x) (fun v => (outN A v ∩ outN A x).card) hu
      omega
    -- Consequently `outN A u \ outN A x = secN x` for EVERY `u ∈ outN A x`!
    have hsdiff_eq : ∀ u ∈ outN A x, outN A u \ outN A x = secN x := by
      intro u hu
      refine Finset.eq_of_subset_of_card_le (hdiff_sub x u hu) ?_
      have hsdiff : (outN A u \ outN A x).card = (outN A u).card - (outN A u ∩ outN A x).card := by
        have := Finset.card_sdiff_add_card_inter (outN A u) (outN A x); omega
      rw [hsdiff, hout u, heq1 u hu, hsec2]
    -- Therefore EVERY `p ∈ secN x` satisfies `inN A p = outN A x`!
    have hin_p : ∀ p ∈ secN x, inN A p = outN A x := by
      intro p hp
      have hsub : outN A x ⊆ inN A p := by
        intro u hu
        have hp' : p ∈ outN A u \ outN A x := by rw [hsdiff_eq u hu]; exact hp
        exact mem_filter.mpr ⟨mem_univ u, (mem_filter.mp (mem_sdiff.mp hp').1).2⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hout x, hin p])).symm
    -- Pick a witness `p ∈ secN x` (since `(secN x).card = 2 > 0`).
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < (secN x).card)
    have hp_not_outx : p ∉ outN A x := by
      have hp' := (mem_filter.mp hp_mem).2.2.1
      exact fun h => hp' (mem_filter.mp h).2
    refine ⟨hsec2, fun u hu => ?_⟩
    -- Inside the 3-element set `outN A x`, every vertex has internal out-degree 1, so `u → b → c → u`!
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (heq1 u hu)
    have hb_mem : b ∈ outN A u ∩ outN A x := by rw [hb_eq]; exact mem_singleton_self b
    have hub : A u b := (mem_filter.mp (mem_inter.mp hb_mem).1).2
    have hbx : b ∈ outN A x := (mem_inter.mp hb_mem).2
    have hne_ub : u ≠ b := fun h => hor.1 u (h ▸ hub)
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (heq1 b hbx)
    have hc_mem : c ∈ outN A b ∩ outN A x := by rw [hc_eq]; exact mem_singleton_self c
    have hbc : A b c := (mem_filter.mp (mem_inter.mp hc_mem).1).2
    have hcx : c ∈ outN A x := (mem_inter.mp hc_mem).2
    have hne_bc : b ≠ c := fun h => hor.1 b (h ▸ hbc)
    have hne_uc : u ≠ c := fun h => hor.2 u b hub (h ▸ hbc)
    -- `c`'s unique internal out-neighbor in `outN A x` must be `u`!
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (heq1 c hcx)
    have hd_mem : d ∈ outN A c ∩ outN A x := by rw [hd_eq]; exact mem_singleton_self d
    have hcd : A c d := (mem_filter.mp (mem_inter.mp hd_mem).1).2
    have hdx : d ∈ outN A x := (mem_inter.mp hd_mem).2
    have htriple : outN A x = {u, b, c} := by
      have hsub : ({u, b, c} : Finset V) ⊆ outN A x := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv'
        · exact hu
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact hbx
          · rw [mem_singleton.mp hv'']; exact hcx
      have hcard3 : ({u, b, c} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne_ub, hne_uc]), card_pair hne_bc]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hout x, hcard3])).symm
    have hdu : d = u := by
      rw [htriple, mem_insert, mem_insert, mem_singleton] at hdx
      rcases hdx with h | h | h
      · exact h
      · exact absurd (h ▸ hcd) (fun hcb => hor.2 b c hbc hcb)
      · exact absurd (h ▸ hcd) (hor.1 c)
    have hcu : A c u := hdu ▸ hcd
    -- Now prove `insert c (outN A p) ⊆ secN u` and `c ∉ outN A p`!
    have hup : A u p := (mem_filter.mp (by rw [hin_p p hp_mem]; exact hu : u ∈ inN A p)).2
    have hcp : A c p := (mem_filter.mp (by rw [hin_p p hp_mem]; exact hcx : c ∈ inN A p)).2
    have hc_sec : c ∈ secN u :=
      mem_filter.mpr ⟨mem_univ c, hne_uc, fun huc => hor.2 c u hcu huc, b, hub, hbc⟩
    have houtp_sub : outN A p ⊆ secN u := by
      intro z hz
      have hpz : A p z := (mem_filter.mp hz).2
      have hnez : u ≠ z := fun h => hor.2 u p hup (h ▸ hpz)
      have hnuz : ¬ A u z := by
        intro huz
        have hz_mem : z ∈ outN A u := mem_filter.mpr ⟨mem_univ z, huz⟩
        by_cases hzx : z ∈ outN A x
        · have hzp : A z p := (mem_filter.mp (by rw [hin_p p hp_mem]; exact hzx : z ∈ inN A p)).2
          exact hor.2 z p hzp hpz
        · have hzsec : z ∈ secN x := by
            rw [← hsdiff_eq u hu]; exact mem_sdiff.mpr ⟨hz_mem, hzx⟩
          have hp_in_z : p ∈ inN A z := mem_filter.mpr ⟨mem_univ p, hpz⟩
          rw [hin_p z hzsec] at hp_in_z
          exact hp_not_outx hp_in_z
      exact mem_filter.mpr ⟨mem_univ z, hnez, hnuz, p, hup, hpz⟩
    have hc_not_outp : c ∉ outN A p := fun h => hor.2 c p hcp (mem_filter.mp h).2
    have hsub_u : insert c (outN A p) ⊆ secN u := insert_subset hc_sec houtp_sub
    have hcard_u := card_le_card hsub_u
    rw [card_insert_of_notMem hc_not_outp, hout p] at hcard_u
    exact ⟨mem_filter.mpr ⟨mem_univ u, hcard_u⟩, c, hcx, hcu⟩
  -- Claim 3: Double counting `Bad → Good` gives `3 * badSet.card ≤ 2 * goodSet.card`.
  have h3bad_le_2good : 3 * badSet.card ≤ 2 * goodSet.card := by
    have hL : ∑ x ∈ badSet, (outN A x ∩ goodSet).card = 3 * badSet.card := by
      have hcongr : ∀ x ∈ badSet, (outN A x ∩ goodSet).card = 3 := by
        intro x hx
        have hsub : outN A x ⊆ goodSet := fun u hu => ((hbad_struct x hx).2 u hu).1
        rw [Finset.inter_eq_left.mpr hsub, hout x]
      rw [sum_congr rfl hcongr, sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ x ∈ badSet, (outN A x ∩ goodSet).card = ∑ u ∈ goodSet, (inN A u ∩ badSet).card := by
      have h1 : ∀ x ∈ badSet, (outN A x ∩ goodSet).card = ∑ u ∈ goodSet, if A x u then 1 else 0 := by
        intro x _
        have hfeq : outN A x ∩ goodSet = goodSet.filter (fun u => A x u) := by
          ext u; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      have h2 : ∀ u ∈ goodSet, (inN A u ∩ badSet).card = ∑ x ∈ badSet, if A x u then 1 else 0 := by
        intro u _
        have hfeq : inN A u ∩ badSet = badSet.filter (fun x => A x u) := by
          ext x; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hR : ∑ u ∈ goodSet, (inN A u ∩ badSet).card ≤ 2 * goodSet.card := by
      have hpt : ∀ u ∈ goodSet, (inN A u ∩ badSet).card ≤ 2 := by
        intro u hu
        by_cases hemp : (inN A u ∩ badSet).Nonempty
        · obtain ⟨x, hx_inter⟩ := hemp
          have hxu : A x u := (mem_filter.mp (mem_inter.mp hx_inter).1).2
          have hxbad : x ∈ badSet := (mem_inter.mp hx_inter).2
          have hux : u ∈ outN A x := mem_filter.mpr ⟨mem_univ u, hxu⟩
          obtain ⟨c, hcx, hcu⟩ := ((hbad_struct x hxbad).2 u hux).2
          have hcgood : c ∈ goodSet := ((hbad_struct x hxbad).2 c hcx).1
          have hc_not_bad : c ∉ badSet := fun hb => by
            have := (mem_filter.mp hcgood).2; have := (mem_filter.mp hb).2; omega
          have hcin : c ∈ inN A u := mem_filter.mpr ⟨mem_univ c, hcu⟩
          have hsub : inN A u ∩ badSet ⊆ (inN A u).erase c := by
            intro v hv
            have hvin := (mem_inter.mp hv).1
            have hvbad := (mem_inter.mp hv).2
            exact mem_erase.mpr ⟨fun h => hc_not_bad (h ▸ hvbad), hvin⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem hcin, hin u] at hc
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, card_empty]; omega
      have hsum := sum_le_sum hpt
      rw [sum_const, smul_eq_mul, mul_comm] at hsum
      exact hsum
    omega
  -- Claim 4: Vertex-wise log lower bound & `2 log(2/3) + 3 log(4/3) = log(256/243) ≥ 0`!
  have hpt : ∀ x : V,
      ((if x ∈ goodSet then (3 : ℝ) * Real.log (4 / 3) else 0) +
        (if x ∈ badSet then (3 : ℝ) * Real.log (2 / 3) else 0)) ≤
      (3 : ℝ) * Real.log (((secN x).card : ℝ) / 3) := by
    intro x
    by_cases hbad : x ∈ badSet
    · have hnotg : x ∉ goodSet := fun hg => by
        have := (mem_filter.mp hbad).2; have := (mem_filter.mp hg).2; omega
      have hsec2 := (hbad_struct x hbad).1
      simp only [hbad, hnotg, ↓reduceIte, zero_add, hsec2]
      norm_num
    · by_cases hgood : x ∈ goodSet
      · simp only [hbad, hgood, ↓reduceIte, add_zero]
        have h4 : (4 : ℝ) ≤ ((secN x).card : ℝ) := by exact_mod_cast (mem_filter.mp hgood).2
        have hle : (4 / 3 : ℝ) ≤ ((secN x).card : ℝ) / 3 := by linarith
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hle) (by norm_num)
      · simp only [hbad, hgood, ↓reduceIte, add_zero]
        have hge3 : 3 ≤ (secN x).card := by
          by_contra hlt; exact hbad (mem_filter.mpr ⟨mem_univ x, by omega⟩)
        have hge1 : (1 : ℝ) ≤ ((secN x).card : ℝ) / 3 := by
          have : (3 : ℝ) ≤ ((secN x).card : ℝ) := by exact_mod_cast hge3
          linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hpt x)
  have hL :
      (∑ x : V, ((if x ∈ goodSet then (3 : ℝ) * Real.log (4 / 3) else 0) +
        (if x ∈ badSet then (3 : ℝ) * Real.log (2 / 3) else 0))) =
      (goodSet.card : ℝ) * (3 * Real.log (4 / 3)) + (badSet.card : ℝ) * (3 * Real.log (2 / 3)) := by
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    have hg : univ.filter (fun x => x ∈ goodSet) = goodSet := by ext x; simp
    have hb : univ.filter (fun x => x ∈ badSet) = badSet := by ext x; simp
    rw [hg, hb, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hlog43_nn : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
  have hcard_r : (3 : ℝ) * (badSet.card : ℝ) ≤ 2 * (goodSet.card : ℝ) := by exact_mod_cast h3bad_le_2good
  have hlog_combo : 0 ≤ 3 * Real.log (4 / 3 : ℝ) + 2 * Real.log (2 / 3 : ℝ) := by
    have hmul :
        3 * Real.log (4 / 3 : ℝ) + 2 * Real.log (2 / 3 : ℝ) = Real.log (256 / 243 : ℝ) := by
      have h1 : Real.log ((4 / 3 : ℝ) ^ 3) = 3 * Real.log (4 / 3 : ℝ) := by
        rw [Real.log_pow]; norm_num
      have h2 : Real.log ((2 / 3 : ℝ) ^ 2) = 2 * Real.log (2 / 3 : ℝ) := by
        rw [Real.log_pow]; norm_num
      rw [← h1, ← h2, ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    rw [hmul]
    exact Real.log_nonneg (by norm_num)
  have hfinal :
      0 ≤ (goodSet.card : ℝ) * (3 * Real.log (4 / 3)) + (badSet.card : ℝ) * (3 * Real.log (2 / 3)) := by
    have hstep1 :
        (3 / 2 : ℝ) * (badSet.card : ℝ) * (3 * Real.log (4 / 3)) ≤
          (goodSet.card : ℝ) * (3 * Real.log (4 / 3)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hstep2 :
        (3 / 2 : ℝ) * (badSet.card : ℝ) * (3 * Real.log (4 / 3) + 2 * Real.log (2 / 3)) =
        (3 / 2 : ℝ) * (badSet.card : ℝ) * (3 * Real.log (4 / 3)) +
          (badSet.card : ℝ) * (3 * Real.log (2 / 3)) := by ring
    have hstep3 :
        0 ≤ (3 / 2 : ℝ) * (badSet.card : ℝ) * (3 * Real.log (4 / 3) + 2 * Real.log (2 / 3)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlog_combo
    linarith
  linarith

/-- **Corollary (`reg3_average_seymour`)**:
Average Seymour (`3 * |V| ≤ ∑ x, d^{++}(x)`) for EVERY finite `3`-regular oriented graph
(WITH ARBITRARY TRANSITIVE TRIANGLES!), 3-line consequence of `reg3_log_cbq`! -/
theorem reg3_average_seymour (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 3) (hin : ∀ x, (inN A x).card = 3) :
    3 * Fintype.card V ≤ ∑ x : V, (univ.filter (fun z => Second A x z)).card := by
  have hlog := reg3_log_cbq A hor hout hin
  have hle :
      (∑ x : V, (3 : ℝ) * Real.log (((univ.filter (fun z => Second A x z)).card : ℝ) / 3)) ≤
      ∑ x : V, (((univ.filter (fun z => Second A x z)).card : ℝ) - 3) := by
    refine sum_le_sum (fun x _ => ?_)
    by_cases hpos : 0 < (univ.filter (fun z => Second A x z)).card
    · have hr : (0 : ℝ) < ((univ.filter (fun z => Second A x z)).card : ℝ) / 3 := by
        have : (0 : ℝ) < ((univ.filter (fun z => Second A x z)).card : ℝ) := by exact_mod_cast hpos
        linarith
      have hl := Real.log_le_sub_one_of_pos hr
      linarith
    · have h0 : (univ.filter (fun z => Second A x z)).card = 0 := by omega
      -- Actually `reg3_log_cbq` already shows `d^{++} ≥ 2`, but even `d^{++} = 0` is impossible:
      exfalso
      have hsub : ∀ u ∈ outN A x, outN A u \ outN A x ⊆ univ.filter (fun z => Second A x z) := by
        intro u hux z hz
        rw [mem_sdiff] at hz
        have hxu : A x u := (mem_filter.mp hux).2
        have huz : A u z := (mem_filter.mp hz.1).2
        exact mem_filter.mpr ⟨mem_univ z, fun h => hor.2 x u hxu (h ▸ huz),
          fun hxz => hz.2 (mem_filter.mpr ⟨mem_univ z, hxz⟩), u, hxu, huz⟩
      obtain ⟨u, hux⟩ := Finset.card_pos.mp (by rw [hout x]; omega : 0 < (outN A x).card)
      have hc := card_le_card (hsub u hux)
      have hsdiff : (outN A u \ outN A x).card = (outN A u).card - (outN A u ∩ outN A x).card := by
        have := Finset.card_sdiff_add_card_inter (outN A u) (outN A x); omega
      have hnotself : u ∉ outN A u ∩ outN A x := fun h => hor.1 u (mem_filter.mp (mem_inter.mp h).1).2
      have hsub2 : outN A u ∩ outN A x ⊆ (outN A x).erase u := fun v hv =>
        mem_erase.mpr ⟨fun h => hnotself (h ▸ hv), (mem_inter.mp hv).2⟩
      have hc2 := card_le_card hsub2
      rw [card_erase_of_mem hux, hout x] at hc2
      have hou := hout u
      omega
  have hsum_sub :
      (∑ x : V, (((univ.filter (fun z => Second A x z)).card : ℝ) - 3)) =
      ((∑ x : V, (univ.filter (fun z => Second A x z)).card : ℕ) : ℝ) - 3 * (Fintype.card V : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_sum]; ring
  have hreal : (3 * Fintype.card V : ℝ) ≤ ((∑ x : V, (univ.filter (fun z => Second A x z)).card : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- **Corollary (`reg3_ch3`)**:
`CH(3, r = 3)` for EVERY `3`-free `3`-regular digraph (WITH ARBITRARY TRANSITIVE TRIANGLES!):
  `10 ≤ Fintype.card V`! -/
theorem reg3_ch3 (A : V → V → Prop) [Nonempty V] (hq3 : IsQFree A 3)
    (hout : ∀ x, (outN A x).card = 3) (hin : ∀ x, (inN A x).card = 3) :
    10 ≤ Fintype.card V := by
  have hor : IsOriented A :=
    ⟨fun x hx => hq3 1 (by omega) (by omega) x ⟨x, rfl, hx⟩,
     fun x y hxy hyx => hq3 2 (by omega) (by omega) x ⟨y, ⟨x, rfl, hxy⟩, hyx⟩⟩
  have havg := reg3_average_seymour A hor hout hin
  have hex : ∃ v : V, 3 ≤ (univ.filter (fun z => Second A v z)).card := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := V)) (fun x _ => hall x)
    simp only [sum_const, card_univ, smul_eq_mul] at hlt
    omega
  obtain ⟨v, hv⟩ := hex
  set secV := univ.filter (fun z => Second A v z)
  have hv_not_in : v ∉ inN A v := fun h => hor.1 v (mem_filter.mp h).2
  have hv_not_out : v ∉ outN A v := fun h => hor.1 v (mem_filter.mp h).2
  have hdisj1 : Disjoint (inN A v) (outN A v) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact hor.2 v z (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hdisj2 : Disjoint (insert v (inN A v)) (outN A v) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases mem_insert.mp h1 with rfl | hzin
    · exact hv_not_out h2
    · exact Finset.disjoint_left.mp hdisj1 hzin h2
  have hdisj3 : Disjoint (insert v (inN A v) ∪ outN A v) secV := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases (mem_filter.mp h2).2 with ⟨hne, hnvz, y, hvy, hyz⟩
    rcases mem_union.mp h1 with hvin | hzout
    · rcases mem_insert.mp hvin with rfl | hzin
      · exact hne rfl
      · exact hq3 3 (by omega) (by omega) v ⟨z, ⟨y, ⟨v, rfl, hvy⟩, hyz⟩, (mem_filter.mp hzin).2⟩
    · exact hnvz (mem_filter.mp hzout).2
  have hcard := card_le_univ ((insert v (inN A v) ∪ outN A v) ∪ secV)
  rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2, card_insert_of_notMem hv_not_in] at hcard
  have h1 := hout v; have h2 := hin v
  omega

/-- **Theorem 8h (`tournament_zero_u_mu_zero`)**:
Exact Zero-`U_z` Cut Lemma: In EVERY finite tournament `A`, for EVERY `w ≥ 0` with `∀ x, 0 < (Aw)_x`
and EVERY stationary distribution `μ` of `wWalk A w`, if `secondInWeight A w z = 0`, then `μ z = 0`!
(Because `inN A z → {z} ∪ domOutN A z` has zero back-arcs carrying positive weight!) -/
theorem tournament_zero_u_mu_zero (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hcpos : ∀ x, 0 < outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ) (z : V) (hu0 : secondInWeight A w z = 0) :
    μ z = 0 := by
  have hPnn := wWalk_nonneg A hw hcpos
  -- Step 1: Every vertex `y` outside `inN A z` that has an arc `y → v` (`v ∈ inN A z`) satisfies `w y = 0`, hence `μ y = 0`!
  have hno_in : ∀ y v, y ∉ inN A z → v ∈ inN A z → A y v → μ y = 0 := by
    intro y v hyn hv hyv
    have hvz : A v z := (mem_filter.mp hv).2
    have hneyz : y ≠ z := fun h => ht.1.2 v z hvz (h ▸ hyv)
    have hzy : A z y := (ht.2 z y hneyz.symm).resolve_right (fun hyz => hyn (mem_filter.mpr ⟨mem_univ y, hyz⟩))
    have hsec : Second A y z := ⟨hneyz, fun hyz => hyn (mem_filter.mpr ⟨mem_univ y, hyz⟩), v, hyv, hvz⟩
    have hmem : y ∈ univ.filter (fun u => Second A u z) := mem_filter.mpr ⟨mem_univ y, hsec⟩
    have hwy0 : w y = 0 := by
      have hle : w y ≤ secondInWeight A w z := single_le_sum (fun u _ => hw u) hmem
      linarith [hw y]
    by_contra hne0
    have hμpos : 0 < μ y := lt_of_le_of_ne (hstat.nonneg y) (Ne.symm hne0)
    exact (stationary_supp_w_pos hw hstat hμpos).ne' hwy0
  -- Step 2: Sum stationarity balance over `v ∈ inN A z`: all incoming mass comes from `inN A z`!
  have hbal_sum : ∑ v ∈ inN A z, μ v = ∑ s ∈ inN A z, ∑ v ∈ inN A z, μ s * wWalk A w s v := by
    calc
      ∑ v ∈ inN A z, μ v
          = ∑ v ∈ inN A z, ∑ s : V, μ s * wWalk A w s v :=
            sum_congr rfl (fun v _ => (hstat.balance v).symm)
      _ = ∑ v ∈ inN A z, ∑ s ∈ inN A z, μ s * wWalk A w s v := by
            refine sum_congr rfl (fun v hv => ?_)
            rw [← sum_subset (subset_univ (inN A z))]
            intro s _ hsn
            by_cases hsv : A s v
            · rw [hno_in s v hsn hv hsv, zero_mul]
            · unfold wWalk; simp [hsv]
      _ = ∑ s ∈ inN A z, ∑ v ∈ inN A z, μ s * wWalk A w s v := sum_comm
  -- Step 3: `∑_{s ∈ inN A z} μ s * (1 - ∑_{v ∈ inN A z} P s v) = 0`, and `z ∉ inN A z`,
  -- so every `s ∈ inN A z` satisfies `μ s * wWalk A w s z = 0`!
  have hz_not_in : z ∉ inN A z := fun h => ht.1.1 z (mem_filter.mp h).2
  have hleak : ∀ s ∈ inN A z,
      μ s * wWalk A w s z ≤ μ s * (1 - ∑ v ∈ inN A z, wWalk A w s v) := by
    intro s _
    have hrow := wWalk_row_sum A hcpos s
    have hsub : insert z (inN A z) ⊆ (univ : Finset V) := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hPnn s v)
    rw [sum_insert hz_not_in, hrow] at hle
    exact mul_le_mul_of_nonneg_left (by linarith) (hstat.nonneg s)
  have hsum_zero : ∑ s ∈ inN A z, μ s * (1 - ∑ v ∈ inN A z, wWalk A w s v) = 0 := by
    have hrewrite :
        (∑ s ∈ inN A z, μ s * (1 - ∑ v ∈ inN A z, wWalk A w s v)) =
        (∑ s ∈ inN A z, μ s) - ∑ s ∈ inN A z, ∑ v ∈ inN A z, μ s * wWalk A w s v := by
      simp_rw [mul_sub, mul_one, mul_sum, sum_sub_distrib]
    linarith
  have hsum_z_le : ∑ s ∈ inN A z, μ s * wWalk A w s z ≤ 0 := by
    calc
      ∑ s ∈ inN A z, μ s * wWalk A w s z
          ≤ ∑ s ∈ inN A z, μ s * (1 - ∑ v ∈ inN A z, wWalk A w s v) := sum_le_sum hleak
      _ = 0 := hsum_zero
  have hμz_eq : μ z = ∑ s ∈ inN A z, μ s * wWalk A w s z := by
    rw [← hstat.balance z, ← sum_subset (subset_univ (inN A z))]
    intro s _ hsn
    have hnsz : ¬ A s z := fun hsz => hsn (mem_filter.mpr ⟨mem_univ s, hsz⟩)
    unfold wWalk; simp [hnsz]
  exact le_antisymm (by linarith) (hstat.nonneg z)

/-- **Theorem 8i (`tournament_secondOut_ge_one_sub_half_out`)**:
Universal 3-line tournament `(Bw)_x` lower bound:
For EVERY finite tournament `A`, EVERY `w ≥ 0` with `∀ x, 1 ≤ (Aw)_x`, and EVERY `x : V`:
  `1 - outWeight A w x / 2 ≤ secondOutWeight A w x`! -/
theorem tournament_secondOut_ge_one_sub_half_out (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) (x : V) :
    1 - outWeight A w x / 2 ≤ secondOutWeight A w x := by
  set secX := univ.filter (fun z => Second A x z)
  -- Every `v ∈ outN A x` has `outN A v ⊆ outN A x ∪ secX`!
  have hsub_v : ∀ v ∈ outN A x, outN A v ⊆ outN A x ∪ secX := by
    intro v hv z hz
    have hxv : A x v := (mem_filter.mp hv).2
    have hvz : A v z := (mem_filter.mp hz).2
    by_cases hxz : A x z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ z, hxz⟩)
    · have hne : x ≠ z := fun h => ht.1.2 x v hxv (h ▸ hvz)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ z, hne, hxz, v, hxv, hvz⟩)
  have hdisj : Disjoint (outN A x) secX := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2
  -- Sum `w v * 1 ≤ w v * outWeight A w v` over `v ∈ outN A x`!
  have h1 : outWeight A w x ≤ ∑ v ∈ outN A x, w v * outWeight A w v := by
    calc
      outWeight A w x = ∑ v ∈ outN A x, w v * 1 := by unfold outWeight; simp
      _ ≤ ∑ v ∈ outN A x, w v * outWeight A w v :=
            sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hc v) (hw v))
  have h2 : ∑ v ∈ outN A x, w v * outWeight A w v ≤
      (∑ v ∈ outN A x, w v * ∑ z ∈ outN A x, if A v z then w z else 0) +
      outWeight A w x * secondOutWeight A w x := by
    have hpt : ∀ v ∈ outN A x,
        w v * outWeight A w v ≤
        w v * (∑ z ∈ outN A x, if A v z then w z else 0) + w v * secondOutWeight A w x := by
      intro v hv
      have hout_le : outWeight A w v ≤
          (∑ z ∈ outN A x, if A v z then w z else 0) + secondOutWeight A w x := by
        have hsplit : outWeight A w v =
            (∑ z ∈ outN A v ∩ outN A x, w z) + (∑ z ∈ outN A v ∩ secX, w z) := by
          unfold outWeight
          have hunion : outN A v = (outN A v ∩ outN A x) ∪ (outN A v ∩ secX) := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hsub_v v hv)]
          have hd2 : Disjoint (outN A v ∩ outN A x) (outN A v ∩ secX) :=
            hdisj.mono inter_subset_right inter_subset_right
          conv_lhs => rw [hunion]
          exact sum_union hd2
        rw [hsplit]
        have ha : (∑ z ∈ outN A v ∩ outN A x, w z) = ∑ z ∈ outN A x, if A v z then w z else 0 := by
          rw [← sum_filter]
          refine sum_congr ?_ (fun _ _ => rfl)
          ext z; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        have hb : ∑ z ∈ outN A v ∩ secX, w z ≤ secondOutWeight A w x :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right (fun z _ _ => hw z)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hout_le (hw v)
      linarith
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← sum_mul] at hsum
    exact hsum
  -- Internal tournament edge sum on `outN A x` equals `((outWeight A w x)^2 - ∑ w v^2) / 2 ≤ (outWeight A w x)^2 / 2`!
  have htour :
      2 * (∑ v ∈ outN A x, w v * ∑ z ∈ outN A x, if A v z then w z else 0) ≤
        (outWeight A w x) ^ 2 := by
    have h2eq :
        2 * (∑ v ∈ outN A x, w v * ∑ z ∈ outN A x, if A v z then w z else 0) =
        ∑ v ∈ outN A x, ∑ z ∈ outN A x,
          ((if A v z then w v * w z else 0) + (if A z v then w v * w z else 0)) := by
      have hA : (∑ v ∈ outN A x, w v * ∑ z ∈ outN A x, if A v z then w z else 0) =
          ∑ v ∈ outN A x, ∑ z ∈ outN A x, if A v z then w v * w z else 0 :=
        sum_congr rfl (fun v _ => by rw [mul_sum]; exact sum_congr rfl (fun z _ => by split <;> ring))
      have hB : (∑ v ∈ outN A x, ∑ z ∈ outN A x, if A v z then w v * w z else 0) =
          ∑ v ∈ outN A x, ∑ z ∈ outN A x, if A z v then w v * w z else 0 := by
        rw [sum_comm]
        exact sum_congr rfl (fun v _ => sum_congr rfl (fun z _ => by split <;> ring))
      simp_rw [sum_add_distrib]
      linarith
    rw [h2eq]
    have hsq : (outWeight A w x) ^ 2 = ∑ v ∈ outN A x, ∑ z ∈ outN A x, w v * w z := by
      unfold outWeight; rw [sq, sum_mul]; exact sum_congr rfl (fun v _ => mul_sum _ _ _)
    rw [hsq]
    refine sum_le_sum (fun v _ => sum_le_sum (fun z _ => ?_))
    by_cases hvz : v = z
    · subst hvz; simp [ht.1.1 v]; exact mul_nonneg (hw v) (hw v)
    · rcases ht.2 v z hvz with h1 | h2
      · have hnot : ¬ A z v := fun h => ht.1.2 v z h1 h
        simp [h1, hnot]
      · have hnot : ¬ A v z := fun h => ht.1.2 z v h2 h
        simp [h2, hnot]
  have hcxpos : 0 < outWeight A w x := lt_of_lt_of_le zero_lt_one (hc x)
  nlinarith

/-- **Theorem 8j (`tournament_dom_inWeight_avg_bound`)**:
Exact `D_z` Average In-Weight Lower Bound:
For EVERY finite tournament `A`, EVERY `w ≥ 0` with `∀ x, 1 ≤ (Aw)_x`, and EVERY `z : V`:
  `domOutWeight A w z * (inWeight A w z + w z + (1 - secondInWeight A w z)) ≤ ∑ x ∈ domOutN A z, w x * inWeight A w x`!
(In fact with `+ 2 * e_w(U_z → D_z) ≥ 0` to spare!) -/
theorem tournament_dom_inWeight_avg_bound (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x) (z : V) :
    domOutWeight A w z * (inWeight A w z + w z + (1 - secondInWeight A w z)) ≤
      ∑ x ∈ domOutN A z, w x * inWeight A w x := by
  set D := domOutN A z
  set U := outN A z \ D
  have hU_weight : ∑ y ∈ U, w y = secondInWeight A w z := by
    have hsub : D ⊆ outN A z := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
    have hsplit : ∑ y ∈ U, w y + ∑ y ∈ D, w y = outWeight A w z := sum_sdiff hsub
    have hD_eq : ∑ y ∈ D, w y = domOutWeight A w z := rfl
    have hud := (tournament_u_add_d_eq_c A ht w z).2
    linarith
  -- Every `x ∈ D` has `inN A x` containing the DISJOINT sets `inN A z`, `{z}`, `inN A x ∩ D`, and `inN A x ∩ U`!
  have hpt_in : ∀ x ∈ D,
      inWeight A w z + w z + (∑ v ∈ D, if A v x then w v else 0) + (∑ y ∈ U, if A y x then w y else 0) ≤
        inWeight A w x := by
    intro x hx
    have hzx : A z x := (mem_filter.mp hx).2.1
    have hdomx : ∀ u, A x u → A z u := (mem_filter.mp hx).2.2
    -- Show `inN A z ⊆ inN A x` and `{z} ⊆ inN A x`:
    have hin_sub : inN A z ⊆ inN A x := by
      intro s hs
      have hsz : A s z := (mem_filter.mp hs).2
      have hne : s ≠ x := fun h => ht.1.2 z x hzx (h ▸ hsz)
      have hsx : A s x := (ht.2 s x hne).resolve_right (fun hxs => ht.1.2 s z hsz (hdomx s hxs))
      exact mem_filter.mpr ⟨mem_univ s, hsx⟩
    -- All four pieces lie in `inN A x` and are pairwise disjoint!
    have hS1 : inN A z ⊆ inN A x := hin_sub
    have hS2 : ({z} : Finset V) ⊆ inN A x := singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ z, hzx⟩)
    have hS3 : inN A x ∩ D ⊆ inN A x := inter_subset_left
    have hS4 : inN A x ∩ U ⊆ inN A x := inter_subset_left
    have hd12 : Disjoint (inN A z) {z} := by
      rw [Finset.disjoint_singleton_right]; exact fun h => ht.1.1 z (mem_filter.mp h).2
    have hd34 : Disjoint (inN A x ∩ D) (inN A x ∩ U) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hd12_34 : Disjoint (inN A z ∪ {z}) ((inN A x ∩ D) ∪ (inN A x ∩ U)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv_outz : A z v := by
        rcases mem_union.mp h2 with hD | hU
        · exact (mem_filter.mp (mem_inter.mp hD).2).2.1
        · exact (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2
      rcases mem_union.mp h1 with hin | hzv
      · exact ht.1.2 z v hv_outz (mem_filter.mp hin).2
      · rw [mem_singleton.mp hzv] at hv_outz; exact ht.1.1 z hv_outz
    have hunion_sub : (inN A z ∪ {z}) ∪ ((inN A x ∩ D) ∪ (inN A x ∩ U)) ⊆ inN A x :=
      union_subset (union_subset hS1 hS2) (union_subset hS3 hS4)
    have hle := sum_le_sum_of_subset_of_nonneg hunion_sub (fun s _ _ => hw s)
    rw [sum_union hd12_34, sum_union hd12, sum_union hd34, sum_singleton] at hle
    have h3 : ∑ v ∈ inN A x ∩ D, w v = ∑ v ∈ D, if A v x then w v else 0 := by
      rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
    have h4 : ∑ y ∈ inN A x ∩ U, w y = ∑ y ∈ U, if A y x then w y else 0 := by
      rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
    rw [h3, h4] at hle
    change inWeight A w z + w z + ((∑ v ∈ D, if A v x then w v else 0) + ∑ y ∈ U, if A y x then w y else 0) ≤
      inWeight A w x at hle
    linarith
  -- Every `x ∈ D` has `outN A x ⊆ D ∪ U = outN A z`, so `1 ≤ w(outN x ∩ D) + w(outN x ∩ U)`!
  have hpt_out : ∀ x ∈ D,
      1 ≤ (∑ v ∈ D, if A x v then w v else 0) + (∑ y ∈ U, if A x y then w y else 0) := by
    intro x hx
    have hdomx : ∀ u, A x u → A z u := (mem_filter.mp hx).2.2
    have hsub : outN A x ⊆ D ∪ U := by
      intro u hu
      have hzu : u ∈ outN A z := mem_filter.mpr ⟨mem_univ u, hdomx u (mem_filter.mp hu).2⟩
      by_cases huD : u ∈ D
      · exact mem_union_left _ huD
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hzu, huD⟩)
    have hdisjDU : Disjoint D U := disjoint_sdiff_self_right
    have hsplit : outWeight A w x =
        (∑ v ∈ outN A x ∩ D, w v) + (∑ y ∈ outN A x ∩ U, w y) := by
      unfold outWeight
      have hunion : outN A x = (outN A x ∩ D) ∪ (outN A x ∩ U) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
      conv_lhs => rw [hunion]
      exact sum_union (hdisjDU.mono inter_subset_right inter_subset_right)
    have h3 : ∑ v ∈ outN A x ∩ D, w v = ∑ v ∈ D, if A x v then w v else 0 := by
      rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
    have h4 : ∑ y ∈ outN A x ∩ U, w y = ∑ y ∈ U, if A x y then w y else 0 := by
      rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
    linarith [hc x]
  -- Internal arcs in `D`: `∑_{x ∈ D} w x * w(inN x ∩ D) = ∑_{x ∈ D} w x * w(outN x ∩ D)`.
  have hDD_symm :
      (∑ x ∈ D, w x * ∑ v ∈ D, if A v x then w v else 0) =
      ∑ x ∈ D, w x * ∑ v ∈ D, if A x v then w v else 0 := by
    have h1 : ∀ x ∈ D, w x * (∑ v ∈ D, if A v x then w v else 0) =
        ∑ v ∈ D, if A v x then w x * w v else 0 :=
      fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun v _ => by split <;> ring)
    have h2 : ∀ x ∈ D, w x * (∑ v ∈ D, if A x v then w v else 0) =
        ∑ v ∈ D, if A x v then w x * w v else 0 :=
      fun x _ => by rw [mul_sum]; exact sum_congr rfl (fun v _ => by split <;> ring)
    calc
      (∑ x ∈ D, w x * ∑ v ∈ D, if A v x then w v else 0)
          = (∑ x ∈ D, ∑ v ∈ D, if A v x then w x * w v else 0) := sum_congr rfl h1
      _ = (∑ v ∈ D, ∑ x ∈ D, if A v x then w x * w v else 0) := sum_comm
      _ = (∑ v ∈ D, ∑ x ∈ D, if A v x then w v * w x else 0) :=
            sum_congr rfl (fun v _ => sum_congr rfl (fun x _ => by split <;> ring))
      _ = (∑ v ∈ D, w v * ∑ x ∈ D, if A v x then w x else 0) := (sum_congr rfl h2).symm
  -- Tournament cut identity between `D` and `U`: `e_w(D → U) + e_w(U → D) = d_z * u_z`!
  have hDU_cut :
      (∑ x ∈ D, w x * ∑ y ∈ U, if A x y then w y else 0) +
      (∑ x ∈ D, w x * ∑ y ∈ U, if A y x then w y else 0) =
      domOutWeight A w z * secondInWeight A w z := by
    rw [← sum_add_distrib]
    have hpt : ∀ x ∈ D,
        w x * (∑ y ∈ U, if A x y then w y else 0) + w x * (∑ y ∈ U, if A y x then w y else 0) =
        w x * secondInWeight A w z := by
      intro x hx
      rw [← mul_add, ← sum_add_distrib, ← hU_weight]
      congr 1
      refine sum_congr rfl (fun y hy => ?_)
      have hne : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
      rcases ht.2 x y hne with h1 | h2
      · have hnot : ¬ A y x := fun h => ht.1.2 x y h1 h
        simp [h1, hnot]
      · have hnot : ¬ A x y := fun h => ht.1.2 y x h2 h
        simp [h2, hnot]
    rw [sum_congr rfl hpt, ← sum_mul]; rfl
  -- Combine all four pieces!
  have hsum_in := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hpt_in x hx) (hw x))
  have hsum_out := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hpt_out x hx) (hw x))
  simp_rw [mul_add, mul_one, sum_add_distrib, ← sum_mul] at hsum_in hsum_out
  have heUD_nn : 0 ≤ ∑ x ∈ D, w x * ∑ y ∈ U, if A y x then w y else 0 :=
    sum_nonneg (fun x _ => mul_nonneg (hw x) (sum_nonneg (fun y _ => by split; exact hw y; exact le_rfl)))
  change domOutWeight A w z * (inWeight A w z + w z + (1 - secondInWeight A w z)) ≤
    ∑ x ∈ D, w x * inWeight A w x
  have hconst : (∑ x ∈ D, w x) = domOutWeight A w z := rfl
  rw [hconst] at hsum_in hsum_out
  linarith

/-! ### Elementary 1D Bregman & Log-Defect Calculus Bounds (for `HALF A` / `UC_2`) -/

private lemma logDefectPhi_le_half_sq {t : ℝ} (ht : 0 ≤ t) :
    logDefectPhi t ≤ t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => x ^ 2 / 2 - x + Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x - 1 + (1 + x)⁻¹) x := by
    intro x hx
    have hpos : (1 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y) (x - 1) x := by
      have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      exact ha.sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 * (1 + x)⁻¹) x :=
      ((hasDerivAt_id x).const_add 1).log hpos
    have hadd := h1.add h2
    convert hadd using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      have h1pos : 0 < 1 + x := by linarith
      have hsimp : x - 1 + (1 + x)⁻¹ = x ^ 2 / (1 + x) := by field_simp [h1pos.ne']; ring
      rw [hsimp]
      exact div_nonneg (sq_nonneg x) h1pos.le
  have h0le := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  change f 0 ≤ f t at h0le
  dsimp [f] at h0le
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, add_zero, Real.log_one] at h0le
  unfold logDefectPhi
  linarith

private lemma bregmanPhi_one_sub_ge_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u ^ 2 / 2 ≤ bregmanPhi (1 - u) := by
  let g : ℝ → ℝ := fun x => -x - Real.log (1 - x) - x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-1 + (1 - x)⁻¹ - x) x := by
    intro x hx
    have hpos : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      simpa [div_eq_mul_inv] using ha.log hpos
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    have hall := (h1.sub h2).sub h3
    convert hall using 1
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have h1pos : 0 < 1 - x := by linarith [hx'.2]
      have hsimp : -1 + (1 - x)⁻¹ - x = x ^ 2 / (1 - x) := by field_simp [h1pos.ne']; ring
      rw [hsimp]
      exact div_nonneg (sq_nonneg x) h1pos.le
  have h0le := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  change g 0 ≤ g u at h0le
  dsimp [g] at h0le
  simp only [neg_zero, sub_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0le
  unfold bregmanPhi
  linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

private lemma log_two_le_three_quarters : Real.log 2 ≤ (3 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 6)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  have hprod :
      Real.log 2 = Real.log (6 / 5) + Real.log (7 / 6) + Real.log (8 / 7) +
        Real.log (9 / 8) + Real.log (10 / 9) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  linarith

private lemma bregmanPhi_ge_mul_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (1 - Real.log 2) * (r - 1) ≤ bregmanPhi r := by
  let h : ℝ → ℝ := fun x => Real.log 2 * (x - 1) - Real.log x
  have hderiv : ∀ x ∈ Set.Ici (2 : ℝ), HasDerivAt h (Real.log 2 - x⁻¹) x := by
    intro x hx
    have hpos : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun y : ℝ => Real.log 2 * (y - 1)) (Real.log 2) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (Real.log 2)
    exact h1.sub (Real.hasDerivAt_log hpos)
  have hmono : MonotoneOn h (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx2 : 2 ≤ x := interior_subset hx
      rw [(hderiv x hx2).deriv]
      have hinv : x⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hx2
      linarith [half_le_log_two]
  have h2le := hmono (Set.mem_Ici.mpr le_rfl) hr hr
  change h 2 ≤ h r at h2le
  dsimp [h] at h2le
  unfold bregmanPhi
  linarith

private lemma bregmanPhi_ge_quarter_sq_of_le_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (r - 1) ^ 2 / 4 ≤ bregmanPhi r := by
  let k : ℝ → ℝ := fun x => x - 1 - Real.log x - (x - 1) ^ 2 / 4
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivAt k (1 - x⁻¹ - (x - 1) / 2) x := by
    intro x hx
    have hpos : x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun y : ℝ => (y - 1) ^ 2 / 4) ((x - 1) / 2) x := by
      have ha : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (x - 1)) x := by
        have hp := ((hasDerivAt_id x).sub_const 1).pow 2
        have hfun : ((fun y : ℝ => id y - 1) ^ 2) = (fun y : ℝ => (y - 1) ^ 2) := by
          funext y; simp
        rw [hfun] at hp
        convert hp using 1; simp
      have hb := ha.div_const 4
      convert hb using 1; ring
    exact (h1.sub (Real.hasDerivAt_log hpos)).sub h2
  have hmono : MonotoneOn k (Set.Icc 1 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (1 : ℝ) 2 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hxpos : 0 < x := by linarith [hx'.1]
      have hsimp : 1 - x⁻¹ - (x - 1) / 2 = (x - 1) * (2 - x) / (2 * x) := by
        field_simp [hxpos.ne']
      rw [hsimp]
      exact div_nonneg (mul_nonneg (by linarith [hx'.1]) (by linarith [hx'.2])) (by linarith)
  have h1le := hmono ⟨le_rfl, by norm_num⟩ ⟨hr1, hr2⟩ hr1
  change k 1 ≤ k r at h1le
  dsimp [k] at h1le
  simp only [sub_self, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h1le
  unfold bregmanPhi
  linarith

/-- Positive half `Φ_+(r)` of the Bregman divergence `Φ(r) = r - 1 - log r` (`0` for `r ≤ 1`). -/
def bregmanPhiPos (r : ℝ) : ℝ := if 1 < r then bregmanPhi r else 0

/-- Negative half `Φ_-(r)` of the Bregman divergence `Φ(r) = r - 1 - log r` (`0` for `1 < r`). -/
def bregmanPhiNeg (r : ℝ) : ℝ := if r ≤ 1 then bregmanPhi r else 0

private lemma bregmanPhi_eq_neg_add_pos (r : ℝ) :
    bregmanPhi r = bregmanPhiNeg r + bregmanPhiPos r := by
  unfold bregmanPhiNeg bregmanPhiPos
  by_cases h : r ≤ 1
  · have hn : ¬ 1 < r := not_lt.mpr h
    simp [h, hn]
  · have hlt : 1 < r := not_le.mp h
    simp [h, hlt]

private lemma bregmanPhiPos_tangent {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    bregmanPhi m + (1 - m⁻¹) * (r - m) ≤ bregmanPhiPos r := by
  have hmpos : 0 < m := by linarith
  unfold bregmanPhiPos
  by_cases hr1 : 1 < r
  · rw [ite_eq_left hr1]
    have hdiv_pos : 0 < r / m := div_pos hr hmpos
    have hnn := bregmanPhi_nonneg hdiv_pos
    unfold bregmanPhi at hnn ⊢
    rw [Real.log_div hr.ne' hmpos.ne'] at hnn
    have heq : r - 1 - Real.log r - (m - 1 - Real.log m + (1 - m⁻¹) * (r - m)) =
        r / m - 1 - (Real.log r - Real.log m) := by
      field_simp [hmpos.ne']; ring
    linarith
  · rw [ite_eq_right hr1]
    have hr_le1 : r ≤ 1 := not_lt.mp hr1
    have h1m_pos : 0 < 1 - m⁻¹ := by
      have : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
      linarith
    have hinv_nn := bregmanPhi_nonneg (inv_pos.mpr hmpos)
    unfold bregmanPhi at hinv_nn ⊢
    rw [Real.log_inv] at hinv_nn
    have hstep1 : (1 - m⁻¹) * (r - m) ≤ (1 - m⁻¹) * (1 - m) :=
      mul_le_mul_of_nonneg_left (by linarith) h1m_pos.le
    have hstep2 : m - 1 - Real.log m + (1 - m⁻¹) * (1 - m) = -(m⁻¹ - 1 - -Real.log m) := by
      field_simp [hmpos.ne']; ring
    linarith

/-- **Theorem 8k (`tournament_disjoint_dom_half_a_and_uc2`)**:
**Unconditional ALL-`n`, ARBITRARY-`|D_z|` Tournament `HALF A` & `UC_2` Closure**
(completely eliminating the `|D_z| ≤ 3` cap of `tournament_small_dom_uc2_cum`!)
via exact disjoint `Φ = Φ_- + Φ_+`, tangent-line Jensen on `Φ_+`, and AM-GM `(s + w_z)^2 ≥ 4 s w_z`,
for EVERY finite tournament `A`, EVERY `w ≥ 0` with `∀ x, 1 ≤ (Aw)_x`, and EVERY stationary
distribution `μ` of `wWalk A w` whose `Bad^*` vertices (`u_z < 1` and `r_z > 1 - (1 - u_z)`)
have pairwise-disjoint dominated out-neighborhoods `D_z` (covering all `4-block` and mixed-cut
`α ∈ [0, 1]` tournament families for arbitrary `|D_z|`!). -/
theorem tournament_disjoint_dom_half_a_and_uc2 (A : V → V → Prop) (ht : IsTournament A)
    (w μ : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 1 ≤ outWeight A w x)
    (hstat : IsStationary (wWalk A w) μ)
    (hdisj : ∀ z₁ z₂,
      z₁ ∈ suppSet μ → z₂ ∈ suppSet μ →
      secondInWeight A w z₁ < 1 → secondInWeight A w z₂ < 1 →
      secondInWeight A w z₁ < inWeight A w z₁ → secondInWeight A w z₂ < inWeight A w z₂ →
      z₁ ≠ z₂ → Disjoint (domOutN A z₁) (domOutN A z₂)) :
    (1 ≤ ∑ x ∈ suppSet μ,
        μ x * (Real.log (outWeight A w x) + bregmanPhi (inWeight A w x) + secondInWeight A w x)) ∧
    (2 ≤ ∑ z, μ z * (inWeight A w z + secondInWeight A w z)) := by
  have hcpos : ∀ x, 0 < outWeight A w x := fun x => lt_of_lt_of_le zero_lt_one (hc x)
  have hμ_supp : ∑ x ∈ suppSet μ, μ x = 1 := by
    rw [← hstat.sum_one]; unfold suppSet; rw [sum_filter]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : 0 < μ x
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (le_antisymm (not_lt.mp h) (hstat.nonneg x)).symm
  set badStar : Finset V := (suppSet μ).filter (fun z =>
    secondInWeight A w z < 1 ∧ secondInWeight A w z < inWeight A w z)
  -- Step 1: Every `z ∈ suppSet μ \ badStar` pays for `logDefectPhi (max 0 (1 - u_z))` out of `Φ_-(r_z)` alone!
  have hnon_star : ∀ z ∈ suppSet μ, z ∉ badStar →
      logDefectPhi (max 0 (1 - secondInWeight A w z)) ≤ bregmanPhiNeg (inWeight A w z) := by
    intro z hz hnot
    have hμz : 0 < μ z := (mem_filter.mp hz).2
    have hrz_pos : 0 < inWeight A w z := stationary_supp_inWeight_pos hw hstat hμz
    by_cases hu1 : 1 ≤ secondInWeight A w z
    · rw [max_eq_left (by linarith : 1 - secondInWeight A w z ≤ 0)]
      unfold logDefectPhi bregmanPhiNeg
      simp only [add_zero, Real.log_one, sub_self]
      by_cases hr1 : inWeight A w z ≤ 1
      · rw [ite_eq_left hr1]; exact bregmanPhi_nonneg hrz_pos
      · rw [ite_eq_right hr1]
    · push Not at hu1
      have hrz_le : inWeight A w z ≤ secondInWeight A w z := by
        by_contra hlt; push Not at hlt
        exact hnot (mem_filter.mpr ⟨hz, hu1, hlt⟩)
      have hrz_le1 : inWeight A w z ≤ 1 := by linarith
      rw [max_eq_right (by linarith : 0 ≤ 1 - secondInWeight A w z)]
      unfold bregmanPhiNeg; rw [ite_eq_left hrz_le1]
      have ht0 : 0 ≤ 1 - secondInWeight A w z := by linarith
      have hu_ge : 1 - secondInWeight A w z ≤ 1 - inWeight A w z := by linarith
      have hu_lt1 : 1 - inWeight A w z < 1 := by linarith
      have h1 := logDefectPhi_le_half_sq ht0
      have h2 := bregmanPhi_one_sub_ge_half_sq (by linarith : 0 ≤ 1 - inWeight A w z) hu_lt1
      have h1eq : 1 - (1 - inWeight A w z) = inWeight A w z := by ring
      rw [h1eq] at h2
      have hsq : (1 - secondInWeight A w z) ^ 2 ≤ (1 - inWeight A w z) ^ 2 :=
        pow_le_pow_left₀ ht0 hu_ge 2
      linarith
  -- Step 2: Every `z ∈ badStar` satisfies `μ z * (logDefectPhi (1 - u_z) - Φ_-(r_z)) ≤ ∑_{x ∈ D_z ∩ supp μ} μ x * Φ_+(r_x)`!
  have hstar_bound : ∀ z ∈ badStar,
      μ z * (logDefectPhi (max 0 (1 - secondInWeight A w z)) - bregmanPhiNeg (inWeight A w z)) ≤
      ∑ x ∈ domOutN A z ∩ suppSet μ, μ x * bregmanPhiPos (inWeight A w x) := by
    intro z hz
    have hz_supp : z ∈ suppSet μ := (mem_filter.mp hz).1
    have hμz : 0 < μ z := (mem_filter.mp hz_supp).2
    have hwz : 0 < w z := stationary_supp_w_pos hw hstat hμz
    have hu_lt1 : secondInWeight A w z < 1 := (mem_filter.mp hz).2.1
    have hrz_gt_u : secondInWeight A w z < inWeight A w z := (mem_filter.mp hz).2.2
    have hu_nn : 0 ≤ secondInWeight A w z := sum_nonneg (fun y _ => hw y)
    set t : ℝ := 1 - secondInWeight A w z
    have ht_pos : 0 < t := by linarith
    have ht_le1 : t ≤ 1 := by linarith
    set s : ℝ := inWeight A w z - secondInWeight A w z
    have hs_pos : 0 < s := by linarith
    -- `d_z ≥ 2 t`
    have hd_ge : 2 * t ≤ domOutWeight A w z := by
      have hquad := tournament_sharp_dom_quadratic A ht w hw hc z
      have hd_nn : 0 ≤ domOutWeight A w z := sum_nonneg (fun x _ => hw x)
      have hsq_nn : 0 ≤ ∑ x ∈ domOutN A z, (w x) ^ 2 := sum_nonneg (fun x _ => sq_nonneg (w x))
      have hd_pos : 0 < domOutWeight A w z := by
        have hud := (tournament_u_add_d_eq_c A ht w z).2
        linarith [hc z]
      nlinarith
    have hd_pos : 0 < domOutWeight A w z := by linarith
    -- Tangent-line Jensen on `Φ_+` at `m = 1 + s + w z > 1`!
    set m : ℝ := 1 + s + w z
    have hm_gt1 : 1 < m := by linarith
    have hm_pos : 0 < m := by linarith
    have havg := tournament_dom_inWeight_avg_bound A ht w hw hc z
    have havg_m : domOutWeight A w z * m ≤ ∑ x ∈ domOutN A z, w x * inWeight A w x := by
      have hmeq : inWeight A w z + w z + (1 - secondInWeight A w z) = m := by dsimp [m, s]; ring
      rwa [hmeq] at havg
    have hjensen : domOutWeight A w z * bregmanPhi m ≤ ∑ x ∈ domOutN A z, w x * bregmanPhiPos (inWeight A w x) := by
      have hpt : ∀ x ∈ domOutN A z,
          w x * (bregmanPhi m + (1 - m⁻¹) * (inWeight A w x - m)) ≤
          w x * bregmanPhiPos (inWeight A w x) := by
        intro x hx
        have hzx : A z x := (mem_filter.mp hx).2.1
        have hrx_pos : 0 < inWeight A w x :=
          lt_of_lt_of_le hwz (single_le_sum (fun y _ => hw y) (mem_filter.mpr ⟨mem_univ z, hzx⟩))
        exact mul_le_mul_of_nonneg_left (bregmanPhiPos_tangent hm_gt1 hrx_pos) (hw x)
      have hsum := sum_le_sum hpt
      have hL :
          (∑ x ∈ domOutN A z, w x * (bregmanPhi m + (1 - m⁻¹) * (inWeight A w x - m))) =
          domOutWeight A w z * bregmanPhi m +
            (1 - m⁻¹) * ((∑ x ∈ domOutN A z, w x * inWeight A w x) - domOutWeight A w z * m) := by
        have hrew : ∀ x ∈ domOutN A z,
            w x * (bregmanPhi m + (1 - m⁻¹) * (inWeight A w x - m)) =
            w x * bregmanPhi m + (1 - m⁻¹) * (w x * inWeight A w x - w x * m) := fun x _ => by ring
        rw [sum_congr rfl hrew, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul]
        rfl
      have h1m_pos : 0 ≤ 1 - m⁻¹ := by have := inv_lt_one_of_one_lt₀ hm_gt1; linarith
      have hdiff_nn : 0 ≤ (1 - m⁻¹) * ((∑ x ∈ domOutN A z, w x * inWeight A w x) - domOutWeight A w z * m) :=
        mul_nonneg h1m_pos (by linarith)
      linarith
    -- Pure 1D AM-GM comparison: `w z * (logDefectPhi t - Φ_-(r_z)) ≤ domOutWeight A w z * bregmanPhi m`!
    have h1d :
        w z * (logDefectPhi t - bregmanPhiNeg (inWeight A w z)) ≤ domOutWeight A w z * bregmanPhi m := by
      have hdef_le_st : logDefectPhi t - bregmanPhiNeg (inWeight A w z) ≤ s * t := by
        have hlt2 := logDefectPhi_le_half_sq ht_pos.le
        by_cases hr1 : inWeight A w z ≤ 1
        · unfold bregmanPhiNeg; rw [ite_eq_left hr1]
          have hu_nn' : 0 ≤ 1 - inWeight A w z := by linarith
          have hu_lt1' : 1 - inWeight A w z < 1 := by
            have := stationary_supp_inWeight_pos hw hstat hμz; linarith
          have hneg := bregmanPhi_one_sub_ge_half_sq hu_nn' hu_lt1'
          have h1eq : 1 - (1 - inWeight A w z) = inWeight A w z := by ring
          rw [h1eq] at hneg
          have hts : 1 - inWeight A w z = t - s := by dsimp [t, s]; ring
          rw [hts] at hneg
          nlinarith
        · unfold bregmanPhiNeg; rw [ite_eq_right hr1]
          have hts : t ≤ s := by dsimp [t, s]; linarith
          nlinarith
      by_cases hm2 : 2 ≤ m
      · have hphi := bregmanPhi_ge_mul_of_two_le hm2
        have h1mlog : (1 / 4 : ℝ) ≤ 1 - Real.log 2 := by linarith [log_two_le_three_quarters]
        have hdef_half : logDefectPhi t - bregmanPhiNeg (inWeight A w z) ≤ t / 2 := by
          have hlt2 := logDefectPhi_le_half_sq ht_pos.le
          have hneg_nn : 0 ≤ bregmanPhiNeg (inWeight A w z) := by
            unfold bregmanPhiNeg
            split
            · exact bregmanPhi_nonneg (stationary_supp_inWeight_pos hw hstat hμz)
            · exact le_rfl
          nlinarith
        have hmeq : m - 1 = s + w z := by dsimp [m]; ring
        have hphi_ge : w z / 4 ≤ bregmanPhi m := by nlinarith
        nlinarith [bregmanPhi_nonneg hm_pos]
      · push Not at hm2
        have hphi := bregmanPhi_ge_quarter_sq_of_le_two hm_gt1.le hm2.le
        have hmeq : m - 1 = s + w z := by dsimp [m]; ring
        rw [hmeq] at hphi
        have hamgm : 4 * s * w z ≤ (s + w z) ^ 2 := by nlinarith [sq_nonneg (s - w z)]
        have hphi_ge : s * w z ≤ bregmanPhi m := by linarith
        nlinarith [bregmanPhi_nonneg hm_pos]
    -- Lift via `T-Flow`: `μ z * w x ≤ μ x * w z` for every `x ∈ D_z`!
    have htflow : ∀ x ∈ domOutN A z, μ z * w x ≤ μ x * w z := by
      intro x hx
      have hstat_fac : ∀ v, μ v = w v * ∑ y ∈ inN A v, (μ y / outWeight A w y) := by
        intro v
        rw [← hstat.balance v]
        unfold wWalk inN; rw [mul_sum, sum_filter]
        refine sum_congr rfl (fun y _ => ?_)
        by_cases hyv : A y v
        · simp only [hyv, ↓reduceIte]; ring
        · simp [hyv]
      have hzx : A z x := (mem_filter.mp hx).2.1
      have hdomx : ∀ u, A x u → A z u := (mem_filter.mp hx).2.2
      have hsub_in : inN A z ⊆ inN A x := by
        intro y hy
        have hyz : A y z := (mem_filter.mp hy).2
        have hne : y ≠ x := fun h => ht.1.2 z x hzx (h ▸ hyz)
        have hyx : A y x := (ht.2 y x hne).resolve_right (fun hxy => ht.1.2 y z hyz (hdomx y hxy))
        exact mem_filter.mpr ⟨mem_univ y, hyx⟩
      have hle := sum_le_sum_of_subset_of_nonneg hsub_in
        (fun y _ _ => div_nonneg (hstat.nonneg y) (hcpos y).le)
      have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hw z) (hw x))
      have hfz := hstat_fac z; have hfx := hstat_fac x
      have hL : w z * w x * ∑ y ∈ inN A z, μ y / outWeight A w y = μ z * w x := by rw [hfz]; ring
      have hR : w z * w x * ∑ y ∈ inN A x, μ y / outWeight A w y = μ x * w z := by rw [hfx]; ring
      linarith
    have hsum_tflow :
        μ z * (∑ x ∈ domOutN A z, w x * bregmanPhiPos (inWeight A w x)) ≤
        w z * (∑ x ∈ domOutN A z ∩ suppSet μ, μ x * bregmanPhiPos (inWeight A w x)) := by
      rw [mul_sum, mul_sum]
      have hsupp_eq :
          (∑ x ∈ domOutN A z ∩ suppSet μ, w z * (μ x * bregmanPhiPos (inWeight A w x))) =
          ∑ x ∈ domOutN A z, w z * (μ x * bregmanPhiPos (inWeight A w x)) := by
        refine sum_subset inter_subset_left (fun x hx hnot => ?_)
        have hμx0 : μ x = 0 := by
          have hnotpos : ¬ 0 < μ x := fun hp => hnot (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, hp⟩⟩)
          exact le_antisymm (not_lt.mp hnotpos) (hstat.nonneg x)
        simp [hμx0]
      rw [hsupp_eq]
      refine sum_le_sum (fun x hx => ?_)
      have hzx : A z x := (mem_filter.mp hx).2.1
      have hrx_pos : 0 < inWeight A w x :=
        lt_of_lt_of_le hwz (single_le_sum (fun y _ => hw y) (mem_filter.mpr ⟨mem_univ z, hzx⟩))
      have hphip_nn : 0 ≤ bregmanPhiPos (inWeight A w x) := by
        unfold bregmanPhiPos; split; exact bregmanPhi_nonneg hrx_pos; exact le_rfl
      have htf := htflow x hx
      have h1 : μ z * (w x * bregmanPhiPos (inWeight A w x)) = (μ z * w x) * bregmanPhiPos (inWeight A w x) := by ring
      have h2 : w z * (μ x * bregmanPhiPos (inWeight A w x)) = (μ x * w z) * bregmanPhiPos (inWeight A w x) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right htf hphip_nn
    rw [max_eq_right ht_pos.le]
    nlinarith
  -- Step 3: Sum over all `z ∈ suppSet μ` using disjointness of `{D_z ∩ supp μ : z ∈ badStar}`!
  have hdef_le_phi :
      ∑ z ∈ suppSet μ, μ z * logDefectPhi (max 0 (1 - secondInWeight A w z)) ≤
      ∑ x ∈ suppSet μ, μ x * bregmanPhi (inWeight A w x) := by
    have hsplit_phi :
        ∑ x ∈ suppSet μ, μ x * bregmanPhi (inWeight A w x) =
        (∑ z ∈ suppSet μ, μ z * bregmanPhiNeg (inWeight A w z)) +
        (∑ x ∈ suppSet μ, μ x * bregmanPhiPos (inWeight A w x)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [bregmanPhi_eq_neg_add_pos (inWeight A w x)]; ring
    rw [hsplit_phi]
    have hdisj_bi : Set.PairwiseDisjoint (↑badStar : Set V) (fun z => domOutN A z ∩ suppSet μ) := by
      intro z₁ hz₁ z₂ hz₂ hne
      have h1 := mem_filter.mp hz₁; have h2 := mem_filter.mp hz₂
      exact (hdisj z₁ z₂ h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2 hne).mono
        inter_subset_left inter_subset_left
    have hbi_sub : badStar.biUnion (fun z => domOutN A z ∩ suppSet μ) ⊆ suppSet μ := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨z, _, hxz⟩
      exact (mem_inter.mp hxz).2
    have hpos_le :
        ∑ z ∈ badStar, ∑ x ∈ domOutN A z ∩ suppSet μ, μ x * bregmanPhiPos (inWeight A w x) ≤
        ∑ x ∈ suppSet μ, μ x * bregmanPhiPos (inWeight A w x) := by
      rw [← sum_biUnion hdisj_bi]
      refine sum_le_sum_of_subset_of_nonneg hbi_sub (fun x hx _ => ?_)
      have hμx : 0 < μ x := (mem_filter.mp hx).2
      have hrx_pos : 0 < inWeight A w x := stationary_supp_inWeight_pos hw hstat hμx
      refine mul_nonneg hμx.le ?_
      unfold bregmanPhiPos; split; exact bregmanPhi_nonneg hrx_pos; exact le_rfl
    have hstar_sum := sum_le_sum hstar_bound
    have hnon_sum :
        ∑ z ∈ suppSet μ \ badStar,
          μ z * (logDefectPhi (max 0 (1 - secondInWeight A w z)) - bregmanPhiNeg (inWeight A w z)) ≤ 0 := by
      refine sum_nonpos (fun z hz => ?_)
      have hz_s := (mem_sdiff.mp hz).1
      have hz_nb := (mem_sdiff.mp hz).2
      have hle := hnon_star z hz_s hz_nb
      exact mul_nonpos_of_nonneg_of_nonpos (hstat.nonneg z) (by linarith)
    have hpart :
        ∑ z ∈ suppSet μ,
          μ z * (logDefectPhi (max 0 (1 - secondInWeight A w z)) - bregmanPhiNeg (inWeight A w z)) =
        (∑ z ∈ suppSet μ \ badStar,
          μ z * (logDefectPhi (max 0 (1 - secondInWeight A w z)) - bregmanPhiNeg (inWeight A w z))) +
        (∑ z ∈ badStar,
          μ z * (logDefectPhi (max 0 (1 - secondInWeight A w z)) - bregmanPhiNeg (inWeight A w z))) :=
      (sum_sdiff (filter_subset _ (suppSet μ))).symm
    have hdiff_eq :
        ∑ z ∈ suppSet μ,
          μ z * (logDefectPhi (max 0 (1 - secondInWeight A w z)) - bregmanPhiNeg (inWeight A w z)) =
        (∑ z ∈ suppSet μ, μ z * logDefectPhi (max 0 (1 - secondInWeight A w z))) -
        (∑ z ∈ suppSet μ, μ z * bregmanPhiNeg (inWeight A w z)) := by
      simp_rw [mul_sub, sum_sub_distrib]
    linarith
  -- Step 4: Combine with `tournament_pointwise_bounded_defect` + `half_a_implies_uc2_cum`!
  have hhalfA :
      1 ≤ ∑ x ∈ suppSet μ,
        μ x * (Real.log (outWeight A w x) + bregmanPhi (inWeight A w x) + secondInWeight A w x) := by
    have hpt_def : ∀ z ∈ suppSet μ,
        μ z * (1 - logDefectPhi (max 0 (1 - secondInWeight A w z))) ≤
        μ z * (Real.log (outWeight A w z) + secondInWeight A w z) := by
      intro z _
      have hbd := tournament_pointwise_bounded_defect A ht w hw hc z
      exact mul_le_mul_of_nonneg_left (by linarith) (hstat.nonneg z)
    have hsum_def := sum_le_sum hpt_def
    have hL :
        (∑ z ∈ suppSet μ, μ z * (1 - logDefectPhi (max 0 (1 - secondInWeight A w z)))) =
        1 - ∑ z ∈ suppSet μ, μ z * logDefectPhi (max 0 (1 - secondInWeight A w z)) := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hμ_supp]
    have hR :
        (∑ x ∈ suppSet μ,
          μ x * (Real.log (outWeight A w x) + bregmanPhi (inWeight A w x) + secondInWeight A w x)) =
        (∑ x ∈ suppSet μ, μ x * (Real.log (outWeight A w x) + secondInWeight A w x)) +
        (∑ x ∈ suppSet μ, μ x * bregmanPhi (inWeight A w x)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => by ring)
    linarith
  have hhalfA_split :
      1 ≤ (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
        (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
        ∑ z, μ z * secondInWeight A w z := by
    have hu_supp : ∑ z ∈ suppSet μ, μ z * secondInWeight A w z = ∑ z, μ z * secondInWeight A w z := by
      refine sum_subset (subset_univ _) (fun z _ hnot => ?_)
      have hμz0 : μ z = 0 := by
        have hnp : ¬ 0 < μ z := fun hp => hnot (mem_filter.mpr ⟨mem_univ z, hp⟩)
        exact le_antisymm (not_lt.mp hnp) (hstat.nonneg z)
      simp [hμz0]
    have hsplit3 :
        (∑ x ∈ suppSet μ,
          μ x * (Real.log (outWeight A w x) + bregmanPhi (inWeight A w x) + secondInWeight A w x)) =
        (∑ x ∈ suppSet μ, μ x * Real.log (outWeight A w x)) +
        (∑ z ∈ suppSet μ, μ z * bregmanPhi (inWeight A w z)) +
        (∑ z ∈ suppSet μ, μ z * secondInWeight A w z) := by
      simp_rw [mul_add, sum_add_distrib]
    linarith
  exact ⟨hhalfA, half_a_implies_uc2_cum A w μ hw hcpos hstat hhalfA_split⟩

/-- **Theorem 8l (`reg_r_third_neighborhood_flood`)**:
**All-`r` Regular 3rd-Neighborhood Flood Identity**:
For EVERY finite `r`-regular oriented graph `A` (`∀ x, (outN A x).card = r` and `(inN A x).card = r`)
and EVERY vertex `v : V`, letting `S := outN A v` and `T := univ.filter (fun z => Second A v z)`:
1. `2 * (∑ u ∈ S, (outN A u ∩ T).card) ≤ r * T.card + ∑ p ∈ T, (outN A p \ (S ∪ T)).card`;
2. `r * (r + 1) ≤ r * T.card + ∑ p ∈ T, (outN A p \ (S ∪ T)).card`
   (in particular, whenever `T.card = r - k`, `T` sends at least `r * (k + 1)` arcs strictly
   outside `S ∪ T`, even when `S` is a complete tournament!). -/
theorem reg_r_third_neighborhood_flood (A : V → V → Prop) (r : ℕ) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = r) (hin : ∀ x, (inN A x).card = r) (v : V) :
    (2 * ∑ u ∈ outN A v, (outN A u ∩ univ.filter (fun z => Second A v z)).card ≤
      r * (univ.filter (fun z => Second A v z)).card +
        ∑ p ∈ univ.filter (fun z => Second A v z),
          (outN A p \ (outN A v ∪ univ.filter (fun z => Second A v z))).card) ∧
    (r * (r + 1) ≤
      r * (univ.filter (fun z => Second A v z)).card +
        ∑ p ∈ univ.filter (fun z => Second A v z),
          (outN A p \ (outN A v ∪ univ.filter (fun z => Second A v z))).card) := by
  set S : Finset V := outN A v
  set T : Finset V := univ.filter (fun z => Second A v z)
  have hdisjST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2
  -- Step 1: For every `p ∈ T`, `(outN A p ∩ S).card + (inN A p ∩ S).card ≤ S.card = r`,
  -- and `(outN A p \ (S ∪ T)).card + (outN A p ∩ S).card + (outN A p ∩ T).card = r`.
  have hp_bound : ∀ p ∈ T,
      (inN A p ∩ S).card ≤ (outN A p ∩ T).card + (outN A p \ (S ∪ T)).card := by
    intro p _
    have hdisj_io : Disjoint (outN A p ∩ S) (inN A p ∩ S) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hor.2 p u (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
    have hsub_S : (outN A p ∩ S) ∪ (inN A p ∩ S) ⊆ S := union_subset inter_subset_right inter_subset_right
    have hcard_S := card_le_card hsub_S
    rw [card_union_of_disjoint hdisj_io] at hcard_S
    have hScard : S.card = r := hout v
    have hpart : (outN A p \ (S ∪ T)).card + (outN A p ∩ (S ∪ T)).card = (outN A p).card :=
      Finset.card_sdiff_add_card_inter (outN A p) (S ∪ T)
    have hinter_union : outN A p ∩ (S ∪ T) = (outN A p ∩ S) ∪ (outN A p ∩ T) :=
      Finset.inter_union_distrib_left _ _ _
    have hd_out : Disjoint (outN A p ∩ S) (outN A p ∩ T) :=
      hdisjST.mono inter_subset_right inter_subset_right
    rw [hinter_union, card_union_of_disjoint hd_out, hout p] at hpart
    omega
  -- Step 2: For every `p ∈ T`, `(inN A p ∩ S).card + (inN A p ∩ T).card ≤ r`.
  have hp_in : ∀ p ∈ T, (inN A p ∩ S).card + (inN A p ∩ T).card ≤ r := by
    intro p _
    have hd : Disjoint (inN A p ∩ S) (inN A p ∩ T) := hdisjST.mono inter_subset_right inter_subset_right
    have hsub : (inN A p ∩ S) ∪ (inN A p ∩ T) ⊆ inN A p := union_subset inter_subset_left inter_subset_left
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd, hin p] at hc
    exact hc
  -- Step 3: Handshaking inside `T`: `∑ p ∈ T, (outN A p ∩ T).card = ∑ p ∈ T, (inN A p ∩ T).card`,
  -- and across `S → T`: `∑ u ∈ S, (outN A u ∩ T).card = ∑ p ∈ T, (inN A p ∩ S).card`.
  have hT_hand : ∑ p ∈ T, (outN A p ∩ T).card = ∑ p ∈ T, (inN A p ∩ T).card := by
    have h1 : ∀ p ∈ T, (outN A p ∩ T).card = ∑ q ∈ T, if A p q then 1 else 0 := by
      intro p _
      have hfeq : outN A p ∩ T = T.filter (fun q => A p q) := by
        ext q; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    have h2 : ∀ q ∈ T, (inN A q ∩ T).card = ∑ p ∈ T, if A p q then 1 else 0 := by
      intro q _
      have hfeq : inN A q ∩ T = T.filter (fun p => A p q) := by
        ext p; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hST_swap : ∑ u ∈ S, (outN A u ∩ T).card = ∑ p ∈ T, (inN A p ∩ S).card := by
    have h1 : ∀ u ∈ S, (outN A u ∩ T).card = ∑ p ∈ T, if A u p then 1 else 0 := by
      intro u _
      have hfeq : outN A u ∩ T = T.filter (fun p => A u p) := by
        ext p; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    have h2 : ∀ p ∈ T, (inN A p ∩ S).card = ∑ u ∈ S, if A u p then 1 else 0 := by
      intro p _
      have hfeq : inN A p ∩ S = S.filter (fun u => A u p) := by
        ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
      rw [hfeq, card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hsum1 := sum_le_sum hp_bound
  rw [sum_add_distrib, hT_hand] at hsum1
  have hsum2 := sum_le_sum hp_in
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hsum2
  have hpart1 :
      2 * ∑ u ∈ S, (outN A u ∩ T).card ≤ r * T.card + ∑ p ∈ T, (outN A p \ (S ∪ T)).card := by
    omega
  -- Step 4: Every `u ∈ S` has `outN A u ⊆ S ∪ T`, so `(outN A u ∩ S).card + (outN A u ∩ T).card = r`,
  -- and oriented `S` satisfies `2 * ∑ u ∈ S, (outN A u ∩ S).card ≤ r * (r - 1)`!
  have hu_split : ∀ u ∈ S, (outN A u ∩ S).card + (outN A u ∩ T).card = r := by
    intro u hu
    have hvu : A v u := (mem_filter.mp hu).2
    have hsub : outN A u ⊆ S ∪ T := by
      intro z hz
      have huz : A u z := (mem_filter.mp hz).2
      by_cases hvz : A v z
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ z, hvz⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ z, fun h => hor.2 v u hvu (h ▸ huz), hvz, u, hvu, huz⟩)
    have hunion : outN A u = (outN A u ∩ S) ∪ (outN A u ∩ T) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    have hd : Disjoint (outN A u ∩ S) (outN A u ∩ T) :=
      hdisjST.mono inter_subset_right inter_subset_right
    have hc : (outN A u).card = (outN A u ∩ S).card + (outN A u ∩ T).card := by
      conv_lhs => rw [hunion]; rw [card_union_of_disjoint hd]
    rw [hout u] at hc; omega
  have hS_edges : 2 * ∑ u ∈ S, (outN A u ∩ S).card ≤ r * (r - 1) := by
    have hS_hand : ∑ u ∈ S, (outN A u ∩ S).card = ∑ u ∈ S, (inN A u ∩ S).card := by
      have h1 : ∀ u ∈ S, (outN A u ∩ S).card = ∑ w ∈ S, if A u w then 1 else 0 := by
        intro u _
        have hfeq : outN A u ∩ S = S.filter (fun w => A u w) := by
          ext w; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      have h2 : ∀ w ∈ S, (inN A w ∩ S).card = ∑ u ∈ S, if A u w then 1 else 0 := by
        intro w _
        have hfeq : inN A w ∩ S = S.filter (fun u => A u w) := by
          ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hpt : ∀ u ∈ S, (outN A u ∩ S).card + (inN A u ∩ S).card ≤ r - 1 := by
      intro u hu
      have hd : Disjoint (outN A u ∩ S) (inN A u ∩ S) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
      have hsub : (outN A u ∩ S) ∪ (inN A u ∩ S) ⊆ S.erase u := by
        intro w hw
        rcases mem_union.mp hw with h1 | h2
        · exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp h1).1).2), (mem_inter.mp h1).2⟩
        · exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp h2).1).2), (mem_inter.mp h2).2⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hd, card_erase_of_mem hu, hout v] at hc
      exact hc
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← hS_hand, sum_const, hout v, smul_eq_mul] at hsum
    omega
  have hsum_u : ∑ u ∈ S, (outN A u ∩ S).card + ∑ u ∈ S, (outN A u ∩ T).card = r * r := by
    rw [← sum_add_distrib, sum_congr rfl hu_split, sum_const, hout v, smul_eq_mul]
  have hrr : r * (r + 1) ≤ 2 * ∑ u ∈ S, (outN A u ∩ T).card := by
    cases r with
    | zero => simp
    | succ r' =>
      have hsub1 : (r' + 1) - 1 = r' := Nat.add_sub_cancel r' 1
      rw [hsub1] at hS_edges
      nlinarith
  exact ⟨hpart1, le_trans hrr hpart1⟩

omit [Fintype V] in
/-- **Theorem 8m (`pinch_log_cbq_pos_all_r`)**:
Exact Analytic Positivity of `Log-CBQ` on the Infinite All-`r` `Pinch(r, k)` Family (`x = k / r`):
For EVERY `x : ℝ` with `0 < x < 1`:
  `0 < (1 - x) * Real.log (1 - x) + Real.log (1 + x)`!
(With cubic asymptotic `x^3 / 2 - x^4 / 6 + ... > 0`, proving `Log-CBQ` is strictly positive
and asymptotically tight to `O((k/r)^3)` across all `r ≥ 2k + 1`!) -/
theorem pinch_log_cbq_pos_all_r {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (1 - x) * Real.log (1 - x) + Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (-Real.log (1 - t) - t / (1 + t)) t := by
    intro t ht
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - t)) t := by
      simpa [div_eq_mul_inv] using h1.log h1m
    have h3 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
        ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := h1.mul h2
    have h4 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_add 1).log h1p
    have hadd := h3.add h4
    convert hadd using 1
    field_simp [h1m, h1p]; ring
  have hstrict : StrictMonoOn f (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [(hderiv t ht_ico).deriv]
      have hlog := Real.log_le_sub_one_of_pos (by linarith [ht.2] : (0 : ℝ) < 1 - t)
      have hfrac : t / (1 + t) < t := by
        rw [div_lt_iff₀ (by linarith [ht.1] : (0 : ℝ) < 1 + t)]
        nlinarith [ht.1]
      linarith
  have hlt := hstrict ⟨le_rfl, zero_lt_one⟩ ⟨hx0.le, hx1⟩ hx0
  change f 0 < f x at hlt
  dsimp [f] at hlt
  simp only [sub_zero, one_mul, add_zero, Real.log_one, add_zero] at hlt
  exact hlt

/-- **Theorem 8n (`arc_minimal_s2_ch2_sole_witness_bound`)**:
**All-`r` Arc-Minimal `S2-CH_2` Sole-Witness Law**:
Let `A` be an oriented graph that is an **arc-minimal** counterexample to scale-invariant `S2-CH_2`
(`∀ x, (inN A x).card + (secN x).card < 2 * (outN A x).card`, and deleting any single arc `u → v`
produces a vertex satisfying `S2-CH_2`). Then for EVERY arc `A u v`, deleting `u → v` can ONLY
repair `u` itself, forcing:
  `#{z ∈ secN u | ∀ w, A u w → A w z → w = v} ≤ 1 + (if ∃ w, A u w ∧ A w v then 1 else 0)`!
(At most `1` sole-witness second-neighbor on non-TT arcs, and at most `2` on TT long arcs!) -/
theorem arc_minimal_s2_ch2_sole_witness_bound (A : V → V → Prop)
    (hfail : ∀ x, (inN A x).card + (univ.filter (fun z => Second A x z)).card < 2 * (outN A x).card)
    (hmin : ∀ u v, A u v →
      let A' : V → V → Prop := fun a b => A a b ∧ ¬ (a = u ∧ b = v)
      ∃ x, 2 * (outN A' x).card ≤ (inN A' x).card + (univ.filter (fun z => Second A' x z)).card)
    (u v : V) (huv : A u v) :
    (univ.filter (fun z => Second A u z ∧ ∀ w, A u w → A w z → w = v)).card ≤
      1 + (if ∃ w, A u w ∧ A w v then 1 else 0) := by
  let A' : V → V → Prop := fun a b => A a b ∧ ¬ (a = u ∧ b = v)
  obtain ⟨x, hx⟩ := hmin u v huv
  change 2 * (outN A' x).card ≤ (inN A' x).card + (univ.filter (fun z => Second A' x z)).card at hx
  -- Step 1: Prove `x = u` (every `x ≠ u` has `outN A' x = outN A x`, `inN A' x ⊆ inN A x`, `secN A' x ⊆ secN A x`)!
  have hxu : x = u := by
    by_contra hne
    have hout_eq : outN A' x = outN A x := by
      ext b; simp only [outN, mem_filter, mem_univ, true_and, A']; tauto
    have hin_sub : inN A' x ⊆ inN A x := by
      intro a ha
      simp only [inN, mem_filter, mem_univ, true_and, A'] at ha ⊢
      exact ha.1
    have hsec_sub : univ.filter (fun z => Second A' x z) ⊆ univ.filter (fun z => Second A x z) := by
      intro z hz
      rcases (mem_filter.mp hz).2 with ⟨hnez, hnxz', w, hxw', hwz'⟩
      have hnxz : ¬ A x z := fun hxz => hnxz' ⟨hxz, fun h => hne h.1⟩
      exact mem_filter.mpr ⟨mem_univ z, hnez, hnxz, w, hxw'.1, hwz'.1⟩
    have h1 := card_le_card hin_sub
    have h2 := card_le_card hsec_sub
    have h3 := hfail x
    rw [hout_eq] at hx
    omega
  rw [hxu] at hx
  -- Step 2: At `u`: `(inN A' u).card ≤ (inN A u).card`, `(outN A' u).card = (outN A u).card - 1`.
  have hin_le : (inN A' u).card ≤ (inN A u).card := card_le_card (by
    intro a ha
    simp only [inN, mem_filter, mem_univ, true_and, A'] at ha ⊢
    exact ha.1)
  have hout_u : outN A' u = (outN A u).erase v := by
    ext b; simp only [outN, mem_filter, mem_erase, mem_univ, true_and, A']
    tauto
  have hv_mem : v ∈ outN A u := mem_filter.mpr ⟨mem_univ v, huv⟩
  have hout_card : (outN A' u).card = (outN A u).card - 1 := by
    rw [hout_u, card_erase_of_mem hv_mem]
  have hout_pos : 1 ≤ (outN A u).card := card_pos.mpr ⟨v, hv_mem⟩
  -- Step 3: Compare `secN A' u` with `(secN A u \ soleSet) ∪ (if TT then {v} else ∅)`!
  set secA := univ.filter (fun z => Second A u z)
  set secA' := univ.filter (fun z => Second A' u z)
  set soleSet := univ.filter (fun z => Second A u z ∧ ∀ w, A u w → A w z → w = v)
  have hsole_sub : soleSet ⊆ secA := fun z hz => mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
  have hsec'_sub : ∀ z ∈ secA', z ∈ secA \ soleSet ∨ (z = v ∧ ∃ w, A u w ∧ A w v) := by
    intro z hz
    rcases (mem_filter.mp hz).2 with ⟨hnez, hnuz', w, huw', hwz'⟩
    have hw_ne_v : w ≠ v := fun h => huw'.2 ⟨rfl, h⟩
    by_cases hzv : z = v
    · exact Or.inr ⟨hzv, w, huw'.1, hzv ▸ hwz'.1⟩
    · have hnuz : ¬ A u z := fun huz => hnuz' ⟨huz, fun h => hzv h.2⟩
      have hz_sec : z ∈ secA := mem_filter.mpr ⟨mem_univ z, hnez, hnuz, w, huw'.1, hwz'.1⟩
      have hz_not_sole : z ∉ soleSet := fun h => hw_ne_v ((mem_filter.mp h).2.2 w huw'.1 hwz'.1)
      exact Or.inl (mem_sdiff.mpr ⟨hz_sec, hz_not_sole⟩)
  have hsec'_card : secA'.card ≤ (secA \ soleSet).card + (if ∃ w, A u w ∧ A w v then 1 else 0) := by
    by_cases htt : ∃ w, A u w ∧ A w v
    · rw [ite_eq_left htt]
      have hsub : secA' ⊆ insert v (secA \ soleSet) := by
        intro z hz
        rcases hsec'_sub z hz with h1 | ⟨h1, _⟩
        · exact mem_insert_of_mem h1
        · rw [h1]; exact mem_insert_self v _
      exact le_trans (card_le_card hsub) (card_insert_le v _)
    · rw [ite_eq_right htt, add_zero]
      have hsub : secA' ⊆ secA \ soleSet := by
        intro z hz
        rcases hsec'_sub z hz with h1 | ⟨_, hex⟩
        · exact h1
        · exact absurd hex htt
      exact card_le_card hsub
  have hsdiff_card : (secA \ soleSet).card + soleSet.card = secA.card := by
    have := Finset.card_sdiff_add_card_inter secA soleSet
    rwa [Finset.inter_eq_right.mpr hsole_sub] at this
  have hfu : (inN A u).card + secA.card < 2 * (outN A u).card := hfail u
  have hx' : 2 * (outN A' u).card ≤ (inN A' u).card + secA'.card := hx
  omega

/-- **Theorem 8o (`tournament_nested_dom_separation`)**:
**Exact Nested-Domination Separation Identity**:
For EVERY finite tournament `A`, EVERY `w ≥ 0` with `∀ y, 1 ≤ (Aw)_y`, and EVERY `x, z, v : V`
such that `x ∈ domOutN A z` AND `x ∈ domOutN A v`:
  `(1 - secondInWeight A w z) + (1 - secondInWeight A w v) ≤`
    `2 * (inWeight A w x - inWeight A w v - w v) + (inWeight A w x - inWeight A w z - w z) + 2 * domOutWeight A w z`! -/
theorem tournament_nested_dom_separation (A : V → V → Prop) (ht : IsTournament A)
    (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) (hc : ∀ y, 1 ≤ outWeight A w y)
    (x z v : V) (hxz : x ∈ domOutN A z) (hxv : x ∈ domOutN A v) :
    (1 - secondInWeight A w z) + (1 - secondInWeight A w v) ≤
      2 * (inWeight A w x - inWeight A w v - w v) +
        (inWeight A w x - inWeight A w z - w z) + 2 * domOutWeight A w z := by
  -- Helper: `inN A a ∪ {a} ⊆ inN A x` whenever `x ∈ domOutN A a`.
  have hdom_in : ∀ a, x ∈ domOutN A a → insert a (inN A a) ⊆ inN A x := by
    intro a hxa s hs
    have hax : A a x := (mem_filter.mp hxa).2.1
    have hdoma : ∀ u, A x u → A a u := (mem_filter.mp hxa).2.2
    rcases mem_insert.mp hs with rfl | hsa
    · exact mem_filter.mpr ⟨mem_univ s, hax⟩
    · have hsa' : A s a := (mem_filter.mp hsa).2
      have hne : s ≠ x := fun h => ht.1.2 a x hax (h ▸ hsa')
      have hsx : A s x := (ht.2 s x hne).resolve_right (fun hxs => ht.1.2 s a hsa' (hdoma s hxs))
      exact mem_filter.mpr ⟨mem_univ s, hsx⟩
  have hnot_in_self : ∀ a, a ∉ inN A a := fun a h => ht.1.1 a (mem_filter.mp h).2
  set Dz := domOutN A z
  set Uz := outN A z \ Dz
  set Dv := domOutN A v
  set Uv := outN A v \ Dv
  set Y := Uz ∩ Dv
  have hUz_w : ∑ y ∈ Uz, w y = secondInWeight A w z := by
    have hsub : Dz ⊆ outN A z := fun a ha => mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2.1⟩
    have hsplit : ∑ y ∈ Uz, w y + ∑ y ∈ Dz, w y = outWeight A w z := sum_sdiff hsub
    have hDz : ∑ y ∈ Dz, w y = domOutWeight A w z := rfl
    linarith [(tournament_u_add_d_eq_c A ht w z).2]
  have hUv_w : ∑ y ∈ Uv, w y = secondInWeight A w v := by
    have hsub : Dv ⊆ outN A v := fun a ha => mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2.1⟩
    have hsplit : ∑ y ∈ Uv, w y + ∑ y ∈ Dv, w y = outWeight A w v := sum_sdiff hsub
    have hDv : ∑ y ∈ Dv, w y = domOutWeight A w v := rfl
    linarith [(tournament_u_add_d_eq_c A ht w v).2]
  -- Bound 1: `w(I_z \ (I_v ∪ {v})) ≤ r_x - r_v - w_v`
  have hDelta : ∑ s ∈ inN A z \ insert v (inN A v), w s ≤ inWeight A w x - inWeight A w v - w v := by
    have hsub : insert v (inN A v) ∪ (inN A z \ insert v (inN A v)) ⊆ inN A x :=
      union_subset (hdom_in v hxv) (subset_trans sdiff_subset (subset_trans (subset_insert z _) (hdom_in z hxz)))
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hw s)
    rw [sum_union disjoint_sdiff_self_right, sum_insert (hnot_in_self v)] at hle
    change w v + inWeight A w v + ∑ s ∈ inN A z \ insert v (inN A v), w s ≤ inWeight A w x at hle
    linarith
  have hrx_ge_v : 0 ≤ inWeight A w x - inWeight A w v - w v :=
    le_trans (sum_nonneg (fun s _ => hw s)) hDelta
  -- Bound 2: `w(Uz ∩ (I_v ∪ {v})) ≤ r_x - r_z - w_z`
  have hUIv : ∑ y ∈ Uz ∩ insert v (inN A v), w y ≤ inWeight A w x - inWeight A w z - w z := by
    have hdisj : Disjoint (insert z (inN A z)) (Uz ∩ insert v (inN A v)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have hzy : A z y := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2).1).1).2
      rcases mem_insert.mp h1 with rfl | hyz
      · exact ht.1.1 y hzy
      · exact ht.1.2 z y hzy (mem_filter.mp hyz).2
    have hsub : insert z (inN A z) ∪ (Uz ∩ insert v (inN A v)) ⊆ inN A x :=
      union_subset (hdom_in z hxz) (subset_trans inter_subset_right (hdom_in v hxv))
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hw s)
    rw [sum_union hdisj, sum_insert (hnot_in_self z)] at hle
    change w z + inWeight A w z + ∑ y ∈ Uz ∩ insert v (inN A v), w y ≤ inWeight A w x at hle
    linarith
  -- Bound 3: `Uz \ Y ⊆ Uv ∪ (Uz ∩ (I_v ∪ {v}))`!
  have hsum_union_le : ∀ s₁ s₂ : Finset V, ∑ a ∈ s₁ ∪ s₂, w a ≤ ∑ a ∈ s₁, w a + ∑ a ∈ s₂, w a := by
    intro s₁ s₂
    have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
    have h2 : 0 ≤ ∑ a ∈ s₁ ∩ s₂, w a := sum_nonneg (fun a _ => hw a)
    linarith
  have hUz_sdiff_Y : ∑ y ∈ Uz \ Y, w y ≤ secondInWeight A w v + ∑ y ∈ Uz ∩ insert v (inN A v), w y := by
    have hsub : Uz \ Y ⊆ Uv ∪ (Uz ∩ insert v (inN A v)) := by
      intro y hy
      have hyUz := (mem_sdiff.mp hy).1
      have hynY := (mem_sdiff.mp hy).2
      have hynDv : y ∉ Dv := fun hDv => hynY (mem_inter.mpr ⟨hyUz, hDv⟩)
      by_cases hyv : y = v
      · subst hyv; exact mem_union_right _ (mem_inter.mpr ⟨hyUz, mem_insert_self y _⟩)
      · rcases ht.2 v y (Ne.symm hyv) with hvy | hyv_arc
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ y, hvy⟩, hynDv⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hyUz, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ y, hyv_arc⟩)⟩)
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hw s)
    have hun := hsum_union_le Uv (Uz ∩ insert v (inN A v))
    linarith
  have hY_split : ∑ y ∈ Y, w y + ∑ y ∈ Uz \ Y, w y = secondInWeight A w z := by
    have h1 := sum_sdiff (f := w) (inter_subset_left : Y ⊆ Uz)
    linarith
  have hdz_nn : 0 ≤ domOutWeight A w z := sum_nonneg (fun a _ => hw a)
  have hu_dz : 2 * (1 - secondInWeight A w z) ≤ domOutWeight A w z := by
    have hquad := tournament_sharp_dom_quadratic A ht w hw hc z
    have hsq_nn : 0 ≤ ∑ a ∈ domOutN A z, (w a) ^ 2 := sum_nonneg (fun a _ => sq_nonneg (w a))
    by_cases hdp : 0 < domOutWeight A w z
    · nlinarith
    · have hd0 : domOutWeight A w z = 0 := le_antisymm (not_lt.mp hdp) hdz_nn
      have hud := (tournament_u_add_d_eq_c A ht w z).2
      linarith [hc z]
  by_cases hYpos : 0 < ∑ y ∈ Y, w y
  · -- Case `w(Y) > 0`: sum `w_y c_y ≥ w_y` over `y ∈ Y`!
    have hy_out : ∀ y ∈ Y,
        outWeight A w y ≤
          (∑ u ∈ Y, if A y u then w u else 0) +
          (∑ u ∈ Uz \ Y, w u) + domOutWeight A w z + (∑ s ∈ inN A z \ insert v (inN A v), w s) := by
      intro y hy
      have hyUz := (mem_inter.mp hy).1
      have hyDv := (mem_inter.mp hy).2
      have hzy : A z y := (mem_filter.mp (mem_sdiff.mp hyUz).1).2
      have hvy : A v y := (mem_filter.mp hyDv).2.1
      have hdomy : ∀ u, A y u → A v u := (mem_filter.mp hyDv).2.2
      have hsub_y : outN A y ⊆ (outN A y ∩ Y) ∪ (Uz \ Y) ∪ Dz ∪ (inN A z \ insert v (inN A v)) := by
        intro u hu
        have hyu : A y u := (mem_filter.mp hu).2
        have hvu : A v u := hdomy u hyu
        have hu_not_Iv : u ∉ insert v (inN A v) := by
          intro hmem
          rcases mem_insert.mp hmem with rfl | huv
          · exact ht.1.1 u hvu
          · exact ht.1.2 v u hvu (mem_filter.mp huv).2
        by_cases huz : u = z
        · exact absurd (huz ▸ hyu) (fun hyz => ht.1.2 z y hzy hyz)
        · rcases ht.2 z u (Ne.symm huz) with hzu | huz_arc
          · by_cases huDz : u ∈ Dz
            · exact mem_union_left _ (mem_union_right _ huDz)
            · have huUz : u ∈ Uz := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ u, hzu⟩, huDz⟩
              by_cases huY : u ∈ Y
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hu, huY⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨huUz, huY⟩)))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ u, huz_arc⟩, hu_not_Iv⟩)
      have hle := sum_le_sum_of_subset_of_nonneg hsub_y (fun u _ _ => hw u)
      have h1 := hsum_union_le ((outN A y ∩ Y) ∪ (Uz \ Y) ∪ Dz) (inN A z \ insert v (inN A v))
      have h2 := hsum_union_le ((outN A y ∩ Y) ∪ (Uz \ Y)) Dz
      have h3 := hsum_union_le (outN A y ∩ Y) (Uz \ Y)
      have hY_eq : ∑ u ∈ outN A y ∩ Y, w u = ∑ u ∈ Y, if A y u then w u else 0 := by
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
      have hDz_eq : ∑ u ∈ Dz, w u = domOutWeight A w z := rfl
      change outWeight A w y ≤ _ at hle
      linarith
    have hsum_Y := sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (le_trans (hc y) (hy_out y hy)) (hw y))
    simp_rw [mul_add, sum_add_distrib, ← sum_mul] at hsum_Y
    have hY_tour : 2 * (∑ y ∈ Y, w y * ∑ u ∈ Y, if A y u then w u else 0) ≤ (∑ y ∈ Y, w y) ^ 2 := by
      have h2eq :
          2 * (∑ y ∈ Y, w y * ∑ u ∈ Y, if A y u then w u else 0) =
          ∑ y ∈ Y, ∑ u ∈ Y, ((if A y u then w y * w u else 0) + (if A u y then w y * w u else 0)) := by
        have hA : (∑ y ∈ Y, w y * ∑ u ∈ Y, if A y u then w u else 0) =
            ∑ y ∈ Y, ∑ u ∈ Y, if A y u then w y * w u else 0 :=
          sum_congr rfl (fun y _ => by rw [mul_sum]; exact sum_congr rfl (fun u _ => by split <;> ring))
        have hB : (∑ y ∈ Y, ∑ u ∈ Y, if A y u then w y * w u else 0) =
            ∑ y ∈ Y, ∑ u ∈ Y, if A u y then w y * w u else 0 := by
          rw [sum_comm]
          exact sum_congr rfl (fun y _ => sum_congr rfl (fun u _ => by split <;> ring))
        simp_rw [sum_add_distrib]
        linarith
      rw [h2eq]
      have hsq : (∑ y ∈ Y, w y) ^ 2 = ∑ y ∈ Y, ∑ u ∈ Y, w y * w u := by
        rw [sq, sum_mul]; exact sum_congr rfl (fun y _ => mul_sum _ _ _)
      rw [hsq]
      refine sum_le_sum (fun y _ => sum_le_sum (fun u _ => ?_))
      by_cases hyu : y = u
      · subst hyu; simp [ht.1.1 y]; exact mul_nonneg (hw y) (hw y)
      · rcases ht.2 y u hyu with h1 | h2
        · have hnot : ¬ A u y := fun h => ht.1.2 y u h1 h
          simp [h1, hnot]
        · have hnot : ¬ A y u := fun h => ht.1.2 u y h2 h
          simp [h2, hnot]
    have hdiv :
        2 ≤ (∑ y ∈ Y, w y) + 2 * (∑ u ∈ Uz \ Y, w u) + 2 * domOutWeight A w z +
          2 * (∑ s ∈ inN A z \ insert v (inN A v), w s) := by
      nlinarith
    linarith
  · -- Case `w(Y) = 0`: `u_z = w(Uz \ Y) ≤ u_v + (r_x - r_z - w_z)` and `2(1 - u_z) ≤ d_z`!
    have hY0 : ∑ y ∈ Y, w y = 0 := le_antisymm (not_lt.mp hYpos) (sum_nonneg (fun y _ => hw y))
    linarith

/-- **Theorem 8p (`reg_r_min_secondOut`)**:
**Universal All-`r` Regular Minimum Second-Neighborhood Floor (`⌈(r + 1) / 2⌉ ≤ d^{++}(v)`)**:
For EVERY finite oriented graph `A` with constant out-degree `r > 0` and EVERY vertex `v : V`:
  `r + 1 ≤ 2 * (univ.filter (fun z => Second A v z)).card`!
(In particular `2 ≤ d^{++}(v)` for `r = 3`, `3 ≤ d^{++}(v)` for `r = 4`, etc., for ALL `r ≥ 1`!) -/
theorem reg_r_min_secondOut (A : V → V → Prop) (r : ℕ) (hr : 0 < r) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = r) (v : V) :
    r + 1 ≤ 2 * (univ.filter (fun z => Second A v z)).card := by
  set S : Finset V := outN A v
  set T : Finset V := univ.filter (fun z => Second A v z)
  have hS_edges : 2 * ∑ u ∈ S, (outN A u ∩ S).card ≤ r * (r - 1) := by
    have hS_hand : ∑ u ∈ S, (outN A u ∩ S).card = ∑ u ∈ S, (inN A u ∩ S).card := by
      have h1 : ∀ u ∈ S, (outN A u ∩ S).card = ∑ w ∈ S, if A u w then 1 else 0 := by
        intro u _
        have hfeq : outN A u ∩ S = S.filter (fun w => A u w) := by
          ext w; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      have h2 : ∀ w ∈ S, (inN A w ∩ S).card = ∑ u ∈ S, if A u w then 1 else 0 := by
        intro w _
        have hfeq : inN A w ∩ S = S.filter (fun u => A u w) := by
          ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hpt : ∀ u ∈ S, (outN A u ∩ S).card + (inN A u ∩ S).card ≤ r - 1 := by
      intro u hu
      have hd : Disjoint (outN A u ∩ S) (inN A u ∩ S) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
      have hsub : (outN A u ∩ S) ∪ (inN A u ∩ S) ⊆ S.erase u := by
        intro w hw
        rcases mem_union.mp hw with h1 | h2
        · exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp h1).1).2), (mem_inter.mp h1).2⟩
        · exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp h2).1).2), (mem_inter.mp h2).2⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hd, card_erase_of_mem hu, hout v] at hc
      exact hc
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← hS_hand, sum_const, hout v, smul_eq_mul] at hsum
    omega
  have hu_le : ∀ u ∈ S, r ≤ (outN A u ∩ S).card + T.card := by
    intro u hu
    have hvu : A v u := (mem_filter.mp hu).2
    have hdiff : outN A u \ S ⊆ T := by
      intro z hz
      rw [mem_sdiff] at hz
      have huz : A u z := (mem_filter.mp hz.1).2
      exact mem_filter.mpr ⟨mem_univ z, fun h => hor.2 v u hvu (h ▸ huz),
        fun hvz => hz.2 (mem_filter.mpr ⟨mem_univ z, hvz⟩), u, hvu, huz⟩
    have hc := card_le_card hdiff
    have hpart := Finset.card_sdiff_add_card_inter (outN A u) S
    rw [hout u] at hpart
    omega
  have hsum_u := sum_le_sum hu_le
  rw [sum_const, sum_add_distrib, sum_const, hout v, smul_eq_mul, smul_eq_mul] at hsum_u
  have hmul : r * (r + 1) ≤ r * (2 * T.card) := by
    cases r with
    | zero => omega
    | succ r' =>
      have hsub1 : (r' + 1) - 1 = r' := Nat.add_sub_cancel r' 1
      rw [hsub1] at hS_edges
      nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hr

omit [Fintype V] in
/-- **Theorem 8q (`cyc_block_sum_of_squares_cbq_and_bad_out_avg`)**:
**All-`d`, All-`r` Exact Sum-of-Squares Theorem for `Cyc-L([1..d])` Regular Blowups**:
For EVERY `m ≥ 1` (`m = d + 1`), EVERY cyclic block-size vector `s : Fin m → ℝ`, and EVERY `smin ≥ 0`:
1. Exact global `CBQ` sum-of-squares identity:
   `∑ i : Fin m, s i * (s i - s (i - 1)) = (1 / 2) * ∑ i : Fin m, (s i - s (i - 1)) ^ 2 ≥ 0`;
2. Exact local `Bad-Out-Average > r` identity: for EVERY `Bad` block `i` (`s i < s (i - 1)`):
   `(s i - smin) * (s i - s (i - 1)) + ∑ j ∈ univ.erase i, s j * (s j - s (j - 1)) =`
     `(1 / 2) * ∑ a : Fin m, (s a - s (a - 1)) ^ 2 + smin * (s (i - 1) - s i) > 0`! -/
theorem cyc_block_sum_of_squares_cbq_and_bad_out_avg {m : ℕ} [NeZero m]
    (s : Fin m → ℝ) (smin : ℝ) (hsmin : 0 ≤ smin) :
    (∑ i : Fin m, s i * (s i - s (i - 1)) = (1 / 2 : ℝ) * ∑ i : Fin m, (s i - s (i - 1)) ^ 2) ∧
    (0 ≤ ∑ i : Fin m, s i * (s i - s (i - 1))) ∧
    (∀ i : Fin m, s i < s (i - 1) →
      (s i - smin) * (s i - s (i - 1)) + ∑ j ∈ (univ : Finset (Fin m)).erase i, s j * (s j - s (j - 1)) =
        (1 / 2 : ℝ) * ∑ a : Fin m, (s a - s (a - 1)) ^ 2 + smin * (s (i - 1) - s i) ∧
      0 < (s i - smin) * (s i - s (i - 1)) + ∑ j ∈ (univ : Finset (Fin m)).erase i, s j * (s j - s (j - 1))) := by
  have hshift : ∑ i : Fin m, (s (i - 1)) ^ 2 = ∑ i : Fin m, (s i) ^ 2 := by
    let e : Fin m ≃ Fin m := Equiv.subRight 1
    exact Fintype.sum_equiv e (fun i => (s (i - 1)) ^ 2) (fun i => (s i) ^ 2) (fun _ => rfl)
  have hsq : ∑ i : Fin m, s i * (s i - s (i - 1)) = (1 / 2 : ℝ) * ∑ i : Fin m, (s i - s (i - 1)) ^ 2 := by
    have hexp : ∑ i : Fin m, (s i - s (i - 1)) ^ 2 =
        (∑ i : Fin m, (s i) ^ 2) - 2 * (∑ i : Fin m, s i * s (i - 1)) + ∑ i : Fin m, (s (i - 1)) ^ 2 := by
      have hpt : ∀ i : Fin m, (s i - s (i - 1)) ^ 2 = (s i) ^ 2 - 2 * (s i * s (i - 1)) + (s (i - 1)) ^ 2 :=
        fun i => by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hL : ∑ i : Fin m, s i * (s i - s (i - 1)) =
        (∑ i : Fin m, (s i) ^ 2) - ∑ i : Fin m, s i * s (i - 1) := by
      have hpt : ∀ i : Fin m, s i * (s i - s (i - 1)) = (s i) ^ 2 - s i * s (i - 1) := fun i => by ring
      simp_rw [hpt, sum_sub_distrib]
    linarith
  have hnn : 0 ≤ ∑ i : Fin m, s i * (s i - s (i - 1)) := by
    rw [hsq]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => sq_nonneg _))
  refine ⟨hsq, hnn, fun i hi => ?_⟩
  have herase := Finset.add_sum_erase (univ : Finset (Fin m)) (fun j => s j * (s j - s (j - 1))) (mem_univ i)
  have heq :
      (s i - smin) * (s i - s (i - 1)) + ∑ j ∈ (univ : Finset (Fin m)).erase i, s j * (s j - s (j - 1)) =
      (1 / 2 : ℝ) * ∑ a : Fin m, (s a - s (a - 1)) ^ 2 + smin * (s (i - 1) - s i) := by
    linarith
  have hsq_pos : 0 < ∑ a : Fin m, (s a - s (a - 1)) ^ 2 := by
    have hterm : 0 < (s i - s (i - 1)) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact lt_of_lt_of_le hterm
      (single_le_sum (f := fun a : Fin m => (s a - s (a - 1)) ^ 2) (fun a _ => sq_nonneg _) (mem_univ i))
  have hsmin_nn : 0 ≤ smin * (s (i - 1) - s i) := mul_nonneg hsmin (by linarith)
  exact ⟨heq, by linarith⟩

/-- **Theorem 8r (`reg4_bad_T_acyclic`)**:
**`4`-Regular Trapped Second-Neighborhood Acyclicity Lemma**:
In EVERY finite `4`-regular oriented graph `A`, for EVERY `Bad` vertex `v` (`(secN v).card < 4`):
1. `(secN v).card = 3`,
2. There exists a full-in-degree vertex `p₁ ∈ secN v` with `inN A p₁ = outN A v`, AND
3. `secN v` has a sink `q ∈ secN v` with `outN A q ∩ secN v = ∅`! -/
theorem reg4_bad_T_acyclic (A : V → V → Prop) (hor : IsOriented A)
    (hout : ∀ x, (outN A x).card = 4) (hin : ∀ x, (inN A x).card = 4) (v : V)
    (hbad : (univ.filter (fun z => Second A v z)).card < 4) :
    (univ.filter (fun z => Second A v z)).card = 3 ∧
    (∃ p₁ ∈ univ.filter (fun z => Second A v z), inN A p₁ = outN A v) ∧
    (∃ q ∈ univ.filter (fun z => Second A v z), outN A q ∩ univ.filter (fun z => Second A v z) = ∅) := by
  set S : Finset V := outN A v
  set T : Finset V := univ.filter (fun z => Second A v z)
  have hge3 : 3 ≤ T.card := by
    have h : 4 + 1 ≤ 2 * T.card := reg_r_min_secondOut A 4 (by omega) hor hout v
    omega
  have hT3 : T.card = 3 := by omega
  -- From `reg_r_third_neighborhood_flood`, `2 * e(S → T) ≥ 4 * 5 = 20`, so `e(S → T) ≥ 10`.
  have hST_ge10 : 10 ≤ ∑ p ∈ T, (inN A p ∩ S).card := by
    have hdisjST : Disjoint S T := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2
    have hST_swap : ∑ u ∈ S, (outN A u ∩ T).card = ∑ p ∈ T, (inN A p ∩ S).card := by
      have h1 : ∀ u ∈ S, (outN A u ∩ T).card = ∑ p ∈ T, if A u p then 1 else 0 := by
        intro u _
        have hfeq : outN A u ∩ T = T.filter (fun p => A u p) := by
          ext p; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      have h2 : ∀ p ∈ T, (inN A p ∩ S).card = ∑ u ∈ S, if A u p then 1 else 0 := by
        intro p _
        have hfeq : inN A p ∩ S = S.filter (fun u => A u p) := by
          ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
        rw [hfeq, card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hS_edges : 2 * ∑ u ∈ S, (outN A u ∩ S).card ≤ 12 := by
      have hS_hand : ∑ u ∈ S, (outN A u ∩ S).card = ∑ u ∈ S, (inN A u ∩ S).card := by
        have h1 : ∀ u ∈ S, (outN A u ∩ S).card = ∑ w ∈ S, if A u w then 1 else 0 := by
          intro u _
          have hfeq : outN A u ∩ S = S.filter (fun w => A u w) := by
            ext w; simp only [mem_inter, outN, mem_filter, mem_univ, true_and, and_comm]
          rw [hfeq, card_filter]
        have h2 : ∀ w ∈ S, (inN A w ∩ S).card = ∑ u ∈ S, if A u w then 1 else 0 := by
          intro w _
          have hfeq : inN A w ∩ S = S.filter (fun u => A u w) := by
            ext u; simp only [mem_inter, inN, mem_filter, mem_univ, true_and, and_comm]
          rw [hfeq, card_filter]
        rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
      have hpt : ∀ u ∈ S, (outN A u ∩ S).card + (inN A u ∩ S).card ≤ 3 := by
        intro u hu
        have hd : Disjoint (outN A u ∩ S) (inN A u ∩ S) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact hor.2 u w (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
        have hsub : (outN A u ∩ S) ∪ (inN A u ∩ S) ⊆ S.erase u := by
          intro w hw
          rcases mem_union.mp hw with h1 | h2
          · exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp h1).1).2), (mem_inter.mp h1).2⟩
          · exact mem_erase.mpr ⟨fun h => hor.1 u (h ▸ (mem_filter.mp (mem_inter.mp h2).1).2), (mem_inter.mp h2).2⟩
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hd, card_erase_of_mem hu, hout v] at hc
        exact hc
      have hsum := sum_le_sum hpt
      rw [sum_add_distrib, ← hS_hand, sum_const, hout v, smul_eq_mul] at hsum
      omega
    have hu_split : ∀ u ∈ S, (outN A u ∩ S).card + (outN A u ∩ T).card = 4 := by
      intro u hu
      have hvu : A v u := (mem_filter.mp hu).2
      have hsub : outN A u ⊆ S ∪ T := by
        intro z hz
        have huz : A u z := (mem_filter.mp hz).2
        by_cases hvz : A v z
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ z, hvz⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ z, fun h => hor.2 v u hvu (h ▸ huz), hvz, u, hvu, huz⟩)
      have hunion : outN A u = (outN A u ∩ S) ∪ (outN A u ∩ T) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
      have hd : Disjoint (outN A u ∩ S) (outN A u ∩ T) := hdisjST.mono inter_subset_right inter_subset_right
      have hc : (outN A u).card = (outN A u ∩ S).card + (outN A u ∩ T).card := by
        conv_lhs => rw [hunion]; rw [card_union_of_disjoint hd]
      rw [hout u] at hc; omega
    have hsum_u : ∑ u ∈ S, (outN A u ∩ S).card + ∑ u ∈ S, (outN A u ∩ T).card = 16 := by
      rw [← sum_add_distrib, sum_congr rfl hu_split, sum_const, hout v, smul_eq_mul]
    omega
  -- Pigeonhole on `T` (`|T| = 3`, sum `≥ 10`): `∃ p₁ ∈ T` with `(inN A p₁ ∩ S).card ≥ 4`, hence `inN A p₁ = S`!
  have hex_p1 : ∃ p₁ ∈ T, inN A p₁ = S := by
    have hex4 : ∃ p₁ ∈ T, 4 ≤ (inN A p₁ ∩ S).card := by
      by_contra! hall
      have hle : ∑ p ∈ T, (inN A p ∩ S).card ≤ ∑ _p ∈ T, 3 := sum_le_sum (fun p hp => by have := hall p hp; omega)
      rw [sum_const, hT3, smul_eq_mul] at hle
      omega
    obtain ⟨p₁, hp1T, hp1_4⟩ := hex4
    have hsub1 : inN A p₁ ∩ S ⊆ inN A p₁ := inter_subset_left
    have hsub2 : inN A p₁ ∩ S ⊆ S := inter_subset_right
    have heq1 : inN A p₁ ∩ S = inN A p₁ := Finset.eq_of_subset_of_card_le hsub1 (by rw [hin p₁]; exact hp1_4)
    have heq2 : inN A p₁ ∩ S = S := Finset.eq_of_subset_of_card_le hsub2 (by rw [hout v]; exact hp1_4)
    exact ⟨p₁, hp1T, heq1.symm.trans heq2⟩
  obtain ⟨p₁, hp1T, hp1_in⟩ := hex_p1
  -- Since `inN A p₁ = S` and `Disjoint S T`, NO vertex in `T` beats `p₁`!
  have hno_to_p1 : ∀ w ∈ T, ¬ A w p₁ := by
    intro w hw hwp1
    have hwS : w ∈ S := by rw [← hp1_in]; exact mem_filter.mpr ⟨mem_univ w, hwp1⟩
    exact (mem_filter.mp hw).2.2.1 (mem_filter.mp hwS).2
  -- `T.erase p₁` has cardinality `2`: `{p₂, p₃}`; by asymmetry one of them has no out-arc to the other!
  have herase2 : (T.erase p₁).card = 2 := by rw [card_erase_of_mem hp1T, hT3]
  obtain ⟨p₂, p₃, hne23, hpair⟩ := Finset.card_eq_two.mp herase2
  have hp2_mem : p₂ ∈ T.erase p₁ := by rw [hpair]; simp
  have hp3_mem : p₃ ∈ T.erase p₁ := by rw [hpair]; simp
  have hp2T : p₂ ∈ T := mem_of_mem_erase hp2_mem
  have hp3T : p₃ ∈ T := mem_of_mem_erase hp3_mem
  have hT_eq : T = {p₁, p₂, p₃} := by
    rw [← insert_erase hp1T, hpair]
  have hex_sink : ∃ q ∈ T, outN A q ∩ T = ∅ := by
    by_cases h23 : A p₂ p₃
    · refine ⟨p₃, hp3T, Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)⟩
      have hp3z : A p₃ z := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzT : z ∈ T := (mem_inter.mp hz).2
      rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
      rcases hzT with hz | hz | hz
      · rw [hz] at hp3z; exact hno_to_p1 p₃ hp3T hp3z
      · rw [hz] at hp3z; exact hor.2 p₂ p₃ h23 hp3z
      · rw [hz] at hp3z; exact hor.1 p₃ hp3z
    · refine ⟨p₂, hp2T, Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)⟩
      have hp2z : A p₂ z := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzT : z ∈ T := (mem_inter.mp hz).2
      rw [hT_eq, mem_insert, mem_insert, mem_singleton] at hzT
      rcases hzT with hz | hz | hz
      · rw [hz] at hp2z; exact hno_to_p1 p₂ hp2T hp2z
      · rw [hz] at hp2z; exact hor.1 p₂ hp2z
      · rw [hz] at hp2z; exact h23 hp2z
  exact ⟨hT3, ⟨p₁, hp1T, hp1_in⟩, hex_sink⟩


end
end LeanCH.Breakthroughs20261207.WholePieGlobalBounds

/-! ## Section 9: Strict Standard-Axiom Audit (`#guard_msgs`) -/

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.forward_backward_log_weight_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.forward_backward_log_weight_identity

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.geometric_mean_t1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.geometric_mean_t1

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.t1_pythagorean_bregman_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.t1_pythagorean_bregman_decomposition

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.half_a_implies_uc2_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.half_a_implies_uc2_cum

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.half_b_implies_uc2_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.half_b_implies_uc2_cum

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.log_avg_implies_linear_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.log_avg_implies_linear_avg

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.exact_eq_walk_quad_eq_chiSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.exact_eq_walk_quad_eq_chiSq

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.out_regular_matPow_quad_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.out_regular_matPow_quad_identity

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_cum_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_cum_cancellation

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_domOutN_poset_and_inWeight_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_domOutN_poset_and_inWeight_mono

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_pointwise_log_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_pointwise_log_dom

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_small_dom_pointwise_log_add_secondIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_small_dom_pointwise_log_add_secondIn

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_small_dom_uc2_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_small_dom_uc2_cum

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_kl_dom_implies_uc2_cum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_kl_dom_implies_uc2_cum

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_balanced_weights_cbq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_balanced_weights_cbq

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.ttf_cbq_and_eulerian_average_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.ttf_cbq_and_eulerian_average_seymour

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_ttf_average_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_ttf_average_seymour

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.shortcut_free_all_q_cbq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.shortcut_free_all_q_cbq

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_shortcut_free_ch_all_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_shortcut_free_ch_all_q

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.all_q_pruning_seed_preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.all_q_pruning_seed_preservation

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.qFree_blowup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.qFree_blowup

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_maxDeg2_average_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_maxDeg2_average_seymour

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_fisher_s2_ch2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_fisher_s2_ch2

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_dom_poset_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_dom_poset_sum_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.ttf_geom_and_linear_s2_ch2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.ttf_geom_and_linear_s2_ch2

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.shortcut_free_all_q_s2_chk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.shortcut_free_all_q_s2_chk

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.shortcut_free_nonregular_ch_all_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.shortcut_free_nonregular_ch_all_q

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.maxOutDeg2_s2_ch2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.maxOutDeg2_s2_ch2

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.maxOutDeg2_ch3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.maxOutDeg2_ch3

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_maxDeg2_log_cbq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.eulerian_maxDeg2_log_cbq

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_pointwise_bounded_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_pointwise_bounded_defect

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.weighted_maxOutDeg2_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.weighted_maxOutDeg2_seymour

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg3_log_cbq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg3_log_cbq

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg3_average_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg3_average_seymour

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg3_ch3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg3_ch3

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_zero_u_mu_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_zero_u_mu_zero

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_secondOut_ge_one_sub_half_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_secondOut_ge_one_sub_half_out

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_dom_inWeight_avg_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_dom_inWeight_avg_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_disjoint_dom_half_a_and_uc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_disjoint_dom_half_a_and_uc2

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg_r_third_neighborhood_flood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg_r_third_neighborhood_flood

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.pinch_log_cbq_pos_all_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.pinch_log_cbq_pos_all_r

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.arc_minimal_s2_ch2_sole_witness_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.arc_minimal_s2_ch2_sole_witness_bound

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_nested_dom_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.tournament_nested_dom_separation

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg_r_min_secondOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg_r_min_secondOut

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.cyc_block_sum_of_squares_cbq_and_bad_out_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.cyc_block_sum_of_squares_cbq_and_bad_out_avg

/-- info: 'LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg4_bad_T_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.WholePieGlobalBounds.reg4_bad_T_acyclic
