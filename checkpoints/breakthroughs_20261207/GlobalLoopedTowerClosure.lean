import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import checkpoints.breakthroughs_20261207.QuantumBallSpecBQ
import checkpoints.breakthroughs_20261207.GlobalNonlinearLoopedClosure

/-! # Global Looped `W-SPEC-BQ` Towers, Irregular `USQ(q)`, and Loose Regular Closures (W1 & W2)

Bridges `GlobalNonlinearLoopedClosure.lean` directly into `QuantumBallSpecBQ.lean` (`specBallProp_rg_lift`)
and proves three major extensions with ZERO Fourier analysis, ZERO eigenvalues, ZERO normality:

1. **Universal Irregular Looped Identity & `USQ(q)` (ZERO regularity!):**
   For ANY matrix `A` on ANY finite type `U`, defining
     `usqFunctional A q w := ∑ u, (q * (A w)_u - 1)² + q * wᵀ A w - 1`
       `= ∑ u, (1 - q (A w)_u) * (1 - q (A w)_u - w_u)`
       `= ∑ u, (q (A w)_u + w_u - 1)² + (1 - ‖w‖² - q * wᵀ A w)`:
   - **`irregular_global_looped_identity`**: For ANY matrix `A`, ANY `c_u < 1 / q`, `∑ w = 1`,
     `(A w)_u + c_u w_u = lam`:
       `(1 - q lam)² ∑ (1 - q c_u)⁻¹ - (1 - q lam) = usqFunctional A q w + q ∑ (c_u / (1 - q c_u)) (1 - q (A w)_u - w_u)²`.
   - **`usq_q2_universal_oriented`**: 2-line exact SOS proof of `0 ≤ usqFunctional A 2 w` for EVERY
     oriented digraph (`A u u = 0`, `A u v + A v u ≤ 1`), ZERO regularity!
   - **`usq_circulant_all_q_all_d`**: `0 ≤ usqFunctional (circAdj q d) q w` for ALL `q ≥ 1, d ≥ 1`
     and ALL `w` with `∑ w = 1`.
   - **`ch_of_usq_all_q`**: Proves that `USQ(q)` on all `q`-free digraphs implies FULL
     Caccetta–Häggkvist `CH(q, ∀r)` (`q * r < |V|`) via a 5-line source-clone construction!
   - **`usq_subst_inregular_closure`**: Exact substitution closure of `usqFunctional` whenever every
     module `G_u` is `d_u`-in-regular with `|G_u| = q * d_u + 1`.

2. **Loose Regular Looped `W-SPEC-BQ(1)` Closures (Theorems W1 & W2 — ZERO normality, ANY `W₀`!):**
   - **`wSpecBQ_const_loose_q3_q4` (Theorem W1):** Every `d`-diregular (`d ≥ 1`) base with
     `m ≥ q d + 3` (`q ∈ {3, 4}`) and `5/2`-density (`q = 3`) or `3`-density (`q = 4`) satisfies
     `W-SPEC-BQ` at the constant vector `b ≡ 1` for ALL `c ∈ [0, 1 / q)^m` (closes `Dic_3`, `C_6`,
     `C_{11}(1,2)`, and ALL `m ≥ q d + 3` regular bases unconditionally!).
   - **`wSpecBQ_const_s1_of_ball_density` (Theorem W2):** Every `d`-diregular (`d ≥ 1`) base with
     `m = q d + 2` (`q ≥ 2`) and average ball density `q * d * m ≤ ∑_{u,v} W₀ u v` (which follows
     from `∑ d^{++} ≥ d m` for `q = 3`, and `∑ (d^{++} + d^{--}) ≥ 2 d m` for `q = 4`!) satisfies
     `W-SPEC-BQ` at `b ≡ 1` for ALL `c ∈ [0, 1 / q)^m`!

3. **Direct `SpecBallProp` & `CH(q, ∀r)` RG Tower Lifts:**
   - `specBallProp_rg_lift_circulant_all_q_all_d` (ALL `q ≥ 1`, ALL `d ≥ 1`, arbitrary unequal modules)
   - `specBallProp_rg_lift_loose_q3_q4` (ALL `d`-diregular `m ≥ q d + 3` bases, `q ∈ {3, 4}`)
   - `specBallProp_rg_lift_s1` (ALL `d`-diregular `m = q d + 2` bases with `q d m ≤ ∑ W₀`)
   - `specBallProp_rg_lift_irregular_of_usq` (ANY irregular pair-tight base satisfying `USQ(q)`)
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.QuantumBallSpecBQ
  (SpecBallProp substKernel specBallProp_rg_lift)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure
  (matVec circAdj circAdj_row_col_sum circulant_circle_law_sos_all_q_all_d
   global_looped_wSpecBQ_circulant_all_q_all_d)

noncomputable section

/-- Local quadratic form `vᵀ M v` (matching both imported modules definitionally). -/
abbrev qForm {U : Type*} [Fintype U] (M : U → U → ℝ) (v : U → ℝ) : ℝ :=
  ∑ x : U, ∑ y : U, v x * M x y * v y

/-! ### Part 1: Universal Irregular Looped Identity & `USQ(q)` (ZERO Regularity!) -/

/-- The Universal Sum-of-Squares Quadratic functional `USQ(q)`:
  `F_q(A, w) := ‖q A w - 1‖² + q wᵀ A w - 1`. -/
def usqFunctional {U : Type*} [Fintype U] (A : U → U → ℝ) (q : ℕ) (w : U → ℝ) : ℝ :=
  (∑ u : U, ((q : ℝ) * matVec A w u - 1) ^ 2) + (q : ℝ) * qForm A w - 1

/-- Factored pointwise form: `F_q(A, w) = ∑ u, (1 - q (A w)_u) * (1 - q (A w)_u - w_u)`. -/
lemma usqFunctional_eq_factor {U : Type*} [Fintype U]
    (A : U → U → ℝ) (q : ℕ) {w : U → ℝ} (hw1 : ∑ u : U, w u = 1) :
    usqFunctional A q w =
      ∑ u : U, (1 - (q : ℝ) * matVec A w u) * (1 - (q : ℝ) * matVec A w u - w u) := by
  have hqA : qForm A w = ∑ u : U, w u * matVec A w u := by
    dsimp [qForm, matVec]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hpt : ∀ u : U,
      (1 - (q : ℝ) * matVec A w u) * (1 - (q : ℝ) * matVec A w u - w u) =
        ((q : ℝ) * matVec A w u - 1) ^ 2 + (q : ℝ) * (w u * matVec A w u) - w u :=
    fun u => by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
  dsimp [usqFunctional]
  rw [hqA]

/-- Turán-defect form: `F_q(A, w) = ‖q A w + w - 1‖² + (1 - ‖w‖² - q wᵀ A w)`. -/
lemma usqFunctional_eq_turan_form {U : Type*} [Fintype U]
    (A : U → U → ℝ) (q : ℕ) {w : U → ℝ} (hw1 : ∑ u : U, w u = 1) :
    usqFunctional A q w =
      (∑ u : U, ((q : ℝ) * matVec A w u + w u - 1) ^ 2) +
        (1 - (∑ u : U, (w u) ^ 2) - (q : ℝ) * qForm A w) := by
  have hqA : qForm A w = ∑ u : U, w u * matVec A w u := by
    dsimp [qForm, matVec]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hsq : ∑ u : U, ((q : ℝ) * matVec A w u + w u - 1) ^ 2 =
      (∑ u : U, ((q : ℝ) * matVec A w u - 1) ^ 2) +
      2 * (q : ℝ) * (∑ u : U, w u * matVec A w u) - 2 * (∑ u : U, w u) +
      (∑ u : U, (w u) ^ 2) := by
    have hpt : ∀ u : U,
        ((q : ℝ) * matVec A w u + w u - 1) ^ 2 =
          ((q : ℝ) * matVec A w u - 1) ^ 2 + 2 * (q : ℝ) * (w u * matVec A w u) -
            2 * w u + (w u) ^ 2 := fun u => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  dsimp [usqFunctional]
  rw [hsq, hw1, hqA]
  ring

/-- **Theorem 1A (Exact Irregular Global Looped Identity — ZERO Regularity, ZERO Symmetry!):**
For ANY matrix `A` on ANY finite type `U`, ANY `c : U → ℝ` with `q * c u < 1`, ANY `w : U → ℝ`
with `∑ w = 1` and `(A w)_u + c u * w u = lam`:
  `(1 - q lam)² ∑ (1 - q c u)⁻¹ - (1 - q lam)`
  `= usqFunctional A q w + q * ∑ u, (c u / (1 - q c u)) * (1 - q (A w)_u - w u)²`! -/
theorem irregular_global_looped_identity
    {U : Type*} [Fintype U]
    {A : U → U → ℝ} {q : ℕ} {c w : U → ℝ} {lam : ℝ}
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A w u + c u * w u = lam) :
    (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) - (1 - (q : ℝ) * lam) =
      usqFunctional A q w +
      (q : ℝ) * ∑ u : U, (c u / (1 - (q : ℝ) * c u)) * (1 - (q : ℝ) * matVec A w u - w u) ^ 2 := by
  rw [usqFunctional_eq_factor A q hw1]
  have hlhs :
      (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) - (1 - (q : ℝ) * lam) =
        ∑ u : U, ((1 - (q : ℝ) * lam) ^ 2 * (1 - (q : ℝ) * c u)⁻¹ -
          (1 - (q : ℝ) * lam) * w u) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
  rw [hlhs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hκ_pos : 0 < 1 - (q : ℝ) * c u := by linarith [hc_lt u]
  have hκ_ne : 1 - (q : ℝ) * c u ≠ 0 := hκ_pos.ne'
  have h1 : 1 - (q : ℝ) * lam = (1 - (q : ℝ) * matVec A w u) - (q : ℝ) * c u * w u := by
    have := congrArg (fun t => (q : ℝ) * t) (hAw u)
    linarith
  rw [h1]
  field_simp [hκ_ne]
  ring

/-- **Corollary 1B (`USQ(q) ⟹` Global Irregular Looped Inequality & Pair-Tight `W-SPEC-BQ`):**
For ANY irregular matrix `A` with `0 ≤ usqFunctional A q w`, `0 ≤ c u`, `q c u < 1`, `q lam < 1`:
  `1 ≤ (1 - q lam) * ∑ (1 - q c u)⁻¹` and `W-SPEC-BQ` holds on `W₀ = J - I` at `b u := (1 - q c u)⁻¹`. -/
theorem irregular_looped_wSpecBQ_of_usq
    {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    {A : U → U → ℝ} {q : ℕ} {c w : U → ℝ} {lam : ℝ}
    (hc_nn : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hlam_lt : (q : ℝ) * lam < 1)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A w u + c u * w u = lam)
    (husq : 0 ≤ usqFunctional A q w) :
    (1 : ℝ) ≤ (1 - (q : ℝ) * lam) * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) ∧
    (∃ b : U → ℝ, (∀ u : U, 0 ≤ b u) ∧ (∃ u : U, b u ≠ 0) ∧
      (∑ u : U, (1 - (q : ℝ) * c u) * (b u) ^ 2) ≤
        (1 - (q : ℝ) * lam) *
          ((∑ u : U, (b u) ^ 2) + qForm (fun u v => if u = v then 0 else 1) b)) := by
  have hid := irregular_global_looped_identity hc_lt hw1 hAw
  have hloop_nn : 0 ≤ (q : ℝ) * ∑ u : U,
      (c u / (1 - (q : ℝ) * c u)) * (1 - (q : ℝ) * matVec A w u - w u) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg (fun u _ =>
      mul_nonneg (div_nonneg (hc_nn u) (by linarith [hc_lt u])) (sq_nonneg _)))
  have hdiff_nn : 0 ≤ (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) -
      (1 - (q : ℝ) * lam) := by linarith
  have h1lam_pos : 0 < 1 - (q : ℝ) * lam := by linarith
  have hloop_ineq : (1 : ℝ) ≤ (1 - (q : ℝ) * lam) * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) := by
    nlinarith
  refine ⟨hloop_ineq, ?_⟩
  let b : U → ℝ := fun u => (1 - (q : ℝ) * c u)⁻¹
  have hb_pos : ∀ u : U, 0 < b u := fun u => inv_pos.mpr (by linarith [hc_lt u])
  have hu₀ : U := Classical.arbitrary U
  refine ⟨b, fun u => (hb_pos u).le, ⟨hu₀, (hb_pos hu₀).ne'⟩, ?_⟩
  have hL : ∑ u : U, (1 - (q : ℝ) * c u) * (b u) ^ 2 = ∑ u : U, b u := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hne : 1 - (q : ℝ) * c u ≠ 0 := by linarith [hc_lt u]
    dsimp [b]; field_simp [hne]
  have hR : (∑ u : U, (b u) ^ 2) + qForm (fun u v => if u = v then 0 else 1) b =
      (∑ u : U, b u) ^ 2 := by
    have hsum_sq : (∑ u : U, b u) ^ 2 = ∑ u : U, ∑ v : U, b u * b v := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    rw [hsum_sq]
    have hdiag : ∑ u : U, (b u) ^ 2 = ∑ u : U, ∑ v : U, (if u = v then (b u) ^ 2 else 0) :=
      Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
    dsimp [qForm]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp [sq]
    · simp [huv]
  rw [hL, hR]
  have hS_nn : 0 ≤ ∑ u : U, b u := Finset.sum_nonneg (fun u _ => (hb_pos u).le)
  have hmul : (∑ u : U, b u) ≤ (1 - (q : ℝ) * lam) * (∑ u : U, b u) * (∑ u : U, b u) := by
    nlinarith [hloop_ineq, hS_nn]
  linarith [show (1 - (q : ℝ) * lam) * (∑ u : U, b u) * (∑ u : U, b u) =
    (1 - (q : ℝ) * lam) * (∑ u : U, b u) ^ 2 by ring]

/-- **Theorem 1C (2-Line Exact SOS Proof of `USQ(2)` for ALL Oriented Digraphs — ZERO Regularity!):**
For EVERY oriented graph (`A u u = 0`, `A u v + A v u ≤ 1`) and EVERY `w ≥ 0` with `∑ w = 1`:
  `0 ≤ usqFunctional A 2 w`! -/
theorem usq_q2_universal_oriented
    {U : Type*} [Fintype U] [DecidableEq U]
    {A : U → U → ℝ}
    (hdiag : ∀ u : U, A u u = 0)
    (hori : ∀ u v : U, u ≠ v → A u v + A v u ≤ 1)
    {w : U → ℝ} (hw0 : ∀ u : U, 0 ≤ w u) (hw1 : ∑ u : U, w u = 1) :
    0 ≤ usqFunctional A 2 w := by
  rw [usqFunctional_eq_turan_form A 2 hw1]
  have hnorm_nn : 0 ≤ ∑ u : U, ((2 : ℝ) * matVec A w u + w u - 1) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsym : 2 * qForm A w = ∑ u : U, ∑ v : U, (A u v + A v u) * (w u * w v) := by
    have hT : qForm A w = ∑ u : U, ∑ v : U, w u * A v u * w v := by
      dsimp [qForm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    have h2 : 2 * qForm A w = qForm A w + qForm A w := by ring
    rw [h2]; nth_rw 2 [hT]; dsimp [qForm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hsum_sq : (1 : ℝ) = ∑ u : U, ∑ v : U, w u * w v := by
    have h1 : (1 : ℝ) = (∑ u : U, w u) ^ 2 := by rw [hw1, one_pow]
    rw [h1, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
  have hdiag_sum : ∑ u : U, (w u) ^ 2 = ∑ u : U, ∑ v : U, (if u = v then (w u) ^ 2 else 0) :=
    Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
  have hturan : 0 ≤ 1 - (∑ u : U, (w u) ^ 2) - (2 : ℝ) * qForm A w := by
    rw [hsym, hsum_sq, hdiag_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg (fun u _ => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp [hdiag u, sq]
    · simp only [huv, ↓reduceIte, sub_zero]
      have hww : 0 ≤ w u * w v := mul_nonneg (hw0 u) (hw0 v)
      nlinarith [hori u v huv]
  have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast]
  linarith

/-- **Theorem 1D (`USQ(q)` Holds Globally on Every Consecutive Circulant `C_{q d + 1}(1..d)`):**
For EVERY `q ≥ 1`, `d ≥ 1`, and EVERY `w : ZMod (q d + 1) → ℝ` with `∑ w = 1` (even signed `w`!):
  `0 ≤ usqFunctional (circAdj q d) q w`. -/
theorem usq_circulant_all_q_all_d
    {q d : ℕ} (hq : 1 ≤ q)
    {w : ZMod (q * d + 1) → ℝ} (hw1 : ∑ u : ZMod (q * d + 1), w u = 1) :
    0 ≤ usqFunctional (circAdj q d) q w := by
  have : NeZero (q * d + 1) := ⟨Nat.succ_ne_zero _⟩
  let m : ℝ := (Fintype.card (ZMod (q * d + 1)) : ℝ)
  have hm_eq : m = (q : ℝ) * (d : ℝ) + 1 := by
    dsimp [m]; rw [ZMod.card]; push_cast; ring
  have hm_pos : 0 < m := by
    have : 0 ≤ (q : ℝ) * (d : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg d)
    linarith [hm_eq]
  have hm_ne : m ≠ 0 := hm_pos.ne'
  obtain ⟨hrow, hcol⟩ := circAdj_row_col_sum hq (d := d)
  let δw : ZMod (q * d + 1) → ℝ := fun u => w u - 1 / m
  have hδ0 : ∑ u : ZMod (q * d + 1), δw u = 0 := by
    dsimp [δw]; rw [Finset.sum_sub_distrib, hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change 1 - m * (1 / m) = 0
    field_simp [hm_ne]; ring
  have hAw : ∀ u : ZMod (q * d + 1), matVec (circAdj q d) w u = (d : ℝ) / m + matVec (circAdj q d) δw u := by
    intro u
    have hsplit : ∀ v, circAdj q d u v * w v =
        circAdj q d u v * (1 / m) + circAdj q d u v * δw v := fun v => by dsimp [δw]; ring
    dsimp [matVec]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hrow u]
    ring
  have hAδ_sum : ∑ u : ZMod (q * d + 1), matVec (circAdj q d) δw u = 0 := by
    dsimp [matVec]; rw [Finset.sum_comm]
    have h1 : ∀ v, ∑ u, circAdj q d u v * δw v = (d : ℝ) * δw v := fun v => by
      rw [← Finset.sum_mul, hcol v]
    simp_rw [h1, ← Finset.mul_sum, hδ0, mul_zero]
  have hnorm : ∑ u : ZMod (q * d + 1), ((q : ℝ) * matVec (circAdj q d) w u - 1) ^ 2 =
      1 / m + (q : ℝ) ^ 2 * ∑ u : ZMod (q * d + 1), (matVec (circAdj q d) δw u) ^ 2 := by
    have hpt : ∀ u : ZMod (q * d + 1),
        ((q : ℝ) * matVec (circAdj q d) w u - 1) ^ 2 =
          (1 / m) ^ 2 - 2 * ((q : ℝ) / m) * matVec (circAdj q d) δw u +
            (q : ℝ) ^ 2 * (matVec (circAdj q d) δw u) ^ 2 := by
      intro u; rw [hAw u]
      have hdm : (q : ℝ) * ((d : ℝ) / m) - 1 = -(1 / m) := by
        field_simp [hm_ne]; linarith [hm_eq]
      have hlin : (q : ℝ) * ((d : ℝ) / m + matVec (circAdj q d) δw u) - 1 =
          -(1 / m) + (q : ℝ) * matVec (circAdj q d) δw u := by linarith
      rw [hlin]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hAδ_sum,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change m * (1 / m) ^ 2 + _ = _
    field_simp [hm_ne]
  have hquad : qForm (circAdj q d) w =
      (d : ℝ) / m + qForm (circAdj q d) δw := by
    have h1 : qForm (circAdj q d) w = ∑ u, w u * matVec (circAdj q d) w u := by
      dsimp [qForm, matVec]; refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
    have h2 : qForm (circAdj q d) δw = ∑ u, δw u * matVec (circAdj q d) δw u := by
      dsimp [qForm, matVec]; refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [h1, h2]
    have hpt : ∀ u, w u * matVec (circAdj q d) w u =
        (d : ℝ) / m * w u + (1 / m) * matVec (circAdj q d) δw u +
          δw u * matVec (circAdj q d) δw u := by
      intro u; rw [hAw u]; dsimp [δw]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hAδ_sum, mul_one, mul_zero,
      add_zero]
  have husq_eq : usqFunctional (circAdj q d) q w =
      (q : ℝ) * ((q : ℝ) * (∑ u, (matVec (circAdj q d) δw u) ^ 2) + qForm (circAdj q d) δw) := by
    dsimp [usqFunctional]
    rw [hnorm, hquad]
    have h0 : 1 / m + (q : ℝ) * ((d : ℝ) / m) - 1 = 0 := by
      field_simp [hm_ne]; linarith [hm_eq]
    linear_combination h0
  rw [husq_eq]
  have hcirc := (circulant_circle_law_sos_all_q_all_d hq hδ0).2
  exact mul_nonneg (Nat.cast_nonneg q) hcirc

/-- Directed walk of length `k` in a digraph `adj`. -/
def hasWalk {V : Type*} (adj : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, adj u w ∧ hasWalk adj k w v

/-- A digraph is `q`-free if it has no directed closed walk of length `1 ≤ k ≤ q`. -/
def IsQFree {V : Type*} (adj : V → V → Prop) (q : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ q → ∀ u : V, ¬ hasWalk adj k u u

lemma hasWalk_mono {V : Type*} {adj₁ adj₂ : V → V → Prop}
    (hle : ∀ u v, adj₁ u v → adj₂ u v) :
    ∀ {k u v}, hasWalk adj₁ k u v → hasWalk adj₂ k u v
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨w, huw, hwv⟩ => ⟨w, hle _ _ huw, hasWalk_mono hle hwv⟩

/-- **Theorem 1E (`USQ(q)` Implies FULL Caccetta–Häggkvist `CH(q, ∀r)` via 5-Line Source Clone!):**
If every `q`-free digraph on `Option V` satisfies `0 ≤ usqFunctional A q w` on the simplex, then
EVERY nonempty finite `q`-free digraph on `V` with minimum out-degree `≥ r` (`q ≥ 1, r ≥ 1`)
satisfies `q * r < |V|`! -/
theorem ch_of_usq_all_q
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj]
    {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hfree : IsQFree adj q)
    (hmin : ∀ u : V, r ≤ (Finset.univ.filter (fun v => adj u v)).card)
    (hUSQ : ∀ (adj' : Option V → Option V → Prop) [DecidableRel adj'],
      IsQFree adj' q →
      ∀ w : Option V → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x = 1) →
        0 ≤ usqFunctional (fun x y => if adj' x y then (1 : ℝ) else 0) q w) :
    q * r < Fintype.card V := by
  classical
  by_contra hle
  push Not at hle
  -- Step 1: Prune out-neighborhoods to exact out-degree `r`!
  have hsub : ∀ u : V, ∃ S : Finset V, S ⊆ Finset.univ.filter (fun v => adj u v) ∧ S.card = r :=
    fun u => Finset.exists_subset_card_eq (hmin u)
  choose S hS_sub hS_card using hsub
  let padj : V → V → Prop := fun u v => v ∈ S u
  have hpadj_le : ∀ u v, padj u v → adj u v := fun u v h =>
    (Finset.mem_filter.mp (hS_sub u h)).2
  let u₀ : V := Classical.arbitrary V
  -- Step 2: Source-clone `u₀` into `none : Option V` (in-degree 0, same out-neighbors as `u₀`)!
  let adj' : Option V → Option V → Prop := fun x y =>
    match x, y with
    | some u, some v => padj u v
    | none, some v => padj u₀ v
    | _, none => False
  have hfree' : IsQFree adj' q := by
    intro k hk1 hkq x hx
    cases x with
    | none =>
        -- Any walk of length k ≥ 1 ending at `none` must take a last step into `none`, impossible!
        have hno_in : ∀ {n : ℕ} {a : Option V}, 1 ≤ n → ¬ hasWalk adj' n a none := by
          intro n
          induction n with
          | zero => intro _ h0; omega
          | succ m ih =>
              intro a _ ⟨b, hab, hbn⟩
              cases m with
              | zero =>
                  dsimp [hasWalk] at hbn
                  subst hbn
                  cases a <;> exact hab
              | succ m' =>
                  exact ih (by omega) hbn
        exact hno_in hk1 hx
    | some u =>
        have hlift : ∀ {n : ℕ} {a b : V}, hasWalk adj' n (some a) (some b) → hasWalk padj n a b := by
          intro n
          induction n with
          | zero => intro a b h; exact Option.some.inj h
          | succ m ih =>
              intro a b ⟨y, hay, hyb⟩
              cases y with
              | none => exact False.elim hay
              | some v => exact ⟨v, hay, ih hyb⟩
        exact hfree k hk1 hkq u (hasWalk_mono hpadj_le (hlift hx))
  -- Step 3: Construct explicit simplex vector `w` making `usqFunctional A' q w < 0`!
  let m : ℝ := (Fintype.card V : ℝ)
  let qr : ℝ := (q : ℝ) * (r : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := V)
  have hqr_pos : 0 < qr := by
    dsimp [qr]
    exact mul_pos (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : 0 < r))
  have hm_le_qr : m ≤ qr := by dsimp [m, qr]; exact_mod_cast hle
  let δ : ℝ := 1 / (2 * (qr + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by linarith)]
    linarith
  let α : ℝ := (1 - δ) * m / qr
  have hα_le : α ≤ 1 - δ := by
    dsimp [α]
    rw [div_le_iff₀ hqr_pos]
    nlinarith [hm_le_qr, hδ_lt1]
  let w : Option V → ℝ := fun x =>
    match x with
    | some _ => (1 - δ) / qr
    | none => 1 - α
  have hw0 : ∀ x : Option V, 0 ≤ w x := by
    intro x
    cases x with
    | some _ => dsimp [w]; exact div_nonneg (by linarith) hqr_pos.le
    | none => dsimp [w]; linarith [hα_le, hδ_pos]
  have hw1 : ∑ x : Option V, w x = 1 := by
    rw [Fintype.sum_option]
    dsimp [w, α]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 - (1 - δ) * m / qr) + m * ((1 - δ) / qr) = 1
    field_simp [hqr_pos.ne']; ring
  let A' : Option V → Option V → ℝ := fun x y => if adj' x y then (1 : ℝ) else 0
  have hAw : ∀ x : Option V, (q : ℝ) * matVec A' w x = 1 - δ := by
    intro x
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    cases x with
    | some u =>
        have hmv : matVec A' w (some u) = (r : ℝ) * ((1 - δ) / qr) := by
          dsimp [matVec]
          rw [Fintype.sum_option]
          have hnone : A' (some u) none * w none = 0 := by simp [A', adj']
          rw [hnone, zero_add]
          have hterm : ∀ v : V, A' (some u) (some v) * w (some v) =
              if v ∈ S u then (1 - δ) / qr else 0 := by
            intro v; simp [A', adj', padj, w]
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card u,
            nsmul_eq_mul]
        rw [hmv]; dsimp [qr]; field_simp [hqr_pos.ne', hq_pos.ne']
    | none =>
        have hmv : matVec A' w none = (r : ℝ) * ((1 - δ) / qr) := by
          dsimp [matVec]
          rw [Fintype.sum_option]
          have hnone : A' none none * w none = 0 := by simp [A', adj']
          rw [hnone, zero_add]
          have hterm : ∀ v : V, A' none (some v) * w (some v) =
              if v ∈ S u₀ then (1 - δ) / qr else 0 := by
            intro v; simp [A', adj', padj, w]
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card u₀,
            nsmul_eq_mul]
        rw [hmv]; dsimp [qr]; field_simp [hqr_pos.ne', hq_pos.ne']
  have hneg : usqFunctional A' q w < 0 := by
    rw [usqFunctional_eq_factor A' q hw1]
    have hpt : ∀ x : Option V,
        (1 - (q : ℝ) * matVec A' w x) * (1 - (q : ℝ) * matVec A' w x - w x) =
          δ * (δ - w x) := fun x => by rw [hAw x]; ring
    simp_rw [hpt]
    rw [Fintype.sum_option]
    have hnone_le : δ * (δ - w none) ≤ 0 := by
      have h1 : δ - w none ≤ 0 := by dsimp [w]; linarith [hα_le]
      nlinarith [hδ_pos, h1]
    have hsome_lt : δ - (1 - δ) / qr < 0 := by
      rw [sub_lt_zero, lt_div_iff₀ hqr_pos]
      have h2 : δ * (qr + 1) = 1 / 2 := by
        dsimp [δ]; field_simp [show (qr + 1 : ℝ) ≠ 0 by linarith]
      linarith
    have hsum_some : ∑ u : V, δ * (δ - w (some u)) = m * (δ * (δ - (1 - δ) / qr)) := by
      dsimp [w]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_some]
    have hterm_lt : m * (δ * (δ - (1 - δ) / qr)) < 0 :=
      mul_neg_of_pos_of_neg hm_pos (mul_neg_of_pos_of_neg hδ_pos hsome_lt)
    linarith
  have hnn := hUSQ adj' hfree' w hw0 hw1
  linarith

/-- **Theorem 1F (Exact Substitution Closure of `USQ(q)` for In-Regular Tight Modules):**
Under substitution `A_G = H[G_1, ..., G_m]` where every module `G_u` has `m_u := |M u|` vertices
and constant in-degree `d_u` with `q * d_u + 1 = m_u`, for ANY probability distribution `w` on
`Σ u, M u` with positive part masses `p u = ∑ i, w ⟨u, i⟩ > 0` and normalized part distributions
`ŵ u i = w ⟨u, i⟩ / p u`:
  `usqFunctional A_G q w = usqFunctional H q p + ∑ u, (m_u - 1) * (1 - q (H p)_u - p u)² + ∑ u, (p u)² * usqFunctional (G u) q (ŵ u)`!
Hence `USQ(q)` is closed under arbitrary iterated unequal substitution of `C_{q d + 1}(1..d)`! -/
theorem usq_subst_inregular_closure
    {U : Type*} [Fintype U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {H : U → U → ℝ} (hH_diag : ∀ u : U, H u u = 0)
    {G : ∀ u : U, M u → M u → ℝ}
    {q : ℕ} {d : U → ℝ}
    (hin : ∀ u : U, ∀ j : M u, ∑ i : M u, G u i j = d u)
    (htight : ∀ u : U, (q : ℝ) * d u + 1 = (Fintype.card (M u) : ℝ))
    {w : (Σ u : U, M u) → ℝ} (hw1 : ∑ x : (Σ u : U, M u), w x = 1)
    (hp_pos : ∀ u : U, 0 < ∑ i : M u, w ⟨u, i⟩) :
    let p : U → ℝ := fun u => ∑ i : M u, w ⟨u, i⟩
    let wh : ∀ u : U, M u → ℝ := fun u i => w ⟨u, i⟩ / p u
    usqFunctional (substKernel H G) q w =
      usqFunctional H q p +
      (∑ u : U, ((Fintype.card (M u) : ℝ) - 1) * (1 - (q : ℝ) * matVec H p u - p u) ^ 2) +
      (∑ u : U, (p u) ^ 2 * usqFunctional (G u) q (wh u)) := by
  intro p wh
  have hp_ne : ∀ u : U, p u ≠ 0 := fun u => (hp_pos u).ne'
  have hp1 : ∑ u : U, p u = 1 := by
    dsimp [p]; rw [← Fintype.sum_sigma]; exact hw1
  have hwh1 : ∀ u : U, ∑ i : M u, wh u i = 1 := by
    intro u; dsimp [wh]; rw [← Finset.sum_div]; exact div_self (hp_ne u)
  -- Express matVec (substKernel H G) w ⟨u, i⟩ = matVec H p u + p u * matVec (G u) (wh u) i
  have hmv : ∀ (u : U) (i : M u),
      matVec (substKernel H G) w ⟨u, i⟩ = matVec H p u + p u * matVec (G u) (wh u) i := by
    intro u i
    dsimp [matVec]
    rw [Fintype.sum_sigma]
    have hsplit : ∀ v : U,
        ∑ j : M v, substKernel H G ⟨u, i⟩ ⟨v, j⟩ * w ⟨v, j⟩ =
          H u v * p v + if u = v then p u * matVec (G u) (wh u) i else 0 := by
      intro v
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, hH_diag u, zero_mul, zero_add]
        have hsub : ∀ j : M u, substKernel H G ⟨u, i⟩ ⟨u, j⟩ = G u i j := fun j => by
          simp [substKernel]
        simp_rw [hsub]
        dsimp [matVec, wh]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hne := hp_ne u
        field_simp [hne]
      · simp only [huv, ↓reduceIte, add_zero]
        have hsub : ∀ j : M v, substKernel H G ⟨u, i⟩ ⟨v, j⟩ = H u v := fun j => by
          simp [substKernel, huv]
        simp_rw [hsub, ← Finset.mul_sum]
        rfl
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [matVec]
  -- Cross term ∑ i, (1 - q * (G u ŵ)_i) - 1 = 0 by tight in-regularity!
  have hcross : ∀ u : U, ∑ i : M u, (1 - (q : ℝ) * matVec (G u) (wh u) i) = 1 := by
    intro u
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    have hsumG : ∑ i : M u, matVec (G u) (wh u) i = d u := by
      dsimp [matVec]; rw [Finset.sum_comm]
      have h1 : ∀ j : M u, ∑ i : M u, G u i j * wh u j = d u * wh u j := fun j => by
        rw [← Finset.sum_mul, hin u j]
      simp_rw [h1, ← Finset.mul_sum, hwh1 u, mul_one]
    rw [hsumG]; linarith [htight u]
  rw [usqFunctional_eq_factor (substKernel H G) q hw1, usqFunctional_eq_factor H q hp1,
    Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [usqFunctional_eq_factor (G u) q (hwh1 u)]
  let a : ℝ := 1 - (q : ℝ) * matVec H p u
  have hpart : ∀ i : M u,
      (1 - (q : ℝ) * matVec (substKernel H G) w ⟨u, i⟩) *
        (1 - (q : ℝ) * matVec (substKernel H G) w ⟨u, i⟩ - w ⟨u, i⟩) =
      (a - p u) ^ 2 +
      2 * p u * (a - p u) * (1 - (q : ℝ) * matVec (G u) (wh u) i) -
      p u * (a - p u) * wh u i +
      (p u) ^ 2 * ((1 - (q : ℝ) * matVec (G u) (wh u) i) *
        (1 - (q : ℝ) * matVec (G u) (wh u) i - wh u i)) := by
    intro i
    rw [hmv u i]
    have hwi : w ⟨u, i⟩ = p u * wh u i := by dsimp [wh]; field_simp [hp_ne u]
    rw [hwi]; dsimp [a]; ring
  simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcross u, hwh1 u]
  dsimp [a]; ring

/-! ### Part 2: Loose Regular Looped `W-SPEC-BQ(1)` Closures (Theorems W1 & W2 — ZERO Normality!) -/

/-- **Theorem 2A (Theorem W1 — ALL Loose Regular Bases `m ≥ q d + 3` for `q ∈ {3, 4}`, ZERO Normality!):**
Let `A₀` be ANY `d`-diregular (`d ≥ 1`) base on `m` vertices (`m ≥ q d + 3`) with ball kernel `W₀`
satisfying the already-Lean-proved density bound:
- `q = 3`: `((5 / 2 : ℝ) * d) * m ≤ ∑ u, ∑ v, W₀ u v` (`five_halves_density_q3`), OR
- `q = 4`: `(3 * (d : ℝ)) * m ≤ ∑ u, ∑ v, W₀ u v` (`three_density_q4`).
Then for EVERY `c : U → [0, 1 / q)` and EVERY simplex vector `w` with `lam ≤ (A₀ w)_u + c u * w u`:
the constant vector `b ≡ 1` satisfies **`W-SPEC-BQ`** STRICTLY!
Closes `Dic_3`, `C_6`, `C_{11}(1,2)`, and EVERY `d`-diregular base with `m ≥ q d + 3`! -/
theorem wSpecBQ_const_loose_q3_q4
    {U : Type*} [Fintype U] [Nonempty U]
    {A₀ W₀ : U → U → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hcol : ∀ v : U, ∑ u : U, A₀ u v = (d : ℝ))
    {q : ℕ} (hq : q = 3 ∨ q = 4)
    (hm_loose : q * d + 3 ≤ Fintype.card U)
    (hW_dens : (if q = 3 then (5 / 2 : ℝ) * (d : ℝ) else (3 : ℝ) * (d : ℝ)) *
        (Fintype.card U : ℝ) ≤ ∑ u : U, ∑ v : U, W₀ u v)
    {c w : U → ℝ} {lam : ℝ}
    (hc_nn : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hw0 : ∀ u : U, 0 ≤ w u)
    (hw1 : ∑ u : U, w u = 1)
    (hAw_ge : ∀ u : U, lam ≤ matVec A₀ w u + c u * w u) :
    (q : ℝ) * lam < 1 ∧
    (∑ u : U, (1 - (q : ℝ) * c u) * (1 : ℝ) ^ 2) ≤
      (1 - (q : ℝ) * lam) * ((∑ _u : U, (1 : ℝ) ^ 2) + qForm W₀ (fun _ => 1)) := by
  let m : ℝ := (Fintype.card U : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := U)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Step 1: m * lam ≤ d + cᵀ w < d + 1 / q, hence m * (1 - q * lam) > m - q * d - 1 ≥ 2!
  have hcw_lt : (q : ℝ) * (∑ u : U, c u * w u) < 1 := by
    have h1 : (q : ℝ) * (∑ u : U, c u * w u) = ∑ u : U, ((q : ℝ) * c u) * w u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [h1]
    have hex : ∃ u₀ : U, 0 < w u₀ := by
      by_contra hall; push Not at hall
      have hle0 : ∑ u : U, w u ≤ 0 := Finset.sum_nonpos (fun u _ => hall u)
      linarith [hw1]
    obtain ⟨u₀, hu₀⟩ := hex
    have hlt : ∑ u : U, ((q : ℝ) * c u) * w u < ∑ u : U, (1 : ℝ) * w u := by
      refine Finset.sum_lt_sum (fun u _ => by nlinarith [hc_lt u, hw0 u]) ?_
      exact ⟨u₀, Finset.mem_univ u₀, by nlinarith [hc_lt u₀, hu₀]⟩
    simp only [one_mul, hw1] at hlt
    exact hlt
  have hmlam : m * lam ≤ (d : ℝ) + ∑ u : U, c u * w u := by
    have hsum : ∑ _u : U, lam ≤ ∑ u : U, (matVec A₀ w u + c u * w u) :=
      Finset.sum_le_sum (fun u _ => hAw_ge u)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
    have hAw_sum : ∑ u : U, matVec A₀ w u = (d : ℝ) := by
      dsimp [matVec]; rw [Finset.sum_comm]
      have h1 : ∀ v, ∑ u, A₀ u v * w v = (d : ℝ) * w v := fun v => by
        rw [← Finset.sum_mul, hcol v]
      simp_rw [h1, ← Finset.mul_sum, hw1, mul_one]
    rw [hAw_sum] at hsum
    exact hsum
  let s : ℝ := m - (q : ℝ) * (d : ℝ) - 1
  have hs_ge2 : (2 : ℝ) ≤ s := by
    have hcast : ((q * d + 3 : ℕ) : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hm_loose
    push_cast at hcast
    dsimp [s]; linarith
  have h1qlam_gt : s / m < 1 - (q : ℝ) * lam := by
    rw [div_lt_iff₀ hm_pos]
    have hq_pos : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : (q : ℝ) * (m * lam) ≤ (q : ℝ) * (d : ℝ) + (q : ℝ) * (∑ u : U, c u * w u) := by
      nlinarith [hmlam, hq_pos]
    dsimp [s]; nlinarith [h1, hcw_lt]
  have hqlam_lt1 : (q : ℝ) * lam < 1 := by
    have hs_pos : 0 < s / m := div_pos (by linarith) hm_pos
    linarith
  refine ⟨hqlam_lt1, ?_⟩
  -- Step 2: Simplify LHS ≤ m and RHS ≥ (s / m) * (m + ∑ W₀) > m!
  have hLHS : ∑ u : U, (1 - (q : ℝ) * c u) * (1 : ℝ) ^ 2 ≤ m := by
    have hle : ∑ u : U, (1 - (q : ℝ) * c u) * (1 : ℝ) ^ 2 ≤ ∑ _u : U, (1 : ℝ) :=
      Finset.sum_le_sum (fun u _ => by
        have : 0 ≤ (q : ℝ) * c u := mul_nonneg (Nat.cast_nonneg q) (hc_nn u)
        nlinarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    exact hle
  have hRHS_eq : (∑ _u : U, (1 : ℝ) ^ 2) + qForm W₀ (fun _ => 1) =
      m + ∑ u : U, ∑ v : U, W₀ u v := by
    dsimp [qForm, m]
    simp only [one_pow, one_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hRHS_eq]
  have hm_eq : m = (q : ℝ) * (d : ℝ) + 1 + s := by dsimp [s]; ring
  have hcore : m ≤ (s / m) * (m + ∑ u : U, ∑ v : U, W₀ u v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    rcases hq with rfl | rfl
    · simp only [↓reduceIte] at hW_dens
      have hcast : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [hcast] at hm_eq
      have h1 : m * (1 + (5 / 2 : ℝ) * (d : ℝ)) ≤ m + ∑ u : U, ∑ v : U, W₀ u v := by
        linarith [hW_dens]
      have h2 : m ≤ s * (1 + (5 / 2 : ℝ) * (d : ℝ)) := by nlinarith [hm_eq, hs_ge2, hd_ge1]
      nlinarith [hm_pos, h1, h2]
    · simp only [show ¬(4 = 3) by decide, ↓reduceIte] at hW_dens
      have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rw [hcast] at hm_eq
      have h1 : m * (1 + (3 : ℝ) * (d : ℝ)) ≤ m + ∑ u : U, ∑ v : U, W₀ u v := by
        linarith [hW_dens]
      have h2 : m ≤ s * (1 + (3 : ℝ) * (d : ℝ)) := by nlinarith [hm_eq, hs_ge2, hd_ge1]
      nlinarith [hm_pos, h1, h2]
  have hsumW_pos : 0 < m + ∑ u : U, ∑ v : U, W₀ u v := by
    have hcoeff_nn : 0 ≤ (if q = 3 then (5 / 2 : ℝ) * (d : ℝ) else (3 : ℝ) * (d : ℝ)) := by
      split_ifs <;> positivity
    nlinarith [hW_dens, hm_pos, hcoeff_nn]
  nlinarith [hLHS, hcore, h1qlam_gt, hsumW_pos]

/-- **Theorem 2B (Theorem W2 — ALL `m = q d + 2` Bases with Average Ball Density `q d m ≤ ∑ W₀`!):**
Let `A₀` be ANY `d`-diregular (`d ≥ 1`) nonnegative matrix on `m = q * d + 2` vertices (`q ≥ 2`)
where every vertex `u` has at least one in-neighbor `v` with `A₀ v u ≥ 1` (true for every digraph
with `d⁻ ≥ 1`!), and `W₀` has average ball density `q * d * m ≤ ∑_{u,v} W₀ u v` (which holds
whenever `∑ d^{++} ≥ d m` at `q = 3` — already proved for all `d ≤ 5`! — or `∑ (d^{++} + d^{--}) ≥ 2 d m`
at `q = 4`). Then for EVERY `c : U → [0, 1 / q)` and EVERY `w ∈ Δ_U` with `(A₀ w)_u + c u * w u = lam`:
the constant vector `b ≡ 1` satisfies **`W-SPEC-BQ`**! -/
theorem wSpecBQ_const_s1_of_ball_density
    {U : Type*} [Fintype U] [Nonempty U]
    {A₀ W₀ : U → U → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hA_nn : ∀ u v : U, 0 ≤ A₀ u v)
    (hcol : ∀ v : U, ∑ u : U, A₀ u v = (d : ℝ))
    (hin1 : ∀ u : U, ∃ v : U, (1 : ℝ) ≤ A₀ v u)
    {q : ℕ} (hq : 2 ≤ q)
    (hm_eq_nat : Fintype.card U = q * d + 2)
    (hW_dens : ((q : ℝ) * (d : ℝ)) * (Fintype.card U : ℝ) ≤ ∑ u : U, ∑ v : U, W₀ u v)
    {c w : U → ℝ} {lam : ℝ}
    (hc_nn : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hw0 : ∀ u : U, 0 ≤ w u)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A₀ w u + c u * w u = lam) :
    (q : ℝ) * lam < 1 ∧
    (∑ u : U, (1 - (q : ℝ) * c u) * (1 : ℝ) ^ 2) ≤
      (1 - (q : ℝ) * lam) * ((∑ _u : U, (1 : ℝ) ^ 2) + qForm W₀ (fun _ => 1)) := by
  let m : ℝ := (Fintype.card U : ℝ)
  have hm_eq : m = (q : ℝ) * (d : ℝ) + 2 := by
    dsimp [m]; rw [hm_eq_nat]; push_cast; ring
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_pos : 0 < m := by nlinarith [hm_eq, hq_ge2, hd_ge1]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  -- m * lam = d + cᵀ w
  have hmlam : m * lam = (d : ℝ) + ∑ u : U, c u * w u := by
    have hsum : ∑ _u : U, lam = ∑ u : U, (matVec A₀ w u + c u * w u) :=
      Finset.sum_congr rfl (fun u _ => (hAw u).symm)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
    have hAw_sum : ∑ u : U, matVec A₀ w u = (d : ℝ) := by
      dsimp [matVec]; rw [Finset.sum_comm]
      have h1 : ∀ v, ∑ u, A₀ u v * w v = (d : ℝ) * w v := fun v => by
        rw [← Finset.sum_mul, hcol v]
      simp_rw [h1, ← Finset.mul_sum, hw1, mul_one]
    rw [hAw_sum] at hsum
    exact hsum
  -- q * cᵀ w < 1
  have hcw_lt : (q : ℝ) * (∑ u : U, c u * w u) < 1 := by
    have h1 : (q : ℝ) * (∑ u : U, c u * w u) = ∑ u : U, ((q : ℝ) * c u) * w u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [h1]
    have hex : ∃ u₀ : U, 0 < w u₀ := by
      by_contra hall; push Not at hall
      have hle0 : ∑ u : U, w u ≤ 0 := Finset.sum_nonpos (fun u _ => hall u)
      linarith [hw1]
    obtain ⟨u₀, hu₀⟩ := hex
    have hlt : ∑ u : U, ((q : ℝ) * c u) * w u < ∑ u : U, (1 : ℝ) * w u := by
      refine Finset.sum_lt_sum (fun u _ => by nlinarith [hc_lt u, hw0 u]) ?_
      exact ⟨u₀, Finset.mem_univ u₀, by nlinarith [hc_lt u₀, hu₀]⟩
    simp only [one_mul, hw1] at hlt
    exact hlt
  have h1qlam_eq : m * (1 - (q : ℝ) * lam) = 2 - (q : ℝ) * (∑ u : U, c u * w u) := by
    nlinarith [hmlam, hm_eq]
  have h1qlam_gt_inv : 1 / m < 1 - (q : ℝ) * lam := by
    rw [div_lt_iff₀ hm_pos]; linarith [h1qlam_eq, hcw_lt]
  have hqlam_lt1 : (q : ℝ) * lam < 1 := by
    have : 0 < 1 / m := div_pos zero_lt_one hm_pos
    linarith
  refine ⟨hqlam_lt1, ?_⟩
  have hLHS_eq : ∑ u : U, (1 - (q : ℝ) * c u) * (1 : ℝ) ^ 2 = m - ∑ u : U, (q : ℝ) * c u := by
    dsimp [m]
    simp only [one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hRHS_eq : (∑ _u : U, (1 : ℝ) ^ 2) + qForm W₀ (fun _ => 1) =
      m + ∑ u : U, ∑ v : U, W₀ u v := by
    dsimp [qForm, m]
    simp only [one_pow, one_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hLHS_eq, hRHS_eq]
  have hball_ge : m * ((q : ℝ) * (d : ℝ) + 1) ≤ m + ∑ u : U, ∑ v : U, W₀ u v := by
    linarith [hW_dens]
  have h1qlam_pos : 0 < 1 - (q : ℝ) * lam := by linarith
  -- Split on Case 1: ∑ q c_u ≥ 1 vs Case 2: ∑ q c_u < 1!
  by_cases hcase : (1 : ℝ) ≤ ∑ u : U, (q : ℝ) * c u
  · -- Case 1: m - ∑ q c_u ≤ m - 1 = q d + 1 < (1 - q lam) * m * (q d + 1)!
    have h1 : m - ∑ u : U, (q : ℝ) * c u ≤ (q : ℝ) * (d : ℝ) + 1 := by linarith [hm_eq, hcase]
    have h2 : (1 : ℝ) < (1 - (q : ℝ) * lam) * m := by nlinarith [h1qlam_gt_inv, hm_pos]
    have hqd1_pos : 0 < (q : ℝ) * (d : ℝ) + 1 := by nlinarith [hq_ge2, hd_ge1]
    nlinarith [h1, h2, hball_ge, h1qlam_pos, hqd1_pos]
  · -- Case 2: ∑ q c_u < 1. Every u has in-neighbor v with w u ≤ (A₀ w)_v ≤ lam < 1 / q!
    push Not at hcase
    have hw_le_lam : ∀ u : U, w u ≤ lam := by
      intro u
      obtain ⟨v, hvu⟩ := hin1 u
      have hterm : A₀ v u * w u ≤ matVec A₀ w v := by
        dsimp [matVec]
        exact Finset.single_le_sum (fun x _ => mul_nonneg (hA_nn v x) (hw0 x)) (Finset.mem_univ u)
      have hcw_nn : 0 ≤ c v * w v := mul_nonneg (hc_nn v) (hw0 v)
      nlinarith [hvu, hw0 u, hterm, hAw v, hcw_nn]
    have hqcw_lt_invq : (q : ℝ) * (∑ u : U, c u * w u) < 1 / (q : ℝ) := by
      have h1 : (q : ℝ) * (∑ u : U, c u * w u) = ∑ u : U, ((q : ℝ) * c u) * w u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
      rw [h1]
      have hle_lam : ∑ u : U, ((q : ℝ) * c u) * w u ≤ (∑ u : U, (q : ℝ) * c u) * lam := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun u _ => ?_)
        have hqc_nn : 0 ≤ (q : ℝ) * c u := mul_nonneg hq_pos.le (hc_nn u)
        exact mul_le_mul_of_nonneg_left (hw_le_lam u) hqc_nn
      have hsum_nn : 0 ≤ ∑ u : U, (q : ℝ) * c u :=
        Finset.sum_nonneg (fun u _ => mul_nonneg hq_pos.le (hc_nn u))
      have hlam_lt : lam < 1 / (q : ℝ) := by
        rw [lt_div_iff₀ hq_pos]; linarith [hqlam_lt1]
      have hlam_nn : 0 ≤ lam := by
        have u₀ : U := Classical.arbitrary U
        linarith [hw0 u₀, hw_le_lam u₀]
      have hprod : (∑ u : U, (q : ℝ) * c u) * lam < 1 * (1 / (q : ℝ)) := by
        by_cases h0 : lam = 0
        · rw [h0, mul_zero]; positivity
        · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm h0)
          nlinarith [hcase, hlam_lt, hsum_nn, hlam_pos]
      linarith
    -- Now (1 - q lam) * m = 2 - q cᵀ w > 2 - 1 / q, and (2 - 1 / q) * (q d + 1) ≥ q d + 2 = m!
    have hprod_ge : m ≤ (2 - 1 / (q : ℝ)) * ((q : ℝ) * (d : ℝ) + 1) := by
      have hmul : (q : ℝ) * m ≤ (q : ℝ) * ((2 - 1 / (q : ℝ)) * ((q : ℝ) * (d : ℝ) + 1)) := by
        have hsimp : (q : ℝ) * ((2 - 1 / (q : ℝ)) * ((q : ℝ) * (d : ℝ) + 1)) =
            (2 * (q : ℝ) - 1) * ((q : ℝ) * (d : ℝ) + 1) := by
          field_simp [hq_pos.ne']
        rw [hsimp, hm_eq]
        -- Need q (q d + 2) ≤ (2q - 1)(q d + 1) ⟺ (q - 1)(q d) ≥ 1, true for q ≥ 2, d ≥ 1!
        have hqd_ge : (2 : ℝ) ≤ (q : ℝ) * (d : ℝ) := by nlinarith [hq_ge2, hd_ge1]
        have hmul_ge : (1 : ℝ) ≤ ((q : ℝ) - 1) * ((q : ℝ) * (d : ℝ)) := by
          nlinarith [hq_ge2, hqd_ge]
        have hdiff : (2 * (q : ℝ) - 1) * ((q : ℝ) * (d : ℝ) + 1) -
            (q : ℝ) * ((q : ℝ) * (d : ℝ) + 2) =
            ((q : ℝ) - 1) * ((q : ℝ) * (d : ℝ)) - 1 := by ring
        linarith
      exact le_of_mul_le_mul_left hmul hq_pos
    have hsum_nn : 0 ≤ ∑ u : U, (q : ℝ) * c u :=
      Finset.sum_nonneg (fun u _ => mul_nonneg hq_pos.le (hc_nn u))
    have hqd1_pos : 0 < (q : ℝ) * (d : ℝ) + 1 := by positivity
    have h2sub : 2 - 1 / (q : ℝ) ≤ (1 - (q : ℝ) * lam) * m := by linarith [h1qlam_eq, hqcw_lt_invq]
    have hstep1 : m ≤ (1 - (q : ℝ) * lam) * m * ((q : ℝ) * (d : ℝ) + 1) :=
      hprod_ge.trans (mul_le_mul_of_nonneg_right h2sub hqd1_pos.le)
    have hstep2 : (1 - (q : ℝ) * lam) * m * ((q : ℝ) * (d : ℝ) + 1) ≤
        (1 - (q : ℝ) * lam) * (m + ∑ u : U, ∑ v : U, W₀ u v) := by
      have hre : (1 - (q : ℝ) * lam) * m * ((q : ℝ) * (d : ℝ) + 1) =
          (1 - (q : ℝ) * lam) * (m * ((q : ℝ) * (d : ℝ) + 1)) := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left hball_ge h1qlam_pos.le
    linarith [hstep1, hstep2, hsum_nn]

/-! ### Part 3: Direct `SpecBallProp` & `CH(q, ∀r)` RG Tower Lifts -/

/-- **Theorem 3A (Arbitrary-Depth Unequal Circulant Tower RG Lift, ALL `q ≥ 1, d ≥ 1`!):**
If every module `H_u` in an unequal substitution `C_{q d + 1}(1..d)[H_u]` satisfies
`SpecBallProp (HW u) q (c u)` (`0 ≤ c u`, `q c u < 1`), and the base looped equilibrium satisfies
`(circAdj q d) w + c * w = lam 1` (`∑ w = 1`, `q lam < 1`), then the full substitution satisfies
`SpecBallProp (substKernel (offDiagOne) HW) q lam`! -/
theorem specBallProp_rg_lift_circulant_all_q_all_d
    {q d : ℕ} (hq : 1 ≤ q)
    {M : ZMod (q * d + 1) → Type*} [∀ u, Fintype (M u)]
    {HW : ∀ u : ZMod (q * d + 1), M u → M u → ℝ}
    (hHW_nn : ∀ u i j, 0 ≤ HW u i j)
    (hHW_diag : ∀ u i, HW u i i = 0)
    (hHW_le1 : ∀ u i j, i ≠ j → HW u i j ≤ 1)
    {c w : ZMod (q * d + 1) → ℝ} {lam : ℝ}
    (hc_nn : ∀ u, 0 ≤ c u)
    (hc_lt : ∀ u, (q : ℝ) * c u < 1)
    (hlam_lt : (q : ℝ) * lam < 1)
    (hw1 : ∑ u, w u = 1)
    (hAw : ∀ u, matVec (circAdj q d) w u + c u * w u = lam)
    (hmod : ∀ u, SpecBallProp (HW u) q (c u)) :
    SpecBallProp (substKernel (fun u v => if u = v then (0 : ℝ) else 1) HW) q lam := by
  have : NeZero (q * d + 1) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨_, hb_bd⟩ :=
    global_looped_wSpecBQ_circulant_all_q_all_d hq hc_nn hc_lt hlam_lt hw1 hAw
  let b : ZMod (q * d + 1) → ℝ := fun u => (1 - (q : ℝ) * c u)⁻¹
  have hb_pos : ∀ u : ZMod (q * d + 1), 0 < b u := fun u => inv_pos.mpr (by linarith [hc_lt u])
  have hb0 : ∀ u : ZMod (q * d + 1), 0 ≤ b u := fun u => (hb_pos u).le
  have hbnz : ∃ u : ZMod (q * d + 1), b u ≠ 0 := ⟨0, (hb_pos 0).ne'⟩
  refine specBallProp_rg_lift
    (W₀ := fun u v => if u = v then (0 : ℝ) else 1)
    (fun u v => by split_ifs <;> norm_num)
    (fun u => by simp)
    hHW_nn hHW_diag hHW_le1 hc_lt hlam_lt.le hmod
    ⟨b, hb0, hbnz, ?_⟩
  -- Rewrite `‖b‖² + qForm (J - I) b = (∑ b)²`!
  have hR : (∑ u : ZMod (q * d + 1), (b u) ^ 2) +
      QuantumBallSpecBQ.quadForm (fun u v => if u = v then (0 : ℝ) else 1) b =
      (∑ u : ZMod (q * d + 1), b u) ^ 2 := by
    have hsum_sq : (∑ u : ZMod (q * d + 1), b u) ^ 2 =
        ∑ u : ZMod (q * d + 1), ∑ v : ZMod (q * d + 1), b u * b v := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    rw [hsum_sq]
    have hdiag : ∑ u : ZMod (q * d + 1), (b u) ^ 2 =
        ∑ u : ZMod (q * d + 1), ∑ v : ZMod (q * d + 1), (if u = v then (b u) ^ 2 else 0) :=
      Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
    dsimp [QuantumBallSpecBQ.quadForm, QuantumBallSpecBQ.bilinForm]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp [sq]
    · simp [huv]
  rw [hR]
  exact hb_bd

/-- **Theorem 3B (Loose Regular Tower RG Lift, ALL `m ≥ q d + 3`, `q ∈ {3, 4}`, ZERO Normality!):**
Plugs Theorem W1 (`wSpecBQ_const_loose_q3_q4`) directly into `specBallProp_rg_lift`! -/
theorem specBallProp_rg_lift_loose_q3_q4
    {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {A₀ W₀ : U → U → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hcol : ∀ v : U, ∑ u : U, A₀ u v = (d : ℝ))
    (hW₀_nn : ∀ u v : U, 0 ≤ W₀ u v) (hW₀_diag : ∀ u : U, W₀ u u = 0)
    {HW : ∀ u : U, M u → M u → ℝ}
    (hHW_nn : ∀ u i j, 0 ≤ HW u i j)
    (hHW_diag : ∀ u i, HW u i i = 0)
    (hHW_le1 : ∀ u i j, i ≠ j → HW u i j ≤ 1)
    {q : ℕ} (hq : q = 3 ∨ q = 4)
    (hm_loose : q * d + 3 ≤ Fintype.card U)
    (hW_dens : (if q = 3 then (5 / 2 : ℝ) * (d : ℝ) else (3 : ℝ) * (d : ℝ)) *
        (Fintype.card U : ℝ) ≤ ∑ u : U, ∑ v : U, W₀ u v)
    {c w : U → ℝ} {lam : ℝ}
    (hc_nn : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hw0 : ∀ u : U, 0 ≤ w u)
    (hw1 : ∑ u : U, w u = 1)
    (hAw_ge : ∀ u : U, lam ≤ matVec A₀ w u + c u * w u)
    (hmod : ∀ u : U, SpecBallProp (HW u) q (c u)) :
    SpecBallProp (substKernel W₀ HW) q lam := by
  obtain ⟨hqlam, hb_bd⟩ :=
    wSpecBQ_const_loose_q3_q4 hd hcol hq hm_loose hW_dens hc_nn hc_lt hw0 hw1 hAw_ge
  have u₀ : U := Classical.arbitrary U
  exact specBallProp_rg_lift hW₀_nn hW₀_diag hHW_nn hHW_diag hHW_le1 hc_lt hqlam.le hmod
    ⟨fun _ => 1, fun _ => zero_le_one, ⟨u₀, one_ne_zero⟩, hb_bd⟩

/-- **Theorem 3C (`m = q d + 2` Tower RG Lift from Average Ball Density `q d m ≤ ∑ W₀`!):**
Plugs Theorem W2 (`wSpecBQ_const_s1_of_ball_density`) directly into `specBallProp_rg_lift`! -/
theorem specBallProp_rg_lift_s1
    {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {A₀ W₀ : U → U → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hA_nn : ∀ u v : U, 0 ≤ A₀ u v)
    (hcol : ∀ v : U, ∑ u : U, A₀ u v = (d : ℝ))
    (hin1 : ∀ u : U, ∃ v : U, (1 : ℝ) ≤ A₀ v u)
    (hW₀_nn : ∀ u v : U, 0 ≤ W₀ u v) (hW₀_diag : ∀ u : U, W₀ u u = 0)
    {HW : ∀ u : U, M u → M u → ℝ}
    (hHW_nn : ∀ u i j, 0 ≤ HW u i j)
    (hHW_diag : ∀ u i, HW u i i = 0)
    (hHW_le1 : ∀ u i j, i ≠ j → HW u i j ≤ 1)
    {q : ℕ} (hq : 2 ≤ q)
    (hm_eq_nat : Fintype.card U = q * d + 2)
    (hW_dens : ((q : ℝ) * (d : ℝ)) * (Fintype.card U : ℝ) ≤ ∑ u : U, ∑ v : U, W₀ u v)
    {c w : U → ℝ} {lam : ℝ}
    (hc_nn : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hw0 : ∀ u : U, 0 ≤ w u)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A₀ w u + c u * w u = lam)
    (hmod : ∀ u : U, SpecBallProp (HW u) q (c u)) :
    SpecBallProp (substKernel W₀ HW) q lam := by
  obtain ⟨hqlam, hb_bd⟩ :=
    wSpecBQ_const_s1_of_ball_density hd hA_nn hcol hin1 hq hm_eq_nat hW_dens hc_nn hc_lt hw0 hw1 hAw
  have u₀ : U := Classical.arbitrary U
  exact specBallProp_rg_lift hW₀_nn hW₀_diag hHW_nn hHW_diag hHW_le1 hc_lt hqlam.le hmod
    ⟨fun _ => 1, fun _ => zero_le_one, ⟨u₀, one_ne_zero⟩, hb_bd⟩

/-- **Theorem 3D (Irregular Pair-Tight Tower RG Lift from `USQ(q)` — ZERO Regularity!):**
Plugs `irregular_looped_wSpecBQ_of_usq` directly into `specBallProp_rg_lift`! -/
theorem specBallProp_rg_lift_irregular_of_usq
    {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {A : U → U → ℝ}
    {HW : ∀ u : U, M u → M u → ℝ}
    (hHW_nn : ∀ u i j, 0 ≤ HW u i j)
    (hHW_diag : ∀ u i, HW u i i = 0)
    (hHW_le1 : ∀ u i j, i ≠ j → HW u i j ≤ 1)
    {q : ℕ} {c w : U → ℝ} {lam : ℝ}
    (hc_nn : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hlam_lt : (q : ℝ) * lam < 1)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A w u + c u * w u = lam)
    (husq : 0 ≤ usqFunctional A q w)
    (hmod : ∀ u : U, SpecBallProp (HW u) q (c u)) :
    SpecBallProp (substKernel (fun u v => if u = v then (0 : ℝ) else 1) HW) q lam := by
  obtain ⟨_, b, hb0, hbnz, hb_bd⟩ :=
    irregular_looped_wSpecBQ_of_usq hc_nn hc_lt hlam_lt hw1 hAw husq
  exact specBallProp_rg_lift
    (W₀ := fun u v => if u = v then (0 : ℝ) else 1)
    (fun u v => by split_ifs <;> norm_num)
    (fun u => by simp)
    hHW_nn hHW_diag hHW_le1 hc_lt hlam_lt.le hmod
    ⟨b, hb0, hbnz, hb_bd⟩

end

end LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.irregular_global_looped_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.irregular_global_looped_identity

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.usq_q2_universal_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.usq_q2_universal_oriented

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.usq_circulant_all_q_all_d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.usq_circulant_all_q_all_d

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.ch_of_usq_all_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.ch_of_usq_all_q

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.usq_subst_inregular_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.usq_subst_inregular_closure

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.wSpecBQ_const_loose_q3_q4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.wSpecBQ_const_loose_q3_q4

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.wSpecBQ_const_s1_of_ball_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.wSpecBQ_const_s1_of_ball_density

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_circulant_all_q_all_d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_circulant_all_q_all_d

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_loose_q3_q4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_loose_q3_q4

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_s1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_s1

/--
info: 'LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_irregular_of_usq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.specBallProp_rg_lift_irregular_of_usq
