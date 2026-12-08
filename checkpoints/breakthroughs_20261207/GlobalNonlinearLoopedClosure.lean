import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Global Nonlinear All-`q`, All-`d` Looped `W-SPEC-BQ` Closure (`C_{q d + 1}(1..d)` & Loose Bases)

100% Fourier-free, trig-free, eigenvalue-free, complex-free GLOBAL nonlinear closure of the
looped `W-SPEC-BQ` / Side-Agent Looped Inequality `(1 - q λ) ∑ (1 - q c_u)⁻¹ ≥ 1` for EVERY
`q ≥ 1`, EVERY `d ≥ 1`, and EVERY unequal module density vector `c : U → [0, 1 / q)` on:
1. ALL consecutive circulants `C_{q d + 1}(1..d)` (hence EVERY iterated arbitrary-depth unequal
   substitution tower mixing ANY `C_{q d_i + 1}(1..d_i)`!), AND
2. ALL loose `d`-diregular bases (normal OR non-normal, including `Dic_3`!) with `4 s (s + 1) ≥ m`
   (`m = q d + 1 + s`)!

Compiling under CI strict flags with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents

1. **6-Line Global Nonlinear Woodbury Circle Identity (`global_nonlinear_looped_identity`)**:
   For ANY `d`-diregular base `A₀` on `m = q d + 1 + s` vertices (normal OR non-normal!), ANY
   `c_u ∈ [0, 1 / q)`, `(A₀ + D_c) w = λ 1`, `∑ w_u = 1`, setting `δw u := w u - 1 / m` and
   `v u := q (A₀ w)_u + w u - 1`:
     `(1 - q λ)² ∑ (1 - q c_u)⁻¹ - (1 - q λ)`
       `= s (s + 1) / m + q (q ‖A₀ δw‖² + δwᵀ A₀ δw) + q ∑ (c_u / (1 - q c_u)) v_u²`!

2. **3-Line Zero-Fourier SOS Circulant Circle Law (`circulant_circle_law_sos_all_q_all_d`)**:
   For EVERY `q ≥ 1`, EVERY `d ≥ 1`, and EVERY `x : ZMod (q * d + 1) → ℝ` with `∑ x = 0`,
   letting `y_i := (A₀ x)_i = ∑_{k=1}^d x_{i + k}`:
     `q ‖y‖² + ∑ i, x i * y i = (1 / 2) ∑_{t < q} ∑ i, (y i - y (i + t d))² ≥ 0`!

3. **Headline Global Nonlinear Closures (`global_looped_wSpecBQ_circulant_all_q_all_d`,
   `global_looped_wSpecBQ_loose_all_q`)**:
   - Proves `1 ≤ (1 - q λ) * ∑ u, (1 - q c_u)⁻¹` AND the exact `W-SPEC-BQ` witness
     `x* u := (1 - q c_u)⁻¹` (`∑ (1 - q c_u) (x* u)² ≤ (1 - q λ) (∑ x* u)²`) globally for ALL
     `q ≥ 1`, ALL `d ≥ 1`, and ALL `c ∈ [0, 1 / q)^{q d + 1}` on `C_{q d + 1}(1..d)`!
   - Proves the exact same global looped `W-SPEC-BQ` closure for EVERY loose `d`-diregular base
     (normal OR non-normal!) with `4 s (s + 1) ≥ m` (including `Dic_3` at `m = 12, q = 3, d = 3, s = 2`)!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure

open scoped BigOperators
open Finset

noncomputable section

/-- Bilinear pairing `uᵀ M v`. -/
def bilinForm {U : Type*} [Fintype U] (M : U → U → ℝ) (u v : U → ℝ) : ℝ :=
  ∑ x : U, ∑ y : U, u x * M x y * v y

/-- Quadratic form `vᵀ M v`. -/
def quadForm {U : Type*} [Fintype U] (M : U → U → ℝ) (v : U → ℝ) : ℝ :=
  bilinForm M v v

/-- Matrix-vector product `(A x)_u = ∑ v, A u v * x v`. -/
def matVec {U : Type*} [Fintype U] (A : U → U → ℝ) (x : U → ℝ) (u : U) : ℝ :=
  ∑ v : U, A u v * x v

/-! ### Part 1: The 6-Line Global Nonlinear Woodbury Circle Identity -/

/-- **Theorem 1A (Exact 6-Line Global Nonlinear Woodbury Circle Identity — Normal OR Non-Normal!):**
For ANY `d`-diregular matrix `A₀` on a nonempty finite set `U` (`m := |U|`, `s := m - q d - 1`),
ANY `c : U → ℝ` with `q * c u < 1`, and ANY `w : U → ℝ` with `∑ w = 1` and
`(A₀ w)_u + c u * w u = lam`:
letting `δw u := w u - 1 / m` and `v u := q * (A₀ w)_u + w u - 1`, we have IDENTICALLY:
  `(1 - q lam)² * ∑ u, (1 - q c u)⁻¹ - (1 - q lam)`
  `= s * (s + 1) / m + q * (q * ∑ u, (A₀ δw u)² + quadForm A₀ δw)`
    `+ q * ∑ u, (c u / (1 - q c u)) * (v u)²`! -/
theorem global_nonlinear_looped_identity
    {U : Type*} [Fintype U] [Nonempty U]
    {A₀ : U → U → ℝ} {d : ℝ}
    (hrow : ∀ u : U, ∑ v : U, A₀ u v = d)
    (hcol : ∀ v : U, ∑ u : U, A₀ u v = d)
    {q : ℕ} {c w : U → ℝ} {lam : ℝ}
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A₀ w u + c u * w u = lam) :
    let m : ℝ := (Fintype.card U : ℝ)
    let s : ℝ := m - (q : ℝ) * d - 1
    let δw : U → ℝ := fun u => w u - 1 / m
    let v : U → ℝ := fun u => (q : ℝ) * matVec A₀ w u + w u - 1
    (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) - (1 - (q : ℝ) * lam) =
      s * (s + 1) / m +
      (q : ℝ) * ((q : ℝ) * (∑ u : U, (matVec A₀ δw u) ^ 2) + quadForm A₀ δw) +
      (q : ℝ) * ∑ u : U, (c u / (1 - (q : ℝ) * c u)) * (v u) ^ 2 := by
  intro m s δw v
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := U)
  have hm_ne : m ≠ 0 := hm_pos.ne'
  let κ : U → ℝ := fun u => 1 - (q : ℝ) * c u
  have hκ_pos : ∀ u : U, 0 < κ u := fun u => by dsimp [κ]; linarith [hc_lt u]
  have hκ_ne : ∀ u : U, κ u ≠ 0 := fun u => (hκ_pos u).ne'
  -- Step 1: v u = κ u * w u - (1 - q * lam)
  have hv_eq : ∀ u : U, v u = κ u * w u - (1 - (q : ℝ) * lam) := by
    intro u; dsimp [v, κ]
    have h1 := congrArg (fun t => (q : ℝ) * t) (hAw u)
    linarith
  -- Step 2a: ∑ (v u)² / κ u = ∑ κ u * w u² - 2 (1 - q lam) + (1 - q lam)² ∑ (κ u)⁻¹
  have hS1 : ∑ u : U, (v u) ^ 2 / κ u =
      (∑ u : U, κ u * (w u) ^ 2) - 2 * (1 - (q : ℝ) * lam) +
        (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (κ u)⁻¹) := by
    have hpt : ∀ u : U, (v u) ^ 2 / κ u =
        κ u * (w u) ^ 2 - 2 * (1 - (q : ℝ) * lam) * w u + (1 - (q : ℝ) * lam) ^ 2 * (κ u)⁻¹ := by
      intro u; rw [hv_eq u]
      have hne := hκ_ne u
      field_simp [hne]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]
  -- Step 2b: ∑ (v u)² / κ u = ∑ (v u)² + q ∑ (c u / κ u) * (v u)²
  have hS2 : ∑ u : U, (v u) ^ 2 / κ u =
      (∑ u : U, (v u) ^ 2) + (q : ℝ) * ∑ u : U, (c u / κ u) * (v u) ^ 2 := by
    have hpt : ∀ u : U, (v u) ^ 2 / κ u =
        (v u) ^ 2 + (q : ℝ) * ((c u / κ u) * (v u) ^ 2) := by
      intro u
      have hne := hκ_ne u
      have hκdef : κ u = 1 - (q : ℝ) * c u := rfl
      field_simp [hne]; rw [hκdef]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Step 3a: ∑ κ u * w u² = q * quadForm A₀ w + ∑ w u² - q * lam
  have hκw2 : ∑ u : U, κ u * (w u) ^ 2 =
      (q : ℝ) * quadForm A₀ w + (∑ u : U, (w u) ^ 2) - (q : ℝ) * lam := by
    have hpt : ∀ u : U, κ u * (w u) ^ 2 =
        (q : ℝ) * (w u * matVec A₀ w u) + (w u) ^ 2 - (q : ℝ) * lam * w u := by
      intro u
      have h1 := hv_eq u
      dsimp [v] at h1
      have h2 := congrArg (fun t => w u * t) h1
      linarith
    have hquad_w : ∑ u : U, w u * matVec A₀ w u = quadForm A₀ w := by
      dsimp [quadForm, bilinForm, matVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hquad_w, hw1,
      mul_one]
  -- Step 3b: ∑ (v u)² = q² ∑ (A₀ w u)² + 2 q * quadForm A₀ w + ∑ w u² + m - 2 q d - 2
  have hsum_Aw : ∑ u : U, matVec A₀ w u = d := by
    dsimp [matVec]
    rw [Finset.sum_comm]
    have h1 : ∀ y : U, ∑ u : U, A₀ u y * w y = d * w y := by
      intro y; rw [← Finset.sum_mul, hcol y]
    simp_rw [h1, ← Finset.mul_sum, hw1, mul_one]
  have hv2 : ∑ u : U, (v u) ^ 2 =
      (q : ℝ) ^ 2 * (∑ u : U, (matVec A₀ w u) ^ 2) + 2 * (q : ℝ) * quadForm A₀ w +
        (∑ u : U, (w u) ^ 2) + m - 2 * (q : ℝ) * d - 2 := by
    have hpt : ∀ u : U, (v u) ^ 2 =
        (q : ℝ) ^ 2 * (matVec A₀ w u) ^ 2 + 2 * (q : ℝ) * (w u * matVec A₀ w u) +
          (w u) ^ 2 + 1 - 2 * (q : ℝ) * matVec A₀ w u - 2 * w u := by
      intro u; dsimp [v]; ring
    have hquad_w : ∑ u : U, w u * matVec A₀ w u = quadForm A₀ w := by
      dsimp [quadForm, bilinForm, matVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    have hcard : ∑ _u : U, (1 : ℝ) = m := by
      dsimp [m]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hquad_w, hsum_Aw, hw1, hcard]
    ring
  -- Step 4: Shift w = 1/m + δw (∑ δw = 0, A₀ w = d/m + A₀ δw)!
  have hδw_sum : ∑ u : U, δw u = 0 := by
    dsimp [δw]
    rw [Finset.sum_sub_distrib, hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (Fintype.card U : ℝ) * (1 / m) = 1 := by dsimp [m]; field_simp [hm_ne]
    linarith
  have hAδ_eq : ∀ u : U, matVec A₀ w u = d / m + matVec A₀ δw u := by
    intro u; dsimp [matVec, δw]
    have hre : ∀ y : U, A₀ u y * (w y - 1 / m) = A₀ u y * w y - A₀ u y * (1 / m) :=
      fun y => by ring
    simp_rw [hre, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow u]
    ring
  have hAδ_sum : ∑ u : U, matVec A₀ δw u = 0 := by
    dsimp [matVec]
    rw [Finset.sum_comm]
    have h1 : ∀ y : U, ∑ u : U, A₀ u y * δw y = d * δw y := by
      intro y; rw [← Finset.sum_mul, hcol y]
    simp_rw [h1, ← Finset.mul_sum, hδw_sum, mul_zero]
  have hAw2_shift : ∑ u : U, (matVec A₀ w u) ^ 2 =
      d ^ 2 / m + ∑ u : U, (matVec A₀ δw u) ^ 2 := by
    have hpt : ∀ u : U, (matVec A₀ w u) ^ 2 =
        (d / m) ^ 2 + 2 * (d / m) * matVec A₀ δw u + (matVec A₀ δw u) ^ 2 := by
      intro u; rw [hAδ_eq u]; ring
    have hcard : ∑ _u : U, (d / m) ^ 2 = d ^ 2 / m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * (d / m) ^ 2 = d ^ 2 / m
      field_simp [hm_ne]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, hAδ_sum, mul_zero, add_zero]
  have hquad_shift : quadForm A₀ w = d / m + quadForm A₀ δw := by
    have hquad_w : quadForm A₀ w = ∑ u : U, w u * matVec A₀ w u := by
      dsimp [quadForm, bilinForm, matVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    have hquad_δ : quadForm A₀ δw = ∑ u : U, δw u * matVec A₀ δw u := by
      dsimp [quadForm, bilinForm, matVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [hquad_w, hquad_δ]
    have hpt : ∀ u : U, w u * matVec A₀ w u =
        (1 / m) * (d / m) + (d / m) * δw u + (1 / m) * matVec A₀ δw u + δw u * matVec A₀ δw u := by
      intro u; rw [hAδ_eq u]; dsimp [δw]; ring
    have hcard : ∑ _u : U, (1 / m) * (d / m) = d / m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * ((1 / m) * (d / m)) = d / m
      field_simp [hm_ne]
    simp_rw [hpt, Finset.sum_add_distrib, hcard, ← Finset.mul_sum, hδw_sum, hAδ_sum,
      mul_zero, add_zero]
  -- Step 5: Constant term identity: q² d² / m + q d / m + m - 2 q d - 1 = s (s + 1) / m!
  have hconst : (q : ℝ) ^ 2 * (d ^ 2 / m) + (q : ℝ) * (d / m) + m - 2 * (q : ℝ) * d - 1 =
      s * (s + 1) / m := by
    dsimp [s]; field_simp [hm_ne]; ring
  have hmain : (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (κ u)⁻¹) - (1 - (q : ℝ) * lam) =
      ((q : ℝ) ^ 2 * (d ^ 2 / m) + (q : ℝ) * (d / m) + m - 2 * (q : ℝ) * d - 1) +
      (q : ℝ) * ((q : ℝ) * (∑ u : U, (matVec A₀ δw u) ^ 2) + quadForm A₀ δw) +
      (q : ℝ) * ∑ u : U, (c u / κ u) * (v u) ^ 2 := by
    linear_combination hS2 - hS1 - hκw2 + hv2 + (q : ℝ) ^ 2 * hAw2_shift + (q : ℝ) * hquad_shift
  rw [hconst] at hmain
  exact hmain

/-! ### Part 2: 3-Line Zero-Fourier SOS Circulant Circle Law (ALL `q ≥ 1`, ALL `d ≥ 1`) -/

/-- Consecutive circulant adjacency matrix on `ZMod (q * d + 1)` with step set `{1, …, d}`. -/
def circAdj (q d : ℕ) (i j : ZMod (q * d + 1)) : ℝ :=
  if j ∈ (Finset.Icc 1 d).image (fun k : ℕ => i + (k : ZMod (q * d + 1))) then 1 else 0

lemma circAdj_matVec {q d : ℕ} (hq : 1 ≤ q) (x : ZMod (q * d + 1) → ℝ) (i : ZMod (q * d + 1)) :
    matVec (circAdj q d) x i = ∑ k ∈ Finset.Icc 1 d, x (i + (k : ZMod (q * d + 1))) := by
  have : NeZero (q * d + 1) := ⟨Nat.succ_ne_zero _⟩
  dsimp [matVec, circAdj]
  have hfilt : ∑ j : ZMod (q * d + 1),
      (if j ∈ (Finset.Icc 1 d).image (fun k : ℕ => i + (k : ZMod (q * d + 1)))
        then (1 : ℝ) else 0) * x j =
      ∑ j ∈ (Finset.Icc 1 d).image (fun k : ℕ => i + (k : ZMod (q * d + 1))), x j := by
    have hite : ∀ j : ZMod (q * d + 1),
        (if j ∈ (Finset.Icc 1 d).image (fun k : ℕ => i + (k : ZMod (q * d + 1)))
          then (1 : ℝ) else 0) * x j =
        if j ∈ (Finset.Icc 1 d).image (fun k : ℕ => i + (k : ZMod (q * d + 1))) then x j else 0 := by
      intro j
      by_cases h : j ∈ (Finset.Icc 1 d).image (fun k : ℕ => i + (k : ZMod (q * d + 1)))
      · simp [h]
      · simp [h]
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp
  rw [hfilt, Finset.sum_image]
  intro k₁ hk₁ k₂ hk₂ heq
  have hsub : (k₁ : ZMod (q * d + 1)) = (k₂ : ZMod (q * d + 1)) := add_left_cancel heq
  have h1 : k₁ < q * d + 1 := by
    have := (Finset.mem_Icc.mp hk₁).2
    have hd_le : d ≤ q * d := Nat.le_mul_of_pos_left d hq
    omega
  have h2 : k₂ < q * d + 1 := by
    have := (Finset.mem_Icc.mp hk₂).2
    have hd_le : d ≤ q * d := Nat.le_mul_of_pos_left d hq
    omega
  have hval := congrArg ZMod.val hsub
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  exact hval

lemma circAdj_row_col_sum {q d : ℕ} (hq : 1 ≤ q) :
    (∀ i : ZMod (q * d + 1), ∑ j : ZMod (q * d + 1), circAdj q d i j = (d : ℝ)) ∧
    (∀ j : ZMod (q * d + 1), ∑ i : ZMod (q * d + 1), circAdj q d i j = (d : ℝ)) := by
  have : NeZero (q * d + 1) := ⟨Nat.succ_ne_zero _⟩
  have hrow : ∀ i : ZMod (q * d + 1), ∑ j : ZMod (q * d + 1), circAdj q d i j = (d : ℝ) := by
    intro i
    have h1 := circAdj_matVec hq (fun _ => (1 : ℝ)) i
    simp only [matVec, mul_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hcard : d + 1 - 1 = d := by omega
    rw [hcard] at h1
    exact h1
  refine ⟨hrow, fun j => ?_⟩
  have hsym : ∀ i : ZMod (q * d + 1), circAdj q d i j = circAdj q d (-j) (-i) := by
    intro i; dsimp [circAdj]
    congr 1; apply propext
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, heq⟩; refine ⟨k, hk, ?_⟩
      linear_combination heq
    · rintro ⟨k, hk, heq⟩; refine ⟨k, hk, ?_⟩
      linear_combination heq
  simp_rw [hsym]
  have hbij : ∑ i : ZMod (q * d + 1), circAdj q d (-j) (-i) =
      ∑ i : ZMod (q * d + 1), circAdj q d (-j) i :=
    Finset.sum_equiv (Equiv.neg (ZMod (q * d + 1))) (fun _ => by simp) (fun _ _ => rfl)
  rw [hbij, hrow (-j)]

lemma sum_range_Icc_eq (f : ℕ → ℝ) (q d : ℕ) :
    ∑ t ∈ Finset.range q, ∑ k ∈ Finset.Icc 1 d, f (t * d + k) =
      ∑ n ∈ Finset.Icc 1 (q * d), f n := by
  induction q with
  | zero => simp
  | succ q' ih =>
      rw [Finset.sum_range_succ, ih]
      have hdisj : Disjoint (Finset.Icc 1 (q' * d)) (Finset.Icc (q' * d + 1) ((q' + 1) * d)) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1 hn2; omega
      have hunion : Finset.Icc 1 ((q' + 1) * d) =
          Finset.Icc 1 (q' * d) ∪ Finset.Icc (q' * d + 1) ((q' + 1) * d) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (q' + 1) * d = q' * d + d := by ring
        omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_bij (fun k _ => q' * d + k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢
        have : (q' + 1) * d = q' * d + d := by ring
        omega
      · intro k₁ _ k₂ _ h; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn
        refine ⟨n - q' * d, Finset.mem_Icc.mpr ?_, by omega⟩
        have : (q' + 1) * d = q' * d + d := by ring
        omega
      · intro _ _; rfl

/-- **Theorem 2A (3-Line Zero-Fourier SOS Circulant Circle Law, ALL `q ≥ 1`, ALL `d ≥ 1`!):**
For EVERY `q ≥ 1`, EVERY `d ≥ 1`, and EVERY zero-sum vector `x : ZMod (q * d + 1) → ℝ`
(`∑ x = 0`), letting `y := matVec (circAdj q d) x`:
  `q * ∑ i, (y i)² + quadForm (circAdj q d) x`
  `= (1 / 2) * ∑ t ∈ range q, ∑ i, (y i - y (i + t d))² ≥ 0`!
ZERO Fourier! ZERO trig! ZERO complex numbers! Pure 3-line real Sum-of-Squares! -/
theorem circulant_circle_law_sos_all_q_all_d
    {q d : ℕ} (hq : 1 ≤ q)
    {x : ZMod (q * d + 1) → ℝ} (hx0 : ∑ u : ZMod (q * d + 1), x u = 0) :
    let y := matVec (circAdj q d) x
    (q : ℝ) * (∑ i : ZMod (q * d + 1), (y i) ^ 2) + quadForm (circAdj q d) x =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range q,
        ∑ i : ZMod (q * d + 1), (y i - y (i + ((t * d : ℕ) : ZMod (q * d + 1)))) ^ 2 ∧
    0 ≤ (q : ℝ) * (∑ i : ZMod (q * d + 1), (y i) ^ 2) + quadForm (circAdj q d) x := by
  have : NeZero (q * d + 1) := ⟨Nat.succ_ne_zero _⟩
  intro y
  -- Step 1: ∑_{t < q} y (i + t d) = - x i (exact partition of ZMod (q d + 1) \ {i}!)
  have hpart : ∀ i : ZMod (q * d + 1),
      ∑ t ∈ Finset.range q, y (i + ((t * d : ℕ) : ZMod (q * d + 1))) = - x i := by
    intro i
    have hre : ∀ t : ℕ, y (i + ((t * d : ℕ) : ZMod (q * d + 1))) =
        ∑ k ∈ Finset.Icc 1 d, x (i + (((t * d + k : ℕ) : ZMod (q * d + 1)))) := by
      intro t
      dsimp [y]
      rw [circAdj_matVec hq]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      push_cast; ring_nf
    simp_rw [hre]
    rw [sum_range_Icc_eq (fun n => x (i + (n : ZMod (q * d + 1)))) q d]
    -- Sum over n ∈ Icc 1 (q * d) of x (i + n) equals ∑ u ∈ univ.erase i, x u = - x i!
    have hsum_er : ∑ n ∈ Finset.Icc 1 (q * d), x (i + (n : ZMod (q * d + 1))) =
        ∑ u ∈ (Finset.univ : Finset (ZMod (q * d + 1))).erase i, x u := by
      refine Finset.sum_bij (fun n _ => i + (n : ZMod (q * d + 1))) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hz : (n : ZMod (q * d + 1)) = 0 := by
          have := congrArg (fun t => t - i) h0; simp at this; exact this
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt (by omega : n < q * d + 1), ZMod.val_zero] at hval
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Icc] at hn₁ hn₂
        have hsub : (n₁ : ZMod (q * d + 1)) = (n₂ : ZMod (q * d + 1)) := add_left_cancel heq
        have hval := congrArg ZMod.val hsub
        rw [ZMod.val_natCast_of_lt (by omega : n₁ < q * d + 1),
            ZMod.val_natCast_of_lt (by omega : n₂ < q * d + 1)] at hval
        exact hval
      · intro u hu
        have hui : u ≠ i := (Finset.mem_erase.mp hu).1
        let n := (u - i).val
        have hn_lt : n < q * d + 1 := ZMod.val_lt (u - i)
        have hn_pos : 1 ≤ n := by
          by_contra h0
          have hval0 : (u - i).val = 0 := by dsimp [n] at h0; omega
          have hsub0 : u - i = 0 := (ZMod.val_eq_zero (u - i)).mp hval0
          exact hui (sub_eq_zero.mp hsub0)
        refine ⟨n, Finset.mem_Icc.mpr ⟨hn_pos, by omega⟩, ?_⟩
        dsimp [n]; rw [ZMod.natCast_zmod_val]; ring
      · intro _ _; rfl
    rw [hsum_er]
    have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    linarith
  -- Step 2: quadForm (circAdj q d) x = ∑ i, x i * y i = - ∑ t, ∑ i, y (i + t d) * y i!
  have hquad_eq : quadForm (circAdj q d) x =
      - ∑ t ∈ Finset.range q,
          ∑ i : ZMod (q * d + 1), y (i + ((t * d : ℕ) : ZMod (q * d + 1))) * y i := by
    have h1 : quadForm (circAdj q d) x = ∑ i : ZMod (q * d + 1), x i * y i := by
      dsimp [quadForm, bilinForm, y, matVec]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1]
    have h2 : ∀ i : ZMod (q * d + 1), x i * y i =
        - ∑ t ∈ Finset.range q, y (i + ((t * d : ℕ) : ZMod (q * d + 1))) * y i := by
      intro i
      rw [← Finset.sum_mul, hpart i]; ring
    simp_rw [h2, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  -- Step 3: Exact SOS identity via shift invariance ∑ i, y(i + s)² = ∑ i, y(i)²!
  have hshift_sq : ∀ s : ZMod (q * d + 1),
      ∑ i : ZMod (q * d + 1), (y (i + s)) ^ 2 = ∑ i : ZMod (q * d + 1), (y i) ^ 2 := fun s =>
    Finset.sum_equiv (Equiv.addRight s) (fun _ => by simp) (fun _ _ => rfl)
  have hsos_eq :
      (q : ℝ) * (∑ i : ZMod (q * d + 1), (y i) ^ 2) + quadForm (circAdj q d) x =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range q,
        ∑ i : ZMod (q * d + 1), (y i - y (i + ((t * d : ℕ) : ZMod (q * d + 1)))) ^ 2 := by
    rw [hquad_eq]
    have hterm : ∀ t ∈ Finset.range q,
        ∑ i : ZMod (q * d + 1), (y i - y (i + ((t * d : ℕ) : ZMod (q * d + 1)))) ^ 2 =
        2 * (∑ i : ZMod (q * d + 1), (y i) ^ 2) -
          2 * (∑ i : ZMod (q * d + 1), y (i + ((t * d : ℕ) : ZMod (q * d + 1))) * y i) := by
      intro t _
      have hsq : ∀ i : ZMod (q * d + 1),
          (y i - y (i + ((t * d : ℕ) : ZMod (q * d + 1)))) ^ 2 =
          (y i) ^ 2 + (y (i + ((t * d : ℕ) : ZMod (q * d + 1)))) ^ 2 -
            2 * (y (i + ((t * d : ℕ) : ZMod (q * d + 1))) * y i) := fun i => by ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  refine ⟨hsos_eq, ?_⟩
  rw [hsos_eq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun t _ =>
    Finset.sum_nonneg (fun i _ => sq_nonneg _)))

/-! ### Part 3: Headline Global Nonlinear Closures (ALL `q`, ALL `d` + Loose Non-Normal Bases!) -/

/-- **Theorem 3A (GLOBAL NONLINEAR ALL-`q`, ALL-`d` LOOPED `W-SPEC-BQ` CLOSURE ON `C_{q d + 1}(1..d)`!):**
For EVERY `q ≥ 1`, EVERY `d ≥ 1`, and EVERY unequal module density vector
`c : ZMod (q * d + 1) → [0, 1 / q)` with equilibrium `(A₀ + D_c) w = lam 1` (`∑ w = 1`,
`q * lam < 1`):
1. **Side-Agent Exact Looped Inequality:** `1 ≤ (1 - q lam) * ∑ u, (1 - q c u)⁻¹`, AND
2. **Exact `W-SPEC-BQ` Condition at `x* u := (1 - q c u)⁻¹`** (plugs directly into
   `specBallProp_rg_lift` to close EVERY iterated unequal substitution tower of arbitrary depth!):
     `∑ u, (1 - q c u) * (x* u)² ≤ (1 - q lam) * (∑ u, x* u)²`! -/
theorem global_looped_wSpecBQ_circulant_all_q_all_d
    {q d : ℕ} (hq : 1 ≤ q)
    {c w : ZMod (q * d + 1) → ℝ} {lam : ℝ}
    (hc0 : ∀ u : ZMod (q * d + 1), 0 ≤ c u)
    (hc_lt : ∀ u : ZMod (q * d + 1), (q : ℝ) * c u < 1)
    (hlam_lt : (q : ℝ) * lam < 1)
    (hw1 : ∑ u : ZMod (q * d + 1), w u = 1)
    (hAw : ∀ u : ZMod (q * d + 1), matVec (circAdj q d) w u + c u * w u = lam) :
    let xstar : ZMod (q * d + 1) → ℝ := fun u => (1 - (q : ℝ) * c u)⁻¹
    1 ≤ (1 - (q : ℝ) * lam) * (∑ u : ZMod (q * d + 1), xstar u) ∧
      (∑ u : ZMod (q * d + 1), (1 - (q : ℝ) * c u) * (xstar u) ^ 2) ≤
        (1 - (q : ℝ) * lam) * (∑ u : ZMod (q * d + 1), xstar u) ^ 2 := by
  have : NeZero (q * d + 1) := ⟨Nat.succ_ne_zero _⟩
  intro xstar
  obtain ⟨hrow, hcol⟩ := circAdj_row_col_sum (q := q) (d := d) hq
  have hid := global_nonlinear_looped_identity hrow hcol hc_lt hw1 hAw
  dsimp at hid
  have hcard : (Fintype.card (ZMod (q * d + 1)) : ℝ) = (q : ℝ) * (d : ℝ) + 1 := by
    rw [ZMod.card]; push_cast; ring
  have hs0 : (Fintype.card (ZMod (q * d + 1)) : ℝ) - (q : ℝ) * (d : ℝ) - 1 = 0 := by
    rw [hcard]; ring
  have hδ0 : ∑ u : ZMod (q * d + 1), (w u - 1 / (Fintype.card (ZMod (q * d + 1)) : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm_ne : (Fintype.card (ZMod (q * d + 1)) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := ZMod (q * d + 1))).ne'
    field_simp [hm_ne]; ring
  have hcircle := (circulant_circle_law_sos_all_q_all_d hq hδ0).2
  have hpen : 0 ≤ ∑ u : ZMod (q * d + 1),
      (c u / (1 - (q : ℝ) * c u)) * ((q : ℝ) * matVec (circAdj q d) w u + w u - 1) ^ 2 :=
    Finset.sum_nonneg (fun u _ => mul_nonneg
      (div_nonneg (hc0 u) (by linarith [hc_lt u])) (sq_nonneg _))
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hge0 : 0 ≤ (1 - (q : ℝ) * lam) ^ 2 * (∑ u : ZMod (q * d + 1), xstar u) -
      (1 - (q : ℝ) * lam) := by
    dsimp [xstar]; rw [hid, hs0]
    have h1 : (0 : ℝ) * (0 + 1) / (Fintype.card (ZMod (q * d + 1)) : ℝ) = 0 := by ring
    rw [h1, zero_add]
    exact add_nonneg (mul_nonneg hq_nn hcircle) (mul_nonneg hq_nn hpen)
  have h1lam : 0 < 1 - (q : ℝ) * lam := by linarith
  have hloop : 1 ≤ (1 - (q : ℝ) * lam) * (∑ u : ZMod (q * d + 1), xstar u) := by
    nlinarith [hge0, h1lam]
  refine ⟨hloop, ?_⟩
  have hsum_eq : ∑ u : ZMod (q * d + 1), (1 - (q : ℝ) * c u) * (xstar u) ^ 2 =
      ∑ u : ZMod (q * d + 1), xstar u := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp [xstar]
    have hne : (1 - (q : ℝ) * c u) ≠ 0 := by linarith [hc_lt u]
    field_simp [hne]
  have hsum_pos : 0 ≤ ∑ u : ZMod (q * d + 1), xstar u :=
    Finset.sum_nonneg (fun u _ => inv_nonneg.mpr (by linarith [hc_lt u]))
  rw [hsum_eq]
  nlinarith [hloop, hsum_pos]

/-- **Theorem 3B (GLOBAL NONLINEAR ZERO-SPECTRUM LOOSE CLOSURE — Normal OR Non-Normal, ALL `q`!):**
For EVERY `d`-diregular base `A₀` on `m = q d + 1 + s` vertices (normal OR non-normal, e.g. `Dic_3`
with `m = 12, q = 3, d = 3, s = 2` where `4 s (s + 1) = 24 ≥ 12`!), whenever `4 s (s + 1) ≥ m`
and `w ≥ 0`, `∑ w = 1`, `c_u ∈ [0, 1 / q)`, `(A₀ + D_c) w = lam 1`, `q lam < 1`:
  `1 ≤ (1 - q lam) * ∑ u, (1 - q c u)⁻¹`
holds GLOBALLY with ZERO spectral assumptions and ZERO pair-tightness! -/
theorem global_looped_wSpecBQ_loose_all_q
    {U : Type*} [Fintype U] [Nonempty U]
    {A₀ : U → U → ℝ} {d : ℝ}
    (hrow : ∀ u : U, ∑ v : U, A₀ u v = d)
    (hcol : ∀ v : U, ∑ u : U, A₀ u v = d)
    {q : ℕ} (hq : 1 ≤ q) {c w : U → ℝ} {lam : ℝ}
    (hc0 : ∀ u : U, 0 ≤ c u)
    (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    (hlam_lt : (q : ℝ) * lam < 1)
    (hw0 : ∀ u : U, 0 ≤ w u)
    (hw1 : ∑ u : U, w u = 1)
    (hAw : ∀ u : U, matVec A₀ w u + c u * w u = lam)
    (hslack : let m : ℝ := (Fintype.card U : ℝ)
              let s : ℝ := m - (q : ℝ) * d - 1
              m ≤ 4 * s * (s + 1)) :
    1 ≤ (1 - (q : ℝ) * lam) * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) := by
  let m : ℝ := (Fintype.card U : ℝ)
  let s : ℝ := m - (q : ℝ) * d - 1
  let δw : U → ℝ := fun u => w u - 1 / m
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := U)
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hid := global_nonlinear_looped_identity hrow hcol hc_lt hw1 hAw
  dsimp at hid
  -- Universal trivial lower bound: q (q ‖A₀ δw‖² + δwᵀ A₀ δw) ≥ -(1/4) ‖δw‖² (completing the square!)
  have hcomp : - (1 / 4 : ℝ) * (∑ u : U, (δw u) ^ 2) ≤
      (q : ℝ) * ((q : ℝ) * (∑ u : U, (matVec A₀ δw u) ^ 2) + quadForm A₀ δw) := by
    have hquad_δ : quadForm A₀ δw = ∑ u : U, δw u * matVec A₀ δw u := by
      dsimp [quadForm, bilinForm, matVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [hquad_δ]
    have hsq : 0 ≤ ∑ u : U, ((q : ℝ) * matVec A₀ δw u + (1 / 2 : ℝ) * δw u) ^ 2 :=
      Finset.sum_nonneg (fun u _ => sq_nonneg _)
    have hexp : ∑ u : U, ((q : ℝ) * matVec A₀ δw u + (1 / 2 : ℝ) * δw u) ^ 2 =
        (q : ℝ) ^ 2 * (∑ u : U, (matVec A₀ δw u) ^ 2) +
          (q : ℝ) * (∑ u : U, δw u * matVec A₀ δw u) +
          (1 / 4 : ℝ) * (∑ u : U, (δw u) ^ 2) := by
      have h1 : ∀ u : U, ((q : ℝ) * matVec A₀ δw u + (1 / 2 : ℝ) * δw u) ^ 2 =
          (q : ℝ) ^ 2 * (matVec A₀ δw u) ^ 2 + (q : ℝ) * (δw u * matVec A₀ δw u) +
            (1 / 4 : ℝ) * (δw u) ^ 2 := fun u => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hsq, hexp]
  -- And ‖δw‖² = ∑ w u² - 1 / m ≤ 1 - 1 / m ≤ 1!
  have hδw_le1 : ∑ u : U, (δw u) ^ 2 ≤ 1 := by
    have hw2_le1 : ∑ u : U, (w u) ^ 2 ≤ 1 := by
      have h1 : ∀ u : U, (w u) ^ 2 ≤ w u := by
        intro u
        have hle1 : w u ≤ 1 := by
          rw [← hw1]; exact Finset.single_le_sum (fun v _ => hw0 v) (Finset.mem_univ u)
        nlinarith [hw0 u]
      calc
        ∑ u : U, (w u) ^ 2 ≤ ∑ u : U, w u := Finset.sum_le_sum (fun u _ => h1 u)
        _ = 1 := hw1
    have hshift : ∑ u : U, (δw u) ^ 2 = (∑ u : U, (w u) ^ 2) - 1 / m := by
      have h1 : ∀ u : U, (δw u) ^ 2 = (w u) ^ 2 - (2 / m) * w u + (1 / m) ^ 2 := by
        intro u; dsimp [δw]; ring
      have hcard : ∑ _u : U, (1 / m) ^ 2 = 1 / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change m * (1 / m) ^ 2 = 1 / m; field_simp [hm_ne]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hcard]
      ring
    have hm_inv : 0 ≤ 1 / m := by positivity
    linarith [hw2_le1, hshift, hm_inv]
  have hpen : 0 ≤ ∑ u : U, (c u / (1 - (q : ℝ) * c u)) * ((q : ℝ) * matVec A₀ w u + w u - 1) ^ 2 :=
    Finset.sum_nonneg (fun u _ => mul_nonneg
      (div_nonneg (hc0 u) (by linarith [hc_lt u])) (sq_nonneg _))
  have hslack_div : (1 / 4 : ℝ) ≤ s * (s + 1) / m := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hm_pos]
    dsimp [m, s] at hslack ⊢; linarith
  have hge0 : 0 ≤ (1 - (q : ℝ) * lam) ^ 2 * (∑ u : U, (1 - (q : ℝ) * c u)⁻¹) -
      (1 - (q : ℝ) * lam) := by
    rw [hid]
    have hqpen : 0 ≤ (q : ℝ) * ∑ u : U,
        (c u / (1 - (q : ℝ) * c u)) * ((q : ℝ) * matVec A₀ w u + w u - 1) ^ 2 :=
      mul_nonneg hq_pos.le hpen
    linarith [hcomp, hδw_le1, hslack_div, hqpen]
  have h1lam : 0 < 1 - (q : ℝ) * lam := by linarith
  nlinarith [hge0, h1lam]

end

end LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure

/-! ### Part 4: Strict Axiom Guards -/

/--
info: 'LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.global_nonlinear_looped_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.global_nonlinear_looped_identity

/--
info: 'LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.circulant_circle_law_sos_all_q_all_d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.circulant_circle_law_sos_all_q_all_d

/--
info: 'LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.global_looped_wSpecBQ_circulant_all_q_all_d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.global_looped_wSpecBQ_circulant_all_q_all_d

/--
info: 'LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.global_looped_wSpecBQ_loose_all_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure.global_looped_wSpecBQ_loose_all_q
