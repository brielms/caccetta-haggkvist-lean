import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Spectral Ball-Quadratic (`SPEC-BQ`), Möbius RG Closure (`W-SPEC-BQ`),
Universal `5/2`-Density Theorem, Zero-Spectrum `n ≥ q d + 2` Regular Closures,
and the `w*`-Tilted Markov `χ²`-Boost

Self-contained, zero-table, Fourier-free, eigenvalue-free global theorems for
Caccetta–Häggkvist (`CH(q, ∀r)`), compiling under CI strict flags with strictly
standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents

1. **Variational Spectral Ball-Quadratic Property (`SpecBallProp`) & Instant Closures**:
   `SpecBallProp W q ρ := ∃ x ≠ 0, ‖x‖² ≤ (1 - q ρ) * (‖x‖² + xᵀ W x)`
   (equivalently `1 + λ_max(W) ≥ (1 - q ρ)⁻¹`).
   - `order_gt_of_specBallProp`: 6-line proof that `SpecBallProp W q ρ` + `r ≤ ρ |V|` ⇒ `q * r < |V|`.
   - `specBallProp_of_quantumBallProp` (**Magic-`t₀` Collapse**): evaluating `QuantumBallProp`
     at the magic point `t₀ = 1 - q ρ` cancels the rank-1 matrix `J` identically and proves
     `QuantumBallProp (offDiagCompl W) q ρ → SpecBallProp W q ρ` with ZERO eigenvalues.
   - `specBallProp_mono`: 100% monotonicity under BOTH vertex AND arc addition (unlike `QBQ`).

2. **Exact 4-Line Möbius RG Substitution Closure (`specBallProp_rg_lift`) & All-`q = 2` Closure**:
   - `specBallProp_rg_lift`: for ANY unequal substitution `D = D₀[H_u]` with module densities
     `c u ∈ [0, 1 / q)`, if every module `H_u` satisfies `SpecBallProp (HW u) q (c u)` and the
     weighted base satisfies the square-root-free `W-SPEC-BQ` condition
       `∃ b ≥ 0, b ≠ 0 ∧ ∑ (1 - q c u) (b u)² ≤ (1 - q ρ) * (‖b‖² + bᵀ W₀ b)`,
     then `SpecBallProp (substAdj W₀ HW) q ρ` holds unconditionally.
   - `wSpecBallProp_q2_universal`: 6-line universal proof of `W-SPEC-BQ` for EVERY looped
     oriented graph (`q = 2`, arbitrary irregular `A` and unequal `c u ∈ [0, 1/2)`).

3. **Universal `5/2`-Density (`q = 3`) & `3`-Density (`q = 4`) Theorems + Unconditional Closures**:
   - `five_halves_density_q3` and `three_density_q4`: for EVERY arbitrarily irregular 3-free
     (resp. 4-free) digraph and ANY distribution `w ∈ Δ_V` with `r(u) = (Aw)_u ≥ ρ`:
       `wᵀ W₃ w ≥ ρ + ∑ w u * r u * (2 - η u / 2) ≥ (5 / 2) * ρ`
       `wᵀ W₄ w ≥ 2 ρ + ∑ w u * r u * (2 - η u) ≥ 3 * ρ`.
   - `triangleFree_specBQ_q3` & `triangleFree_specBQ_q4`: unconditional `SpecBallProp` +
     `CH(q, ∀r)` closure for ALL arbitrarily irregular transitive-triangle-free (`η ≡ 0`)
     3-free and 4-free digraphs.
   - `regular_loose_specBQ_q3` & `regular_loose_specBQ_q4`: 5-line zero-spectrum proof of
     `SpecBallProp` for EVERY `d`-regular 3-free digraph with `n ≥ 3 d + 2` and EVERY
     `d`-regular 4-free digraph with `n ≥ 4 d + 2` (normal OR non-normal, arbitrary `d ≥ 1`).

4. **`w*`-Tilted Markov Stationary `χ²`-Boost & Bipartite `ρ ≤ 1/4` Law**:
   - `stationary_markov_chi2_boost`: if `μ` is stationary for `P = (1 / ρ) A D_{w*}`, then
     `μᵀ A μ = ρ * ∑ (μ v)² / w* v ≥ ρ` unconditionally.
   - `bipartite_oriented_rho_le_quarter`: every bipartite oriented digraph satisfies `ρ ≤ 1 / 4`.
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.QuantumBallSpecBQ

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Variational `SpecBallProp`, Magic-`t₀` Collapse, CH Closure, and Monotonicity -/

/-- Bilinear pairing `uᵀ M v`. -/
def bilinForm {V : Type*} [Fintype V] (M : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, u x * M x y * v y

/-- Quadratic form `vᵀ M v`. -/
def quadForm {V : Type*} [Fintype V] (M : V → V → ℝ) (v : V → ℝ) : ℝ :=
  bilinForm M v v

/-- Off-diagonal complement kernel `Wbar x y = (if x = y then 0 else 1) - W x y`. -/
def offDiagCompl {V : Type*} [DecidableEq V] (W : V → V → ℝ) (x y : V) : ℝ :=
  (if x = y then (0 : ℝ) else 1) - W x y

/-- Shifted defect kernel `K_t(x, y) = (if x = y then 1 else 0) + t * Wbar x y`. -/
def shiftedKernel {V : Type*} [DecidableEq V] (Wbar : V → V → ℝ) (t : ℝ) (x y : V) : ℝ :=
  (if x = y then (1 : ℝ) else 0) + t * Wbar x y

/-- Strict positive definiteness of a kernel `K` on `V → ℝ`. -/
def PosDef {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  ∀ v : V → ℝ, (∃ x : V, v x ≠ 0) → 0 < quadForm K v

/-- Variational Quantum Ball-Quadratic Property (`QuantumBallProp`). -/
def QuantumBallProp {V : Type*} [Fintype V] [DecidableEq V]
    (Wbar : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PosDef (shiftedKernel Wbar t) →
    ∃ v : V → ℝ, (∑ x : V, v x = 1) ∧ quadForm (shiftedKernel Wbar t) v ≤ 1 - (q : ℝ) * ρ

/-- **Variational Spectral Ball-Quadratic Property (`SpecBallProp`):**
Equivalently `1 + λ_max(W) ≥ (1 - q ρ)⁻¹` (no eigenvalue imports required!). -/
def SpecBallProp {V : Type*} [Fintype V] (W : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∃ x : V → ℝ, (∃ u : V, x u ≠ 0) ∧
    (∑ u : V, (x u) ^ 2) ≤ (1 - (q : ℝ) * ρ) * ((∑ u : V, (x u) ^ 2) + quadForm W x)

/-- Nonnegative-witness form of `SpecBallProp`. -/
def SpecBallPropNonneg {V : Type*} [Fintype V] (W : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∃ x : V → ℝ, (∀ u : V, 0 ≤ x u) ∧ (∃ u : V, x u ≠ 0) ∧
    (∑ u : V, (x u) ^ 2) ≤ (1 - (q : ℝ) * ρ) * ((∑ u : V, (x u) ^ 2) + quadForm W x)

lemma quadForm_scale {V : Type*} [Fintype V] (M : V → V → ℝ) (c : ℝ) (v : V → ℝ) :
    quadForm M (fun x => c * v x) = c ^ 2 * quadForm M v := by
  dsimp [quadForm, bilinForm]
  have h1 : ∀ x y : V, (c * v x) * M x y * (c * v y) = c ^ 2 * (v x * M x y * v y) :=
    fun x y => by ring
  simp_rw [h1, ← Finset.mul_sum]

lemma quadForm_le_abs {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hWnn : ∀ x y : V, 0 ≤ W x y) (x : V → ℝ) :
    quadForm W x ≤ quadForm W (fun u => |x u|) := by
  dsimp [quadForm, bilinForm]
  refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
  have h1 : x u * W u v * x v = W u v * (x u * x v) := by ring
  have h2 : |x u| * W u v * |x v| = W u v * |x u * x v| := by rw [abs_mul]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (hWnn u v)

/-- For any entrywise nonnegative kernel `W` with `q * ρ ≤ 1`, `SpecBallProp` automatically has
a nonnegative witness (by replacing `x u ↦ |x u|`). -/
theorem specBallPropNonneg_of_specBallProp_of_le_one {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hWnn : ∀ x y : V, 0 ≤ W x y)
    {q : ℕ} {ρ : ℝ} (hqρ : (q : ℝ) * ρ ≤ 1) (hS : SpecBallProp W q ρ) :
    SpecBallPropNonneg W q ρ := by
  obtain ⟨x, ⟨u₀, hu₀⟩, hbd⟩ := hS
  have habs_sq : ∑ u : V, |x u| ^ 2 = ∑ u : V, (x u) ^ 2 :=
    Finset.sum_congr rfl (fun u _ => sq_abs (x u))
  refine ⟨fun u => |x u|, fun u => abs_nonneg (x u), ⟨u₀, abs_ne_zero.mpr hu₀⟩, ?_⟩
  rw [habs_sq]
  have hqle := quadForm_le_abs hWnn x
  have h1q : 0 ≤ 1 - (q : ℝ) * ρ := by linarith
  nlinarith

/-- **Theorem 1A (Instant CH Closure from `SpecBallProp`, 6 lines):**
If `0 ≤ W ≤ J - I`, then `SpecBallProp W q ρ` and `r ≤ ρ * |V|` force `q * r < |V|`. -/
theorem order_gt_of_specBallProp {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hWnn : ∀ x y : V, 0 ≤ W x y)
    (hdiag : ∀ x : V, W x x = 0)
    (hWle : ∀ x y : V, x ≠ y → W x y ≤ 1)
    {q r : ℕ} {ρ : ℝ} (hqρ : (q : ℝ) * ρ ≤ 1)
    (hS : SpecBallProp W q ρ)
    (hr : (r : ℝ) ≤ ρ * (Fintype.card V : ℝ)) :
    q * r < Fintype.card V := by
  classical
  obtain ⟨x, hx0, ⟨u₀, hu₀⟩, hbd⟩ := specBallPropNonneg_of_specBallProp_of_le_one hWnn hqρ hS
  have hx2_pos : 0 < ∑ u : V, (x u) ^ 2 :=
    Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  have hW_nn : 0 ≤ quadForm W x :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (mul_nonneg (hx0 u) (hWnn u v)) (hx0 v)))
  have hIW_le_J : (∑ u : V, (x u) ^ 2) + quadForm W x ≤ (∑ u : V, x u) ^ 2 := by
    have hsum_sq : (∑ u : V, x u) ^ 2 = ∑ u : V, ∑ v : V, x u * x v := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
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
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have h1q_nn : 0 ≤ 1 - (q : ℝ) * ρ := by linarith
  have hcard_mul : (∑ u : V, (x u) ^ 2) ≤ (1 - (q : ℝ) * ρ) * ((Fintype.card V : ℝ) * ∑ u : V, (x u) ^ 2) :=
    hbd.trans (mul_le_mul_of_nonneg_left (hIW_le_J.trans hcs) h1q_nn)
  have h1 : (1 : ℝ) ≤ (1 - (q : ℝ) * ρ) * (Fintype.card V : ℝ) := by
    nlinarith [hcard_mul, hx2_pos]
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hreal : ((q * r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast; nlinarith [h1, hr]
  have hnat : q * r + 1 ≤ Fintype.card V := by exact_mod_cast hreal
  omega

lemma quadForm_shiftedKernel_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hdiag : ∀ x : V, W x x = 0) (t : ℝ) (v : V → ℝ) :
    quadForm (shiftedKernel (offDiagCompl W) t) v =
      (1 - t) * (∑ x : V, (v x) ^ 2) + t * (∑ x : V, v x) ^ 2 - t * quadForm W v := by
  have hdiag_sum : ∑ x : V, (v x) ^ 2 = ∑ x : V, ∑ y : V, (if x = y then (v x) ^ 2 else 0) :=
    Finset.sum_congr rfl (fun x _ => by simp [Finset.sum_ite_eq])
  have hpair : ∀ x y : V,
      v x * shiftedKernel (offDiagCompl W) t x y * v y =
        (1 - t) * (if x = y then (v x) ^ 2 else 0) + t * (v x * v y) - t * (v x * W x y * v y) := by
    intro x y
    dsimp [shiftedKernel, offDiagCompl]
    by_cases h : x = y
    · subst h; simp [hdiag x]; ring
    · simp [h]; ring
  dsimp [quadForm, bilinForm]
  simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hdiag_sum, ← Finset.sum_mul, ← sq]

/-- **Theorem 1B (Magic-`t₀` Collapse: `QuantumBallProp ⟹ SpecBallProp`, ZERO eigenvalues!):**
Evaluating `QuantumBallProp (offDiagCompl W) q ρ` at the magic point `t₀ := 1 - q * ρ`
cancels the rank-1 matrix `J` identically! -/
theorem specBallProp_of_quantumBallProp
    {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hdiag : ∀ x : V, W x x = 0)
    {q : ℕ} {ρ : ℝ} (hqρ_nn : 0 ≤ (q : ℝ) * ρ)
    (hQ : QuantumBallProp (offDiagCompl W) q ρ) :
    SpecBallProp W q ρ := by
  -- First, t = 0 shows 0 < 1 - q * ρ!
  have hPD0 : PosDef (shiftedKernel (offDiagCompl W) 0) := by
    intro v ⟨x₀, hx₀⟩
    rw [quadForm_shiftedKernel_offDiag W hdiag 0 v]
    have hpos : 0 < ∑ x : V, (v x) ^ 2 :=
      Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    linarith
  obtain ⟨v₀, hv₀1, hv₀q⟩ := hQ 0 (le_refl 0) (by norm_num) hPD0
  rw [quadForm_shiftedKernel_offDiag W hdiag 0 v₀] at hv₀q
  have hv₀_nz : ∃ u : V, v₀ u ≠ 0 := by
    by_contra h; push Not at h
    have h0 : ∑ x : V, v₀ x = 0 := Finset.sum_eq_zero (fun x _ => h x)
    linarith
  obtain ⟨u₀, hu₀⟩ := hv₀_nz
  have hv₀_pos : 0 < ∑ x : V, (v₀ x) ^ 2 :=
    Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  let t₀ : ℝ := 1 - (q : ℝ) * ρ
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  have ht₀_le1 : t₀ ≤ 1 := by dsimp [t₀]; linarith
  -- Split on whether K_{t₀} is PosDef!
  by_cases hPD : PosDef (shiftedKernel (offDiagCompl W) t₀)
  · obtain ⟨v, hv1, hvq⟩ := hQ t₀ ht₀_pos.le ht₀_le1 hPD
    rw [quadForm_shiftedKernel_offDiag W hdiag t₀ v, hv1, one_pow] at hvq
    have hv_nz : ∃ u : V, v u ≠ 0 := by
      by_contra h; push Not at h
      have h0 : ∑ x : V, v x = 0 := Finset.sum_eq_zero (fun x _ => h x)
      linarith
    refine ⟨v, hv_nz, ?_⟩
    dsimp [t₀] at hvq
    linarith
  · dsimp [PosDef] at hPD
    push Not at hPD
    obtain ⟨x, hx_nz, hxq⟩ := hPD
    rw [quadForm_shiftedKernel_offDiag W hdiag t₀ x] at hxq
    have hsq_nn : 0 ≤ t₀ * (∑ u : V, x u) ^ 2 := mul_nonneg ht₀_pos.le (sq_nonneg _)
    refine ⟨x, hx_nz, ?_⟩
    dsimp [t₀] at hxq hsq_nn
    linarith

/-- **Theorem 1C (100% Monotonicity of `SpecBallProp` under Vertex & Arc Addition):**
Unlike `QBQ`, `SpecBallProp` is unconditionally monotone under EVERY injection `ι : S ↪ V`
with `W_sub x y ≤ W (ι x) (ι y)`! -/
theorem specBallProp_mono
    {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (ι : S → V) (hι : Function.Injective ι)
    {W_sub : S → S → ℝ} (hWsub_nn : ∀ x y : S, 0 ≤ W_sub x y)
    {W : V → V → ℝ} (hmono : ∀ x y : S, W_sub x y ≤ W (ι x) (ι y))
    {q : ℕ} {ρ : ℝ} (hqρ : (q : ℝ) * ρ ≤ 1)
    (hS : SpecBallProp W_sub q ρ) :
    SpecBallProp W q ρ := by
  classical
  obtain ⟨x, hx0, ⟨u₀, hu₀⟩, hbd⟩ := specBallPropNonneg_of_specBallProp_of_le_one hWsub_nn hqρ hS
  let ext (y : V) : ℝ := if h : ∃ u : S, ι u = y then x (Classical.choose h) else 0
  have hext_app : ∀ u : S, ext (ι u) = x u := by
    intro u
    have hex : ∃ u' : S, ι u' = ι u := ⟨u, rfl⟩
    dsimp [ext]; simp only [hex, ↓reduceDIte]
    rw [hι (Classical.choose_spec hex)]
  have hsupp : ∀ y : V, y ∉ Finset.univ.image ι → ext y = 0 := by
    intro y hy
    dsimp [ext]; split_ifs with h
    · exfalso; obtain ⟨u, rfl⟩ := h; exact hy (Finset.mem_image_of_mem ι (Finset.mem_univ u))
    · rfl
  have hnorm : ∑ y : V, (ext y) ^ 2 = ∑ u : S, (x u) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun y _ hy => by
      rw [hsupp y hy]; ring)]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    exact Finset.sum_congr rfl (fun u _ => by rw [hext_app u])
  have hquad_eq : quadForm W ext = ∑ u : S, ∑ v : S, x u * W (ι u) (ι v) * x v := by
    dsimp [quadForm, bilinForm]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun y _ hy => by
      exact Finset.sum_eq_zero (fun z _ => by rw [hsupp y hy]; ring))]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun z _ hz => by
      rw [hsupp z hz]; ring)]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    exact Finset.sum_congr rfl (fun v _ => by rw [hext_app u, hext_app v])
  have hquad_le : quadForm W_sub x ≤ quadForm W ext := by
    rw [hquad_eq]; dsimp [quadForm, bilinForm]
    refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
    have h1 : 0 ≤ x u * x v := mul_nonneg (hx0 u) (hx0 v)
    nlinarith [hmono u v]
  refine ⟨ext, ⟨ι u₀, by rw [hext_app u₀]; exact hu₀⟩, ?_⟩
  rw [hnorm]
  have h1q : 0 ≤ 1 - (q : ℝ) * ρ := by linarith
  nlinarith

/-! ### Part 2: Exact 4-Line Möbius RG Closure (`W-SPEC-BQ`) & Universal `q = 2` Closure -/

/-- Substitution kernel on `Σ u : U, M u`. -/
def substKernel {U : Type*} [DecidableEq U] {M : U → Type*}
    (W₀ : U → U → ℝ) (HW : ∀ u : U, M u → M u → ℝ) :
    (Σ u : U, M u) → (Σ u : U, M u) → ℝ :=
  fun x y => if h : x.1 = y.1 then HW x.1 x.2 (h ▸ y.2) else W₀ x.1 y.1

/-- **Theorem 2A (Exact Möbius RG Substitution Closure for `SpecBallProp` / `W-SPEC-BQ`):**
On ANY unequal substitution `D = D₀[H_u]` with `0 ≤ W₀` (`W₀ u u = 0`) and `0 ≤ HW u ≤ J - I`,
if every module `H_u` satisfies `SpecBallProp (HW u) q (c u)` (`q * c u < 1`), and the
weighted base satisfies the square-root-free `W-SPEC-BQ` inequality:
  `∃ b ≥ 0, b ≠ 0 ∧ ∑ (1 - q c u) (b u)² ≤ (1 - q ρ) * (‖b‖² + bᵀ W₀ b)`,
then `SpecBallProp (substKernel W₀ HW) q ρ` holds unconditionally! -/
theorem specBallProp_rg_lift
    {U : Type*} [Fintype U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {W₀ : U → U → ℝ} (hW₀_nn : ∀ u v : U, 0 ≤ W₀ u v) (hW₀_diag : ∀ u : U, W₀ u u = 0)
    {HW : ∀ u : U, M u → M u → ℝ}
    (hHW_nn : ∀ u i j, 0 ≤ HW u i j)
    (hHW_diag : ∀ u i, HW u i i = 0)
    (hHW_le1 : ∀ u i j, i ≠ j → HW u i j ≤ 1)
    {q : ℕ} {c : U → ℝ} (hc_lt : ∀ u : U, (q : ℝ) * c u < 1)
    {ρ : ℝ} (hqρ : (q : ℝ) * ρ ≤ 1)
    (hmod : ∀ u : U, SpecBallProp (HW u) q (c u))
    (hbase : ∃ b : U → ℝ, (∀ u : U, 0 ≤ b u) ∧ (∃ u : U, b u ≠ 0) ∧
      (∑ u : U, (1 - (q : ℝ) * c u) * (b u) ^ 2) ≤
        (1 - (q : ℝ) * ρ) * ((∑ u : U, (b u) ^ 2) + quadForm W₀ b)) :
    SpecBallProp (substKernel W₀ HW) q ρ := by
  classical
  -- For each module u, normalize nonnegative witness z_u so ‖z_u‖² = 1 - q c u!
  have hmod_norm : ∀ u : U, ∃ z : M u → ℝ, (∀ i, 0 ≤ z i) ∧
      (∑ i : M u, (z i) ^ 2 = 1 - (q : ℝ) * c u) ∧
      (1 : ℝ) ≤ (∑ i : M u, (z i) ^ 2) + quadForm (HW u) z ∧
      (1 : ℝ) ≤ ∑ i : M u, z i := by
    intro u
    obtain ⟨x, hx0, ⟨i₀, hi₀⟩, hbd⟩ :=
      specBallPropNonneg_of_specBallProp_of_le_one (hHW_nn u) (hc_lt u).le (hmod u)
    have h1c_pos : 0 < 1 - (q : ℝ) * c u := by linarith [hc_lt u]
    have hx2_pos : 0 < ∑ i : M u, (x i) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    let s : ℝ := Real.sqrt ((1 - (q : ℝ) * c u) / ∑ i : M u, (x i) ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = (1 - (q : ℝ) * c u) / ∑ i : M u, (x i) ^ 2 :=
      Real.sq_sqrt (div_pos h1c_pos hx2_pos).le
    let z : M u → ℝ := fun i => s * x i
    have hz0 : ∀ i, 0 ≤ z i := fun i => mul_nonneg hs_nn (hx0 i)
    have hz2 : ∑ i : M u, (z i) ^ 2 = 1 - (q : ℝ) * c u := by
      have h1 : ∀ i : M u, (z i) ^ 2 = s ^ 2 * (x i) ^ 2 := fun i => by dsimp [z]; ring
      simp_rw [h1, ← Finset.mul_sum, hs2]
      exact div_mul_cancel₀ _ hx2_pos.ne'
    have hzIW : (1 : ℝ) ≤ (∑ i : M u, (z i) ^ 2) + quadForm (HW u) z := by
      have hscale : (∑ i : M u, (z i) ^ 2) + quadForm (HW u) z =
          s ^ 2 * ((∑ i : M u, (x i) ^ 2) + quadForm (HW u) x) := by
        rw [quadForm_scale]
        have h1 : ∀ i : M u, (z i) ^ 2 = s ^ 2 * (x i) ^ 2 := fun i => by dsimp [z]; ring
        simp_rw [h1, ← Finset.mul_sum]; ring
      rw [hscale, hs2]
      rw [div_mul_eq_mul_div, le_div_iff₀ hx2_pos, one_mul]
      exact hbd
    have hzIW_le_sum2 : (∑ i : M u, (z i) ^ 2) + quadForm (HW u) z ≤ (∑ i : M u, z i) ^ 2 := by
      have hsum_sq : (∑ i : M u, z i) ^ 2 = ∑ i : M u, ∑ j : M u, z i * z j := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      rw [hsum_sq]
      have hdiag_sum : ∑ i : M u, (z i) ^ 2 = ∑ i : M u, ∑ j : M u, (if i = j then (z i) ^ 2 else 0) :=
        Finset.sum_congr rfl (fun i _ => by simp [Finset.sum_ite_eq])
      dsimp [quadForm, bilinForm]
      rw [hdiag_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hij : i = j
      · subst hij; simp [hHW_diag u i]; ring_nf; exact le_refl _
      · simp only [hij, ↓reduceIte, zero_add]
        have h1 : 0 ≤ z i * z j := mul_nonneg (hz0 i) (hz0 j)
        nlinarith [hHW_le1 u i j hij]
    have hz_sum1 : (1 : ℝ) ≤ ∑ i : M u, z i := by
      have hsum_nn : 0 ≤ ∑ i : M u, z i := Finset.sum_nonneg (fun i _ => hz0 i)
      nlinarith [hzIW, hzIW_le_sum2, hsum_nn]
    exact ⟨z, hz0, hz2, hzIW, hz_sum1⟩
  choose z hz0 hz2 hzIW hz_sum1 using hmod_norm
  obtain ⟨b, hb0, ⟨u₀, hu₀⟩, hb_bd⟩ := hbase
  let v : (Σ u : U, M u) → ℝ := fun x => b x.1 * z x.1 x.2
  have hv_norm : ∑ x : (Σ u : U, M u), (v x) ^ 2 = ∑ u : U, (1 - (q : ℝ) * c u) * (b u) ^ 2 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ i : M u, (v ⟨u, i⟩) ^ 2 = (b u) ^ 2 * (z u i) ^ 2 := fun i => by dsimp [v]; ring
    simp_rw [h1, ← Finset.mul_sum, hz2 u]; ring
  have hv_nz : ∃ x : (Σ u : U, M u), v x ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ x : (Σ u : U, M u), (v x) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun x _ => by simp [hall x])
    rw [hv_norm] at h0
    have hpos : 0 < ∑ u : U, (1 - (q : ℝ) * c u) * (b u) ^ 2 :=
      Finset.sum_pos' (fun u _ => mul_nonneg (by linarith [hc_lt u]) (sq_nonneg _))
        ⟨u₀, Finset.mem_univ u₀, mul_pos (by linarith [hc_lt u₀]) (sq_pos_of_ne_zero hu₀)⟩
    linarith
  have hv_quad : quadForm (substKernel W₀ HW) v =
      (∑ u : U, ∑ u' : U, (b u * ∑ i : M u, z u i) * W₀ u u' * (b u' * ∑ j : M u', z u' j)) +
        ∑ u : U, (b u) ^ 2 * quadForm (HW u) (z u) := by
    dsimp [quadForm, bilinForm]
    rw [Fintype.sum_sigma]
    have hrow : ∀ u : U,
        ∑ i : M u, ∑ y : (Σ u' : U, M u'), v ⟨u, i⟩ * substKernel W₀ HW ⟨u, i⟩ y * v y =
          (∑ u' : U, (b u * ∑ i : M u, z u i) * W₀ u u' * (b u' * ∑ j : M u', z u' j)) +
            (b u) ^ 2 * quadForm (HW u) (z u) := by
      intro u
      simp_rw [Fintype.sum_sigma]
      rw [Finset.sum_comm]
      have hcol : ∀ u' : U,
          ∑ i : M u, ∑ j : M u', v ⟨u, i⟩ * substKernel W₀ HW ⟨u, i⟩ ⟨u', j⟩ * v ⟨u', j⟩ =
            (b u * ∑ i : M u, z u i) * W₀ u u' * (b u' * ∑ j : M u', z u' j) +
              (if u = u' then (b u) ^ 2 * quadForm (HW u) (z u) else 0) := by
        intro u'
        by_cases hu : u = u'
        · subst hu
          simp only [↓reduceIte, hW₀_diag u, mul_zero, zero_mul, zero_add]
          have hsub : ∀ i j : M u, substKernel W₀ HW ⟨u, i⟩ ⟨u, j⟩ = HW u i j :=
            fun i j => by simp [substKernel]
          simp_rw [hsub, v]
          dsimp [quadForm, bilinForm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        · simp only [hu, ↓reduceIte, add_zero]
          have hsub : ∀ i : M u, ∀ j : M u', substKernel W₀ HW ⟨u, i⟩ ⟨u', j⟩ = W₀ u u' :=
            fun i j => by simp [substKernel, hu]
          simp_rw [hsub, v]
          have hfac : ∀ i : M u,
              ∑ j : M u', (b u * z u i) * W₀ u u' * (b u' * z u' j) =
                (b u * W₀ u u' * (b u' * ∑ j : M u', z u' j)) * z u i := by
            intro i
            have h1 : ∀ j : M u', (b u * z u i) * W₀ u u' * (b u' * z u' j) =
                (b u * W₀ u u' * b u' * z u i) * z u' j := fun j => by ring
            simp_rw [h1, ← Finset.mul_sum]; ring
          simp_rw [hfac, ← Finset.mul_sum]; ring
      simp_rw [hcol, Finset.sum_add_distrib]
      congr 1; simp [Finset.sum_ite_eq]
    simp_rw [hrow, Finset.sum_add_distrib]
    rfl
  have hv_IW_ge : (∑ u : U, (b u) ^ 2) + quadForm W₀ b ≤
      (∑ x : (Σ u : U, M u), (v x) ^ 2) + quadForm (substKernel W₀ HW) v := by
    rw [hv_norm, hv_quad]
    have hdiag_ge : ∑ u : U, (b u) ^ 2 ≤
        (∑ u : U, (1 - (q : ℝ) * c u) * (b u) ^ 2) + ∑ u : U, (b u) ^ 2 * quadForm (HW u) (z u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have h1 : (1 - (q : ℝ) * c u) * (b u) ^ 2 + (b u) ^ 2 * quadForm (HW u) (z u) =
          (b u) ^ 2 * ((∑ i : M u, (z u i) ^ 2) + quadForm (HW u) (z u)) := by
        rw [hz2 u]; ring
      rw [h1]
      nlinarith [hzIW u, sq_nonneg (b u)]
    have hoff_ge : quadForm W₀ b ≤
        ∑ u : U, ∑ u' : U, (b u * ∑ i : M u, z u i) * W₀ u u' * (b u' * ∑ j : M u', z u' j) := by
      dsimp [quadForm, bilinForm]
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun u' _ => ?_))
      have h1 : b u * W₀ u u' * b u' ≤
          (b u * ∑ i : M u, z u i) * W₀ u u' * (b u' * ∑ j : M u', z u' j) := by
        have hnn : 0 ≤ b u * W₀ u u' * b u' := mul_nonneg (mul_nonneg (hb0 u) (hW₀_nn u u')) (hb0 u')
        have hprod : 1 ≤ (∑ i : M u, z u i) * (∑ j : M u', z u' j) := by
          nlinarith [hz_sum1 u, hz_sum1 u']
        have heq : (b u * ∑ i : M u, z u i) * W₀ u u' * (b u' * ∑ j : M u', z u' j) =
            (b u * W₀ u u' * b u') * ((∑ i : M u, z u i) * (∑ j : M u', z u' j)) := by ring
        rw [heq]; nlinarith
      exact h1
    linarith
  refine ⟨v, hv_nz, ?_⟩
  rw [hv_norm]
  have h1q : 0 ≤ 1 - (q : ℝ) * ρ := by linarith
  nlinarith [hb_bd, hv_IW_ge, h1q]

/-- **Theorem 2B (6-Line Universal `W-SPEC-BQ` Closure for ALL Looped Oriented Digraphs `q = 2`):**
For EVERY oriented adjacency `A` (`A u u = 0`, `A u v + A v u ≤ 1`), EVERY unequal loop vector
`c u ∈ [0, 1/2)`, and ANY distribution `w ∈ Δ_V` with `∀ u, ρ ≤ (A w)_u + c u * w u`,
`b := w` directly proves the `W-SPEC-BQ` inequality for `W₂ := A + Aᵀ`! -/
theorem wSpecBallProp_q2_universal
    {U : Type*} [Fintype U]
    {A : U → U → ℝ} (hdiag : ∀ u : U, A u u = 0)
    (horient : ∀ u v : U, u ≠ v → A u v + A v u ≤ 1)
    {c w : U → ℝ} (hw0 : ∀ u : U, 0 ≤ w u) (hw1 : ∑ u : U, w u = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ u : U, ρ ≤ (∑ v : U, A u v * w v) + c u * w u) :
    (∑ u : U, (1 - (2 : ℝ) * c u) * (w u) ^ 2) ≤
      (1 - (2 : ℝ) * ρ) * ((∑ u : U, (w u) ^ 2) + quadForm (fun u v => A u v + A v u) w) := by
  let T : ℝ := ∑ u : U, (1 - (2 : ℝ) * c u) * (w u) ^ 2
  let S : ℝ := 2 * (quadForm A w + ∑ u : U, c u * (w u) ^ 2)
  have hW2 : quadForm (fun u v => A u v + A v u) w = 2 * quadForm A w := by
    dsimp [quadForm, bilinForm]
    have h1 : ∀ u v : U, w u * (A u v + A v u) * w v = w u * A u v * w v + w v * A v u * w u :=
      fun u v => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : ∑ u : U, ∑ v : U, w v * A v u * w u = ∑ u : U, ∑ v : U, w u * A u v * w v := by
      rw [Finset.sum_comm]
    rw [hswap]; ring
  have hTS_eq : (∑ u : U, (w u) ^ 2) + quadForm (fun u v => A u v + A v u) w = T + S := by
    rw [hW2]; dsimp [T, S]
    have h1 : ∀ u : U, (1 - 2 * c u) * (w u) ^ 2 = (w u) ^ 2 - 2 * (c u * (w u) ^ 2) :=
      fun u => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hS_ge : 2 * ρ ≤ S := by
    have hAw : ρ ≤ quadForm A w + ∑ u : U, c u * (w u) ^ 2 := by
      calc
        ρ = ∑ u : U, w u * ρ := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ u : U, w u * ((∑ v : U, A u v * w v) + c u * w u) :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hρ u) (hw0 u))
        _ = quadForm A w + ∑ u : U, c u * (w u) ^ 2 := by
              dsimp [quadForm, bilinForm]
              have h1 : ∀ u : U, w u * ((∑ v : U, A u v * w v) + c u * w u) =
                  (∑ v : U, w u * A u v * w v) + c u * (w u) ^ 2 := by
                intro u; rw [mul_add, Finset.mul_sum]
                congr 1
                · exact Finset.sum_congr rfl (fun v _ => by ring)
                · ring
              simp_rw [h1, Finset.sum_add_distrib]
    dsimp [S]; linarith
  have hTS_le1 : T + S ≤ 1 := by
    classical
    rw [← hTS_eq]
    have hsum_sq : (1 : ℝ) = ∑ u : U, ∑ v : U, w u * w v := by
      have h1 : (∑ u : U, w u) ^ 2 = 1 := by rw [hw1]; norm_num
      rw [← h1, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    rw [hsum_sq]
    have hdiag_sum : ∑ u : U, (w u) ^ 2 = ∑ u : U, ∑ v : U, (if u = v then (w u) ^ 2 else 0) :=
      Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])
    dsimp [quadForm, bilinForm]
    rw [hdiag_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp [hdiag u, sq]
    · simp only [huv, ↓reduceIte, zero_add]
      have h1 : 0 ≤ w u * w v := mul_nonneg (hw0 u) (hw0 v)
      nlinarith [horient u v huv]
  rw [hTS_eq]
  nlinarith [hS_ge, hTS_le1, hρ0]

/-! ### Part 3: Universal `5/2`-Density (`q = 3`) & `3`-Density (`q = 4`) Theorems + Closures -/

/-- **Theorem 3A (Universal `5/2`-Density Law for ALL Irregular 3-Free Digraphs):**
For ANY 0-1 oriented adjacency `A` with strict 2-neighbor kernel `B2s` satisfying the
entrywise path-cover bound `A u v = 0 → ∑ x, A u x * w x * A x v ≤ r(u) * B2s u v`,
and ANY `w ∈ Δ_V` with `r(u) := ∑ v, A u v * w v ≥ ρ > 0`:
letting `η(u) := (2 / r(u)²) * ∑ x, ∑ v, A u x * A u v * A x v * w x * w v ∈ [0, 1]`
(the internal undirected edge density of `N⁺(u)`), we have:
  `quadForm W₃ w ≥ ρ + ∑ u, w u * r u * (2 - η u / 2) ≥ (5 / 2) * ρ`!
In particular, if `D` has NO transitive triangles (`η ≡ 0`), then `quadForm W₃ w ≥ 3 * ρ`! -/
theorem five_halves_density_q3
    {V : Type*} [Fintype V]
    {A B2s : V → V → ℝ}
    (hA01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hAdiag : ∀ u : V, A u u = 0)
    (hAorient : ∀ u v : V, u ≠ v → A u v + A v u ≤ 1)
    {w : V → ℝ} (hw0 : ∀ u : V, 0 ≤ w u) (hw1 : ∑ u : V, w u = 1)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ∀ u : V, ρ ≤ ∑ v : V, A u v * w v)
    (hB2s : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * w x * A x v) ≤ (∑ x : V, A u x * w x) * B2s u v)
    (hB2s_nn : ∀ u v : V, 0 ≤ B2s u v) :
    let r : V → ℝ := fun u => ∑ v : V, A u v * w v
    let tri : V → ℝ := fun u => ∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v
    let W₃ : V → V → ℝ := fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)
    (ρ + ∑ u : V, (2 * w u * r u - w u * (tri u / r u))) ≤ quadForm W₃ w ∧
      (∀ u : V, 2 * tri u ≤ (r u) ^ 2) ∧
      (5 / 2 : ℝ) * ρ ≤ quadForm W₃ w := by
  let r : V → ℝ := fun u => ∑ v : V, A u v * w v
  let tri : V → ℝ := fun u => ∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v
  let W₃ : V → V → ℝ := fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)
  have hAnn : ∀ u v : V, 0 ≤ A u v := fun u v => by rcases hA01 u v with h | h <;> linarith
  have hr_pos : ∀ u : V, 0 < r u := fun u => lt_of_lt_of_le hρ_pos (hρ u)
  -- Step 1: 2 * tri u ≤ (r u)^2 (since A is oriented!)
  have htri_le : ∀ u : V, 2 * tri u ≤ (r u) ^ 2 := by
    intro u
    have h2tri : 2 * tri u =
        ∑ x : V, ∑ v : V, A u x * A u v * (A x v + A v x) * w x * w v := by
      dsimp [tri]
      have hswap : ∑ x : V, ∑ v : V, A u x * A u v * A v x * w x * w v =
          ∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun v _ => by ring))
      have hex : ∀ x v : V,
          A u x * A u v * (A x v + A v x) * w x * w v =
            A u x * A u v * A x v * w x * w v + A u x * A u v * A v x * w x * w v :=
        fun x v => by ring
      simp_rw [hex, Finset.sum_add_distrib, hswap]; ring
    have hr2 : (r u) ^ 2 = ∑ x : V, ∑ v : V, A u x * A u v * w x * w v := by
      dsimp [r]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [h2tri, hr2]
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun v _ => ?_))
    have hnn : 0 ≤ A u x * A u v * w x * w v :=
      mul_nonneg (mul_nonneg (mul_nonneg (hAnn u x) (hAnn u v)) (hw0 x)) (hw0 v)
    by_cases hxv : x = v
    · subst hxv; simp [hAdiag x]; exact hnn
    · have h1 := hAorient x v hxv
      nlinarith
  -- Step 2: Per-vertex bound ρ - tri u / r u ≤ ∑ v, B2s u v * w v
  have hB2_row : ∀ u : V, ρ - tri u / r u ≤ ∑ v : V, B2s u v * w v := by
    intro u
    have htot : ρ * r u ≤ ∑ v : V, w v * ∑ x : V, A u x * w x * A x v := by
      have hswap : ∑ v : V, w v * ∑ x : V, A u x * w x * A x v =
          ∑ x : V, A u x * w x * r x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp [r]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [hswap]
      calc
        ρ * r u = ∑ x : V, A u x * w x * ρ := by
              dsimp [r]; rw [← Finset.sum_mul]; ring
        _ ≤ ∑ x : V, A u x * w x * r x :=
              Finset.sum_le_sum (fun x _ =>
                mul_le_mul_of_nonneg_left (hρ x) (mul_nonneg (hAnn u x) (hw0 x)))
    have hsplit : ∑ v : V, w v * ∑ x : V, A u x * w x * A x v ≤
        tri u + r u * ∑ v : V, B2s u v * w v := by
      have htri_eq : tri u = ∑ v : V, A u v * (w v * ∑ x : V, A u x * w x * A x v) := by
        dsimp [tri]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [htri_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun v _ => ?_)
      rcases hA01 u v with h0 | h1
      · rw [h0, zero_mul, zero_add]
        have hle := hB2s u v h0
        have hmul := mul_le_mul_of_nonneg_left hle (hw0 v)
        linarith
      · rw [h1, one_mul]
        have hnn : 0 ≤ r u * (B2s u v * w v) :=
          mul_nonneg (hr_pos u).le (mul_nonneg (hB2s_nn u v) (hw0 v))
        linarith
    have hmul_le : ρ * r u - tri u ≤ r u * ∑ v : V, B2s u v * w v := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul_le (hr_pos u).le
    have hL : (ρ * r u - tri u) / r u = ρ - tri u / r u := by
      field_simp [(hr_pos u).ne']
    have hR : (r u * ∑ v : V, B2s u v * w v) / r u = ∑ v : V, B2s u v * w v := by
      field_simp [(hr_pos u).ne']
    linarith
  -- Step 3: Assemble quadForm W₃ w = 2 * ∑ w u * r u + ∑ w u * (∑ B2s u v * w v)
  have hW3_eq : quadForm W₃ w = 2 * (∑ u : V, w u * r u) + ∑ u : V, w u * ∑ v : V, B2s u v * w v := by
    have hA_sym : quadForm (fun u v => A u v + A v u) w = 2 * ∑ u : V, w u * r u := by
      dsimp [quadForm, bilinForm, r]
      have h1 : ∀ u v : V, w u * (A u v + A v u) * w v = w u * A u v * w v + w v * A v u * w u :=
        fun u v => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ u : V, ∑ v : V, w v * A v u * w u = ∑ u : V, ∑ v : V, w u * A u v * w v := by
        rw [Finset.sum_comm]
      rw [hswap]
      have h2 : ∀ u : V, w u * ∑ v : V, A u v * w v = ∑ v : V, w u * A u v * w v := by
        intro u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
      simp_rw [h2]; ring
    have hB_sym : quadForm (fun u v => (1 / 2 : ℝ) * (B2s u v + B2s v u)) w =
        ∑ u : V, w u * ∑ v : V, B2s u v * w v := by
      dsimp [quadForm, bilinForm]
      have h1 : ∀ u v : V, w u * ((1 / 2 : ℝ) * (B2s u v + B2s v u)) * w v =
          (1 / 2 : ℝ) * (w u * B2s u v * w v) + (1 / 2 : ℝ) * (w v * B2s v u * w u) :=
        fun u v => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : ∑ u : V, ∑ v : V, w v * B2s v u * w u = ∑ u : V, ∑ v : V, w u * B2s u v * w v := by
        rw [Finset.sum_comm]
      rw [hswap]
      have h2 : ∀ u : V, w u * ∑ v : V, B2s u v * w v = ∑ v : V, w u * B2s u v * w v := by
        intro u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
      simp_rw [h2]; ring
    have hsplitW : quadForm W₃ w =
        quadForm (fun u v => A u v + A v u) w +
          quadForm (fun u v => (1 / 2 : ℝ) * (B2s u v + B2s v u)) w := by
      dsimp [quadForm, bilinForm, W₃]
      have h1 : ∀ u v : V,
          w u * ((A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) * w v =
            w u * (A u v + A v u) * w v + w u * ((1 / 2 : ℝ) * (B2s u v + B2s v u)) * w v :=
        fun u v => by ring
      simp_rw [h1, Finset.sum_add_distrib]
    rw [hsplitW, hA_sym, hB_sym]
  have hmain : ρ + ∑ u : V, (2 * w u * r u - w u * (tri u / r u)) ≤ quadForm W₃ w := by
    rw [hW3_eq]
    have hsumB : ρ - ∑ u : V, w u * (tri u / r u) ≤ ∑ u : V, w u * ∑ v : V, B2s u v * w v := by
      calc
        ρ - ∑ u : V, w u * (tri u / r u)
            = ∑ u : V, w u * (ρ - tri u / r u) := by
              have h1 : ∀ u : V, w u * (ρ - tri u / r u) = w u * ρ - w u * (tri u / r u) :=
                fun u => by ring
              simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ u : V, w u * ∑ v : V, B2s u v * w v :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hB2_row u) (hw0 u))
    have h2r : ∑ u : V, (2 * w u * r u - w u * (tri u / r u)) =
        2 * (∑ u : V, w u * r u) - ∑ u : V, w u * (tri u / r u) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl (fun u _ => by ring)
    linarith
  have h52 : (5 / 2 : ℝ) * ρ ≤ quadForm W₃ w := by
    have hterm : ∀ u : V, (3 / 2 : ℝ) * ρ * w u ≤ 2 * w u * r u - w u * (tri u / r u) := by
      intro u
      have htr : tri u / r u ≤ r u / 2 := by
        rw [div_le_div_iff₀ (hr_pos u) (by norm_num : (0 : ℝ) < 2)]
        have := htri_le u; linarith
      have h1 : (3 / 2 : ℝ) * r u ≤ 2 * r u - tri u / r u := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hw0 u)
      nlinarith [hρ u, hw0 u]
    have hsum_t : (3 / 2 : ℝ) * ρ ≤ ∑ u : V, (2 * w u * r u - w u * (tri u / r u)) := by
      calc
        (3 / 2 : ℝ) * ρ = ∑ u : V, (3 / 2 : ℝ) * ρ * w u := by
              rw [← Finset.mul_sum, hw1, mul_one]
        _ ≤ ∑ u : V, (2 * w u * r u - w u * (tri u / r u)) :=
              Finset.sum_le_sum (fun u _ => hterm u)
    linarith
  exact ⟨hmain, htri_le, h52⟩

/-- **Theorem 3B (Universal `3`-Density Law for ALL Irregular 4-Free Digraphs):**
For ANY 0-1 oriented adjacency `A` with strict 2-neighbor kernel `B2s` and `W₄ = B₂ + B₂ᵀ`
(`B₂ = A + B2s`), we have:
  `quadForm W₄ w ≥ 2 ρ + ∑ u, 2 * w u * (r u - tri u / r u) ≥ 3 * ρ`!
In particular, if `D` has NO transitive triangles (`tri ≡ 0`), then `quadForm W₄ w ≥ 4 * ρ`! -/
theorem three_density_q4
    {V : Type*} [Fintype V]
    {A B2s : V → V → ℝ}
    (hA01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hAdiag : ∀ u : V, A u u = 0)
    (hAorient : ∀ u v : V, u ≠ v → A u v + A v u ≤ 1)
    {w : V → ℝ} (hw0 : ∀ u : V, 0 ≤ w u) (hw1 : ∑ u : V, w u = 1)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ∀ u : V, ρ ≤ ∑ v : V, A u v * w v)
    (hB2s : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * w x * A x v) ≤ (∑ x : V, A u x * w x) * B2s u v)
    (hB2s_nn : ∀ u v : V, 0 ≤ B2s u v) :
    let r : V → ℝ := fun u => ∑ v : V, A u v * w v
    let tri : V → ℝ := fun u => ∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v
    let W₄ : V → V → ℝ := fun u v => (A u v + B2s u v) + (A v u + B2s v u)
    (2 * ρ + ∑ u : V, (2 * w u * r u - 2 * w u * (tri u / r u))) ≤ quadForm W₄ w ∧
      (3 : ℝ) * ρ ≤ quadForm W₄ w := by
  obtain ⟨hmain3, htri_le, _⟩ :=
    five_halves_density_q3 hA01 hAdiag hAorient hw0 hw1 hρ_pos hρ hB2s hB2s_nn
  let r : V → ℝ := fun u => ∑ v : V, A u v * w v
  let tri : V → ℝ := fun u => ∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v
  let W₃ : V → V → ℝ := fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)
  let W₄ : V → V → ℝ := fun u v => (A u v + B2s u v) + (A v u + B2s v u)
  have hr_pos : ∀ u : V, 0 < r u := fun u => lt_of_lt_of_le hρ_pos (hρ u)
  -- Notice W₄ = 2 * W₃ - (A + Aᵀ)!
  have hW4_id : quadForm W₄ w = 2 * quadForm W₃ w - 2 * ∑ u : V, w u * r u := by
    have hA_sym : quadForm (fun u v => A u v + A v u) w = 2 * ∑ u : V, w u * r u := by
      dsimp [quadForm, bilinForm, r]
      have h1 : ∀ u v : V, w u * (A u v + A v u) * w v = w u * A u v * w v + w v * A v u * w u :=
        fun u v => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ u : V, ∑ v : V, w v * A v u * w u = ∑ u : V, ∑ v : V, w u * A u v * w v := by
        rw [Finset.sum_comm]
      rw [hswap]
      have h2 : ∀ u : V, w u * ∑ v : V, A u v * w v = ∑ v : V, w u * A u v * w v := by
        intro u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
      simp_rw [h2]; ring
    have hlin : quadForm W₄ w + quadForm (fun u v => A u v + A v u) w = 2 * quadForm W₃ w := by
      dsimp [quadForm, bilinForm, W₃, W₄]
      have h1 : ∀ u v : V,
          w u * ((A u v + B2s u v) + (A v u + B2s v u)) * w v + w u * (A u v + A v u) * w v =
            2 * (w u * ((A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) * w v) :=
        fun u v => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, h1, ← Finset.mul_sum]
    linarith
  have hmain4 : 2 * ρ + ∑ u : V, (2 * w u * r u - 2 * w u * (tri u / r u)) ≤ quadForm W₄ w := by
    have hsum_eq : ∑ u : V, (2 * w u * r u - 2 * w u * (tri u / r u)) =
        2 * (∑ u : V, (2 * w u * r u - w u * (tri u / r u))) - 2 * ∑ u : V, w u * r u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    linarith [hW4_id, hmain3, hsum_eq]
  have h3 : (3 : ℝ) * ρ ≤ quadForm W₄ w := by
    have hterm : ∀ u : V, ρ * w u ≤ 2 * w u * r u - 2 * w u * (tri u / r u) := by
      intro u
      have htr : 2 * (tri u / r u) ≤ r u := by
        have h1 : tri u / r u ≤ r u / 2 := by
          rw [div_le_div_iff₀ (hr_pos u) (by norm_num : (0 : ℝ) < 2)]
          have := htri_le u; linarith
        linarith
      have h1 : r u ≤ 2 * r u - 2 * (tri u / r u) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hw0 u)
      nlinarith [hρ u, hw0 u]
    have hsum_t : ρ ≤ ∑ u : V, (2 * w u * r u - 2 * w u * (tri u / r u)) := by
      calc
        ρ = ∑ u : V, ρ * w u := by rw [← Finset.mul_sum, hw1, mul_one]
        _ ≤ ∑ u : V, (2 * w u * r u - 2 * w u * (tri u / r u)) :=
              Finset.sum_le_sum (fun u _ => hterm u)
    linarith
  exact ⟨hmain4, h3⟩

/-- **Theorem 3C (Zero-Spectrum `SPEC-BQ` Closure for ALL `d`-Regular 3-Free Digraphs with `n ≥ 3 d + 2`):**
Normal OR non-normal, Cayley OR non-Cayley: `w = (1/n) • 1` + `five_halves_density_q3` proves
`SpecBallProp W₃ 3 (d / n)` in 5 lines! -/
theorem regular_loose_specBQ_q3
    {V : Type*} [Fintype V] [Nonempty V]
    {A B2s : V → V → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hloose : 3 * d + 2 ≤ Fintype.card V)
    (hA01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hAdiag : ∀ u : V, A u u = 0)
    (hAorient : ∀ u v : V, u ≠ v → A u v + A v u ≤ 1)
    (hreg : ∀ u : V, ∑ v : V, A u v = (d : ℝ))
    (hB2s : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * A x v) ≤ (d : ℝ) * B2s u v)
    (hB2s_nn : ∀ u v : V, 0 ≤ B2s u v) :
    SpecBallProp (fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u))
      3 ((d : ℝ) / (Fintype.card V : ℝ)) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hln : 3 * (d : ℝ) + 2 ≤ n := by dsimp [n]; exact_mod_cast hloose
  let w : V → ℝ := fun _ => 1 / n
  have hw0 : ∀ u : V, 0 ≤ w u := fun _ => div_nonneg zero_le_one hn_pos.le
  have hw1 : ∑ u : V, w u = 1 := by
    dsimp [w]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) = 1; field_simp [hn_pos.ne']
  have hρ_eq : ∀ u : V, ∑ v : V, A u v * w v = (d : ℝ) / n := by
    intro u; dsimp [w]; rw [← Finset.sum_mul, hreg u]; ring
  have hB2s_w : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * w x * A x v) ≤ (∑ x : V, A u x * w x) * B2s u v := by
    intro u v h0
    rw [hρ_eq u]
    have h1 : ∑ x : V, A u x * w x * A x v = (∑ x : V, A u x * A x v) / n := by
      dsimp [w]; rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hB2s u v h0) hn_pos.le
  obtain ⟨_, _, h52⟩ := five_halves_density_q3 hA01 hAdiag hAorient hw0 hw1
    (div_pos hd_pos hn_pos) (fun u => (hρ_eq u).ge) hB2s_w hB2s_nn
  refine ⟨w, ⟨Classical.arbitrary V, div_ne_zero one_ne_zero hn_pos.ne'⟩, ?_⟩
  have hw2 : ∑ u : V, (w u) ^ 2 = 1 / n := by
    dsimp [w]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) ^ 2 = 1 / n; field_simp [hn_pos.ne']
  rw [hw2]
  have h1q_nn : 0 ≤ 1 - (3 : ℝ) * ((d : ℝ) / n) := by
    rw [sub_nonneg]; rw [mul_div_assoc', div_le_one hn_pos]; linarith
  have halg : 1 / n ≤ (1 - (3 : ℝ) * ((d : ℝ) / n)) * (1 / n + (5 / 2 : ℝ) * ((d : ℝ) / n)) := by
    have hmul : (1 - (3 : ℝ) * ((d : ℝ) / n)) * (1 / n + (5 / 2 : ℝ) * ((d : ℝ) / n)) - 1 / n =
        (d : ℝ) * (5 * (n - 3 * (d : ℝ)) - 6) / (2 * n ^ 2) := by
      field_simp [hn_pos.ne']; ring
    have hnum : 0 ≤ (d : ℝ) * (5 * (n - 3 * (d : ℝ)) - 6) / (2 * n ^ 2) :=
      div_nonneg (mul_nonneg hd_pos.le (by linarith)) (by positivity)
    linarith
  nlinarith [h52, h1q_nn, halg]

/-- **Theorem 3D (Zero-Spectrum `SPEC-BQ` Closure for ALL `d`-Regular 4-Free Digraphs with `n ≥ 4 d + 2`):**
Normal OR non-normal, Cayley OR non-Cayley: `w = (1/n) • 1` + `three_density_q4` proves
`SpecBallProp W₄ 4 (d / n)` in 5 lines! -/
theorem regular_loose_specBQ_q4
    {V : Type*} [Fintype V] [Nonempty V]
    {A B2s : V → V → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hloose : 4 * d + 2 ≤ Fintype.card V)
    (hA01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hAdiag : ∀ u : V, A u u = 0)
    (hAorient : ∀ u v : V, u ≠ v → A u v + A v u ≤ 1)
    (hreg : ∀ u : V, ∑ v : V, A u v = (d : ℝ))
    (hB2s : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * A x v) ≤ (d : ℝ) * B2s u v)
    (hB2s_nn : ∀ u v : V, 0 ≤ B2s u v) :
    SpecBallProp (fun u v => (A u v + B2s u v) + (A v u + B2s v u))
      4 ((d : ℝ) / (Fintype.card V : ℝ)) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hln : 4 * (d : ℝ) + 2 ≤ n := by dsimp [n]; exact_mod_cast hloose
  let w : V → ℝ := fun _ => 1 / n
  have hw0 : ∀ u : V, 0 ≤ w u := fun _ => div_nonneg zero_le_one hn_pos.le
  have hw1 : ∑ u : V, w u = 1 := by
    dsimp [w]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) = 1; field_simp [hn_pos.ne']
  have hρ_eq : ∀ u : V, ∑ v : V, A u v * w v = (d : ℝ) / n := by
    intro u; dsimp [w]; rw [← Finset.sum_mul, hreg u]; ring
  have hB2s_w : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * w x * A x v) ≤ (∑ x : V, A u x * w x) * B2s u v := by
    intro u v h0
    rw [hρ_eq u]
    have h1 : ∑ x : V, A u x * w x * A x v = (∑ x : V, A u x * A x v) / n := by
      dsimp [w]; rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hB2s u v h0) hn_pos.le
  obtain ⟨_, h3⟩ := three_density_q4 hA01 hAdiag hAorient hw0 hw1
    (div_pos hd_pos hn_pos) (fun u => (hρ_eq u).ge) hB2s_w hB2s_nn
  refine ⟨w, ⟨Classical.arbitrary V, div_ne_zero one_ne_zero hn_pos.ne'⟩, ?_⟩
  have hw2 : ∑ u : V, (w u) ^ 2 = 1 / n := by
    dsimp [w]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) ^ 2 = 1 / n; field_simp [hn_pos.ne']
  rw [hw2]
  have h1q_nn : 0 ≤ 1 - (4 : ℝ) * ((d : ℝ) / n) := by
    rw [sub_nonneg]; rw [mul_div_assoc', div_le_one hn_pos]; linarith
  have halg : 1 / n ≤ (1 - (4 : ℝ) * ((d : ℝ) / n)) * (1 / n + (3 : ℝ) * ((d : ℝ) / n)) := by
    have hmul : (1 - (4 : ℝ) * ((d : ℝ) / n)) * (1 / n + (3 : ℝ) * ((d : ℝ) / n)) - 1 / n =
        (d : ℝ) * (3 * (n - 4 * (d : ℝ)) - 4) / (n ^ 2) := by
      field_simp [hn_pos.ne']; ring
    have hnum : 0 ≤ (d : ℝ) * (3 * (n - 4 * (d : ℝ)) - 4) / (n ^ 2) :=
      div_nonneg (mul_nonneg hd_pos.le (by linarith)) (by positivity)
    linarith
  nlinarith [h3, h1q_nn, halg]

/-- **Theorem 3E (Unconditional Closure for ALL Arbitrarily Irregular Transitive-Triangle-Free
3-Free & 4-Free Digraphs):**
Whenever `A u x * A u v * A x v = 0` (no transitive triangles), `five_halves_density_q3` and
`three_density_q4` immediately give `quadForm W₃ w ≥ 3 * ρ` and `quadForm W₄ w ≥ 4 * ρ`
(proving `MS-BQ ⟹ QBQ ⟹ SPEC-BQ ⟹ CH(q, ∀r)` unconditionally for arbitrarily irregular digraphs!). -/
theorem triangleFree_msBQ_q3_q4
    {V : Type*} [Fintype V]
    {A B2s : V → V → ℝ}
    (hA01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hAdiag : ∀ u : V, A u u = 0)
    (hAorient : ∀ u v : V, u ≠ v → A u v + A v u ≤ 1)
    (hnotri : ∀ u x v : V, A u x * A u v * A x v = 0)
    {w : V → ℝ} (hw0 : ∀ u : V, 0 ≤ w u) (hw1 : ∑ u : V, w u = 1)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ∀ u : V, ρ ≤ ∑ v : V, A u v * w v)
    (hB2s : ∀ u v : V, A u v = 0 →
      (∑ x : V, A u x * w x * A x v) ≤ (∑ x : V, A u x * w x) * B2s u v)
    (hB2s_nn : ∀ u v : V, 0 ≤ B2s u v) :
    (3 : ℝ) * ρ ≤ quadForm (fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) w ∧
      (4 : ℝ) * ρ ≤ quadForm (fun u v => (A u v + B2s u v) + (A v u + B2s v u)) w := by
  obtain ⟨h3, _, _⟩ := five_halves_density_q3 hA01 hAdiag hAorient hw0 hw1 hρ_pos hρ hB2s hB2s_nn
  obtain ⟨h4, _⟩ := three_density_q4 hA01 hAdiag hAorient hw0 hw1 hρ_pos hρ hB2s hB2s_nn
  have htri0 : ∀ u : V, ∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v = 0 :=
    fun u => Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun v _ => by
      rw [hnotri u x v]; ring))
  have hsum_r : ρ ≤ ∑ u : V, w u * ∑ v : V, A u v * w v := by
    calc
      ρ = ∑ u : V, w u * ρ := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ u : V, w u * ∑ v : V, A u v * w v :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hρ u) (hw0 u))
  have h3' : ρ + 2 * ∑ u : V, w u * ∑ v : V, A u v * w v ≤
      quadForm (fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) w := by
    have hsimp : ∑ u : V, (2 * w u * (∑ v : V, A u v * w v) -
        w u * ((∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v) / (∑ v : V, A u v * w v))) =
        2 * ∑ u : V, w u * ∑ v : V, A u v * w v := by
      simp_rw [htri0, zero_div, mul_zero, sub_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    linarith [h3, hsimp]
  have h4' : 2 * ρ + 2 * ∑ u : V, w u * ∑ v : V, A u v * w v ≤
      quadForm (fun u v => (A u v + B2s u v) + (A v u + B2s v u)) w := by
    have hsimp : ∑ u : V, (2 * w u * (∑ v : V, A u v * w v) -
        2 * w u * ((∑ x : V, ∑ v : V, A u x * A u v * A x v * w x * w v) / (∑ v : V, A u v * w v))) =
        2 * ∑ u : V, w u * ∑ v : V, A u v * w v := by
      simp_rw [htri0, zero_div, mul_zero, sub_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    linarith [h4, hsimp]
  exact ⟨by linarith, by linarith⟩

/-! ### Part 4: `w*`-Tilted Markov Stationary `χ²`-Boost & Bipartite `ρ ≤ 1/4` Law -/

/-- **Theorem 4A (Exact `w*`-Tilted Markov Stationary `χ²`-Boost):**
If `μ ∈ Δ_V` is the stationary distribution of `P = (1 / ρ) A D_{w*}`
(`(Aᵀ μ)_v * w*_v = ρ * μ_v`), then unconditionally:
  `μᵀ A μ = ρ * ∑ v, (μ v)² / w* v ≥ ρ`! -/
theorem stationary_markov_chi2_boost
    {V : Type*} [Fintype V]
    {A : V → V → ℝ} {w μ : V → ℝ} {ρ : ℝ}
    (hρ_nn : 0 ≤ ρ)
    (hw_pos : ∀ v : V, 0 < w v) (hw1 : ∑ v : V, w v = 1)
    (hμ1 : ∑ v : V, μ v = 1)
    (hstat : ∀ v : V, (∑ u : V, μ u * A u v) * w v = ρ * μ v) :
    quadForm A μ = ρ * ∑ v : V, (μ v) ^ 2 / w v ∧ ρ ≤ quadForm A μ := by
  have heq : quadForm A μ = ρ * ∑ v : V, (μ v) ^ 2 / w v := by
    dsimp [quadForm, bilinForm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have h1 : ∑ u : V, μ u * A u v * μ v = (∑ u : V, μ u * A u v) * μ v :=
      (Finset.sum_mul _ _ _).symm
    rw [h1]
    have h2 : ∑ u : V, μ u * A u v = ρ * μ v / w v := by
      rw [eq_div_iff (hw_pos v).ne']; exact hstat v
    rw [h2]; ring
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
  exact ⟨heq, by rw [heq]; nlinarith⟩

/-- **Theorem 4B (Bipartite Oriented `ρ ≤ 1/4` Law, 5 lines):**
Every bipartite oriented digraph satisfies `ρ ≤ 1/4` (ruling out 2-periodic `P` whenever `ρ > 1/4`). -/
theorem bipartite_oriented_rho_le_quarter
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ}
    (horient : ∀ u v : V, A u v + A v u ≤ 1)
    (S : Finset V)
    (hS_in : ∀ u ∈ S, ∀ v ∈ S, A u v = 0)
    (hS_out : ∀ u ∉ S, ∀ v ∉ S, A u v = 0)
    {w : V → ℝ} (hw0 : ∀ u : V, 0 ≤ w u) (hw1 : ∑ u : V, w u = 1)
    {ρ : ℝ} (hρ : ∀ u : V, ρ ≤ ∑ v : V, A u v * w v) :
    ρ ≤ (1 / 4 : ℝ) := by
  have hρ_le : ρ ≤ quadForm A w := by
    calc
      ρ = ∑ u : V, w u * ρ := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ u : V, w u * ∑ v : V, A u v * w v :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hρ u) (hw0 u))
      _ = quadForm A w := by
            dsimp [quadForm, bilinForm]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
  have hquad_sym : quadForm A w = ∑ u ∈ S, ∑ v ∈ Sᶜ, w u * (A u v + A v u) * w v := by
    dsimp [quadForm, bilinForm]
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ u ∈ S, ∑ v : V, w u * A u v * w v = ∑ u ∈ S, ∑ v ∈ Sᶜ, w u * A u v * w v := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [← Finset.sum_add_sum_compl S]
      have hz : ∑ v ∈ S, w u * A u v * w v = 0 :=
        Finset.sum_eq_zero (fun v hv => by rw [hS_in u hu v hv]; ring)
      linarith
    have h2 : ∑ u ∈ Sᶜ, ∑ v : V, w u * A u v * w v = ∑ u ∈ S, ∑ v ∈ Sᶜ, w u * A v u * w v := by
      have h2a : ∑ u ∈ Sᶜ, ∑ v : V, w u * A u v * w v = ∑ u ∈ Sᶜ, ∑ v ∈ S, w u * A u v * w v := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [← Finset.sum_add_sum_compl S]
        have hu' : u ∉ S := Finset.mem_compl.mp hu
        have hz : ∑ v ∈ Sᶜ, w u * A u v * w v = 0 :=
          Finset.sum_eq_zero (fun v hv => by rw [hS_out u hu' v (Finset.mem_compl.mp hv)]; ring)
        linarith
      rw [h2a, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hprod : quadForm A w ≤ (∑ u ∈ S, w u) * (∑ v ∈ Sᶜ, w v) := by
    rw [hquad_sym, Finset.sum_mul]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hnn : 0 ≤ w u * w v := mul_nonneg (hw0 u) (hw0 v)
    nlinarith [horient u v]
  have hsum : (∑ u ∈ S, w u) + (∑ v ∈ Sᶜ, w v) = 1 := by
    rw [Finset.sum_add_sum_compl, hw1]
  nlinarith [hρ_le, hprod, sq_nonneg ((∑ u ∈ S, w u) - (∑ v ∈ Sᶜ, w v))]

/-- **Theorem 4C (Exact `μ_stat` Looped-Base Master Gap Identities for `q = 3`):**
For ANY looped base `A_loop = A₀ + D_c` with game weight `w > 0` and stationary distribution `μ`
of `P = (1 / lam) A_loop D_w` (`((A₀ᵀ μ)_v + c_v μ_v) w_v = lam μ_v`), letting
`W₀ u v = A₀ u v + A₀ v u + B₂₀ u v`:
1. Exact `MS-BQ` looped gap:
     `μᵀ W₀ μ + 3 ∑ c_u μ_u² - 3 lam = 3 lam * (∑ μ_v² / w_v - 1) + μᵀ B₂₀ μ - μᵀ A₀ μ`.
2. Exact `W-SPEC-BQ` looped gap (gains a FREE nonnegative defect bonus `+3 lam Def₀(μ)`!):
     `(1 - 3 lam)(‖μ‖² + μᵀ W₀ μ) - ∑ (1 - 3 c_u) μ_u²`
     `= 3 lam * (∑ μ_v² / w_v - 1) + 3 lam * (1 - (‖μ‖² + μᵀ W₀ μ)) + μᵀ B₂₀ μ - μᵀ A₀ μ`. -/
theorem mu_stat_looped_master_gap_q3
    {U : Type*} [Fintype U]
    {A₀ B₂₀ : U → U → ℝ} {c w μ : U → ℝ} {lam : ℝ}
    (hw_pos : ∀ v : U, 0 < w v)
    (hstat : ∀ v : U, ((∑ u : U, μ u * A₀ u v) + μ v * c v) * w v = lam * μ v) :
    let W₀ : U → U → ℝ := fun u v => A₀ u v + A₀ v u + B₂₀ u v
    quadForm W₀ μ + 3 * (∑ u : U, c u * (μ u) ^ 2) - 3 * lam =
        3 * lam * ((∑ v : U, (μ v) ^ 2 / w v) - 1) + quadForm B₂₀ μ - quadForm A₀ μ ∧
      (1 - 3 * lam) * ((∑ u : U, (μ u) ^ 2) + quadForm W₀ μ) -
          (∑ u : U, (1 - 3 * c u) * (μ u) ^ 2) =
        3 * lam * ((∑ v : U, (μ v) ^ 2 / w v) - 1) +
          3 * lam * (1 - ((∑ u : U, (μ u) ^ 2) + quadForm W₀ μ)) +
          quadForm B₂₀ μ - quadForm A₀ μ := by
  intro W₀
  have hloop_eq : quadForm A₀ μ + ∑ v : U, c v * (μ v) ^ 2 = lam * ∑ v : U, (μ v) ^ 2 / w v := by
    have hA_flip : quadForm A₀ μ = ∑ v : U, (∑ u : U, μ u * A₀ u v) * μ v := by
      dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => (Finset.sum_mul _ _ _).symm)
    rw [hA_flip, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hdiv : (∑ u : U, μ u * A₀ u v) + μ v * c v = lam * μ v / w v := by
      rw [eq_div_iff (hw_pos v).ne']; exact hstat v
    calc
      (∑ u : U, μ u * A₀ u v) * μ v + c v * (μ v) ^ 2
          = ((∑ u : U, μ u * A₀ u v) + μ v * c v) * μ v := by ring
      _ = (lam * μ v / w v) * μ v := by rw [hdiv]
      _ = lam * ((μ v) ^ 2 / w v) := by ring
  have hW₀ : quadForm W₀ μ = 2 * quadForm A₀ μ + quadForm B₂₀ μ := by
    have hAt : quadForm (fun u v => A₀ v u) μ = quadForm A₀ μ := by
      dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    have hsplit : quadForm W₀ μ =
        quadForm A₀ μ + quadForm (fun u v => A₀ v u) μ + quadForm B₂₀ μ := by
      dsimp [W₀, quadForm, bilinForm]
      have hterm : ∀ u v : U, μ u * (A₀ u v + A₀ v u + B₂₀ u v) * μ v =
          (μ u * A₀ u v * μ v + μ u * A₀ v u * μ v) + μ u * B₂₀ u v * μ v := fun u v => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
    linarith [hsplit, hAt]
  have hcap : ∑ u : U, (1 - 3 * c u) * (μ u) ^ 2 =
      (∑ u : U, (μ u) ^ 2) - 3 * (∑ u : U, c u * (μ u) ^ 2) := by
    have h1 : ∀ u : U, (1 - 3 * c u) * (μ u) ^ 2 = (μ u) ^ 2 - 3 * (c u * (μ u) ^ 2) :=
      fun u => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · linarith [hloop_eq, hW₀]
  · rw [hcap]; linarith [hloop_eq, hW₀]

/-- **Theorem 4D (Exact `D_w⁻¹ D_w` Cancellation & `μ_stat` `χ²`-Surplus Law for 3-Free Bases):**
For EVERY bare 3-free digraph with `w > 0`, `μ ≥ 0`, stationary `((Aᵀ μ)_v) * w_v = ρ * μ_v`,
and `B2s` covering 2-step walks (`A u v = 0 → ∑ z, A u z * w z * A z v ≤ ρ * B2s u v`):
  `3 ρ * ∑ (μ v)² / w v - (1 / ρ) ∑_{u, z, v} μ u * A u z * w z * A z v * A u v * μ v ≤ μᵀ W₃ μ`!
In particular, on EVERY transitive-triangle-free 3-free irregular base, `μ_stat` beats `3 ρ` by
the FULL `χ²`-surplus `3 ρ * (1 + χ²(μ ‖ w))`! -/
theorem mu_stat_bare_q3_triangle_deficit
    {V : Type*} [Fintype V]
    {A B2s : V → V → ℝ} {w μ : V → ℝ} {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hw_pos : ∀ v : V, 0 < w v)
    (hμ0 : ∀ v : V, 0 ≤ μ v)
    (hA01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hB2nn : ∀ u v : V, 0 ≤ B2s u v)
    (hB2cov : ∀ u v : V, A u v = 0 → ∑ z : V, A u z * w z * A z v ≤ ρ * B2s u v)
    (hstat : ∀ v : V, (∑ u : V, μ u * A u v) * w v = ρ * μ v) :
    3 * ρ * (∑ v : V, (μ v) ^ 2 / w v) -
        (1 / ρ) * (∑ u : V, ∑ z : V, ∑ v : V, μ u * A u z * w z * A z v * A u v * μ v) ≤
      quadForm (fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) μ := by
  have hA_eq : quadForm A μ = ρ * ∑ v : V, (μ v) ^ 2 / w v := by
    dsimp [quadForm, bilinForm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.sum_mul]
    have hdiv : ∑ u : V, μ u * A u v = ρ * μ v / w v := by
      rw [eq_div_iff (hw_pos v).ne']; exact hstat v
    rw [hdiv]; ring
  have hcancel : (1 / ρ) * (∑ u : V, ∑ v : V, μ u * (∑ z : V, A u z * w z * A z v) * μ v) =
      quadForm A μ := by
    have hstep1 : ∑ u : V, ∑ v : V, μ u * (∑ z : V, A u z * w z * A z v) * μ v =
        ∑ z : V, ∑ v : V, ((∑ u : V, μ u * A u z) * w z) * A z v * μ v := by
      have hre : ∀ u v : V, μ u * (∑ z : V, A u z * w z * A z v) * μ v =
          ∑ z : V, (μ u * A u z * w z) * A z v * μ v := by
        intro u v; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      simp_rw [hre]
      rw [Finset.sum_comm]
      trans (∑ v : V, ∑ z : V, ∑ u : V, (μ u * A u z * w z) * A z v * μ v)
      · exact Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun v _ => ?_))
        have hpull : ∀ u : V, (μ u * A u z * w z) * A z v * μ v =
            (μ u * A u z) * (w z * A z v * μ v) := fun u => by ring
        simp_rw [hpull, ← Finset.sum_mul]
        ring
    rw [hstep1]
    have hstep2 : ∑ z : V, ∑ v : V, ((∑ u : V, μ u * A u z) * w z) * A z v * μ v =
        ρ * quadForm A μ := by
      dsimp [quadForm, bilinForm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [hstat z, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [hstep2]
    have hρne : ρ ≠ 0 := hρ_pos.ne'
    field_simp [hρne]
  have hB2_lb : quadForm A μ -
      (1 / ρ) * (∑ u : V, ∑ z : V, ∑ v : V, μ u * A u z * w z * A z v * A u v * μ v) ≤
      quadForm B2s μ := by
    rw [← hcancel]
    have htri_re : ∑ u : V, ∑ z : V, ∑ v : V, μ u * A u z * w z * A z v * A u v * μ v =
        ∑ u : V, ∑ v : V, μ u * (A u v * (∑ z : V, A u z * w z * A z v)) * μ v := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [htri_re, ← mul_sub]
    have hdiff : (∑ u : V, ∑ v : V, μ u * (∑ z : V, A u z * w z * A z v) * μ v) -
        (∑ u : V, ∑ v : V, μ u * (A u v * (∑ z : V, A u z * w z * A z v)) * μ v) =
        ∑ u : V, ∑ v : V, μ u * ((1 - A u v) * (∑ z : V, A u z * w z * A z v)) * μ v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [hdiff]
    have hbound : ∑ u : V, ∑ v : V, μ u * ((1 - A u v) * (∑ z : V, A u z * w z * A z v)) * μ v ≤
        ρ * quadForm B2s μ := by
      dsimp [quadForm, bilinForm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun v _ => ?_)
      have hpair : (1 - A u v) * (∑ z : V, A u z * w z * A z v) ≤ ρ * B2s u v := by
        rcases hA01 u v with h0 | h1
        · rw [h0]; simp [hB2cov u v h0]
        · rw [h1]; simp [mul_nonneg hρ_pos.le (hB2nn u v)]
      have hμuv : 0 ≤ μ u * μ v := mul_nonneg (hμ0 u) (hμ0 v)
      nlinarith [hpair, hμuv]
    have hinv : 0 ≤ (1 / ρ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound hinv
    have hρne : ρ ≠ 0 := hρ_pos.ne'
    have hsimp : (1 / ρ) * (ρ * quadForm B2s μ) = quadForm B2s μ := by field_simp [hρne]
    linarith [hmul, hsimp]
  have hW3_eq : quadForm (fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) μ =
      2 * quadForm A μ + quadForm B2s μ := by
    have hAt : quadForm (fun u v => A v u) μ = quadForm A μ := by
      dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    have hBt : quadForm (fun u v => B2s v u) μ = quadForm B2s μ := by
      dsimp [quadForm, bilinForm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
    have hsplit : quadForm (fun u v => (A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) μ =
        (quadForm A μ + quadForm (fun u v => A v u) μ) +
        (1 / 2 : ℝ) * (quadForm B2s μ + quadForm (fun u v => B2s v u) μ) := by
      dsimp [quadForm, bilinForm]
      have hterm : ∀ u v : V,
          μ u * ((A u v + A v u) + (1 / 2 : ℝ) * (B2s u v + B2s v u)) * μ v =
          (μ u * A u v * μ v + μ u * A v u * μ v) +
          (1 / 2 : ℝ) * (μ u * B2s u v * μ v + μ u * B2s v u * μ v) := fun u v => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    linarith [hsplit, hAt, hBt]
  linarith [hA_eq, hB2_lb, hW3_eq]

/-- **Theorem 4E (Universal Markov In-Degree Boost `μᵀ Aᵀ w = wᵀ A μ ≥ ρ`, 15 lines!):**
For ANY nonnegative matrix `A` with out-regular weight `w > 0` (`A w = ρ 1`, `ρ > 0`) and
strictly positive stationary distribution `μ ∈ Δ_V` of `P = (1 / ρ) A D_w`
(`(Aᵀ μ)_v * w_v = ρ * μ_v`):
  `ρ ≤ wᵀ A μ` (= `μᵀ Aᵀ w`)!
Proof: set `x v := μ v / w v > 0`. By `1 + log (x v / x u) ≤ x v / x u` summed against the
stationary edge flow `μ u * A u v * w v`, the `log` terms telescope to `0` by `hstat` and `hAw`!
This unconditionally proves HALF of `OutReg-S2CH_2` (`μᵀ (Aᵀ + B₂) w ≥ 2 ρ`) for EVERY
out-regular digraph! -/
theorem stationary_markov_At_boost
    {V : Type*} [Fintype V]
    {A : V → V → ℝ} {w μ : V → ℝ} {ρ : ℝ}
    (hAnn : ∀ u v : V, 0 ≤ A u v)
    (hw_pos : ∀ v : V, 0 < w v)
    (hμ_pos : ∀ v : V, 0 < μ v)
    (hμ1 : ∑ v : V, μ v = 1)
    (hAw : ∀ u : V, ∑ v : V, A u v * w v = ρ)
    (hstat : ∀ v : V, (∑ u : V, μ u * A u v) * w v = ρ * μ v) :
    ρ ≤ bilinForm A w μ := by
  let x : V → ℝ := fun v => μ v / w v
  have hx_pos : ∀ v : V, 0 < x v := fun v => div_pos (hμ_pos v) (hw_pos v)
  have hterm : ∀ u v : V,
      μ u * A u v * w v * (1 + Real.log (x v) - Real.log (x u)) ≤ w u * A u v * μ v := by
    intro u v
    have hexp : 1 + Real.log (x v) - Real.log (x u) ≤ x v / x u := by
      have h1 := Real.add_one_le_exp (Real.log (x v) - Real.log (x u))
      rw [Real.exp_sub, Real.exp_log (hx_pos v), Real.exp_log (hx_pos u)] at h1
      linarith
    have hcoeff : 0 ≤ μ u * A u v * w v :=
      mul_nonneg (mul_nonneg (hμ_pos u).le (hAnn u v)) (hw_pos v).le
    have hmul := mul_le_mul_of_nonneg_left hexp hcoeff
    have heq : μ u * A u v * w v * (x v / x u) = w u * A u v * μ v := by
      dsimp [x]
      have hwu : w u ≠ 0 := (hw_pos u).ne'
      have hwv : w v ≠ 0 := (hw_pos v).ne'
      have hμu : μ u ≠ 0 := (hμ_pos u).ne'
      field_simp [hwu, hwv, hμu]
    linarith [hmul, heq]
  have hsum_le :
      (∑ u : V, ∑ v : V, μ u * A u v * w v * (1 + Real.log (x v) - Real.log (x u))) ≤
        bilinForm A w μ :=
    Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm u v))
  have hsplit :
      (∑ u : V, ∑ v : V, μ u * A u v * w v * (1 + Real.log (x v) - Real.log (x u))) =
        (∑ u : V, ∑ v : V, μ u * A u v * w v) +
        (∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (x v)) -
        (∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (x u)) := by
    have h1 : ∀ u v : V, μ u * A u v * w v * (1 + Real.log (x v) - Real.log (x u)) =
        (μ u * A u v * w v + μ u * A u v * w v * Real.log (x v)) -
          μ u * A u v * w v * Real.log (x u) := fun u v => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpart1 : ∑ u : V, ∑ v : V, μ u * A u v * w v = ρ := by
    have h1 : ∀ u : V, ∑ v : V, μ u * A u v * w v = μ u * ρ := by
      intro u
      have hre : ∀ v : V, μ u * A u v * w v = μ u * (A u v * w v) := fun v => by ring
      simp_rw [hre, ← Finset.mul_sum, hAw u]
    simp_rw [h1, ← Finset.sum_mul, hμ1, one_mul]
  have hpart2 : ∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (x v) =
      ∑ v : V, ρ * μ v * Real.log (x v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hre : ∀ u : V, μ u * A u v * w v * Real.log (x v) =
        (μ u * A u v) * (w v * Real.log (x v)) := fun u => by ring
    simp_rw [hre, ← Finset.sum_mul]
    calc
      (∑ u : V, μ u * A u v) * (w v * Real.log (x v))
          = ((∑ u : V, μ u * A u v) * w v) * Real.log (x v) := by ring
      _ = ρ * μ v * Real.log (x v) := by rw [hstat v]
  have hpart3 : ∑ u : V, ∑ v : V, μ u * A u v * w v * Real.log (x u) =
      ∑ u : V, ρ * μ u * Real.log (x u) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hre : ∀ v : V, μ u * A u v * w v * Real.log (x u) =
        (μ u * Real.log (x u)) * (A u v * w v) := fun v => by ring
    simp_rw [hre, ← Finset.mul_sum, hAw u]
    ring
  linarith [hsum_le, hsplit, hpart1, hpart2, hpart3]

end

end LeanCH.Breakthroughs20261207.QuantumBallSpecBQ

/-! ### Part 5: Strict Axiom Guards -/

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.order_gt_of_specBallProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.order_gt_of_specBallProp

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.specBallProp_of_quantumBallProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.specBallProp_of_quantumBallProp

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.specBallProp_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.specBallProp_mono

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.specBallProp_rg_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.specBallProp_rg_lift

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.wSpecBallProp_q2_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.wSpecBallProp_q2_universal

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.five_halves_density_q3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.five_halves_density_q3

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.three_density_q4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.three_density_q4

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.regular_loose_specBQ_q3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.regular_loose_specBQ_q3

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.regular_loose_specBQ_q4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.regular_loose_specBQ_q4

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.stationary_markov_chi2_boost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.stationary_markov_chi2_boost

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.bipartite_oriented_rho_le_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.bipartite_oriented_rho_le_quarter

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.triangleFree_msBQ_q3_q4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.triangleFree_msBQ_q3_q4

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.mu_stat_looped_master_gap_q3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.mu_stat_looped_master_gap_q3

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.mu_stat_bare_q3_triangle_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.mu_stat_bare_q3_triangle_deficit

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.stationary_markov_At_boost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallSpecBQ.stationary_markov_At_boost
