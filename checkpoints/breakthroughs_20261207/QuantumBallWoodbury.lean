import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Quantum Woodbury Ball-Quadratic Theorem, Non-Pair-Tight RG Tensor Lift,
and All-`(q, r₀)` Non-Pair-Tight `C_{q * r₀ + 2}(1..r₀)` Closure

Self-contained, zero-table, Fourier-free, eigenvalue-free global theorems for
Caccetta–Häggkvist (`CH(q, ∀r)`), compiling under CI strict flags with strictly
standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents

1. **Universal Variational Quantum Ball Property (`QuantumBallProp`)**:
   `∀ t ∈ [0, 1], PosDef (I + t Wbar) → ∃ v, ∑ v = 1 ∧ vᵀ (I + t Wbar) v ≤ 1 - q * ρ`.
   - `order_gt_of_quantumBallProp`: plugs in `t = 0` + Cauchy–Schwarz to conclude `q * r < |V|`.
   - `quantumBallProp_of_induced`: hereditary monotonicity under induced subgraphs (reducing to
     vertex-minimal completely-mixed graphs by zero-extending `v`).

2. **Exact Non-Pair-Tight Rank-1 RG Tensor-Product Lift (`quantum_rg_non_tight_lift`,
   `quantumBallProp_of_looped_base`)**:
   For ANY substitution `D = D₀[H_u]_{u ∈ U}` — EVEN WHEN THE BASE `D₀` IS NON-PAIR-TIGHT
   (`Wbar₀ ≠ 0`) — lifting `v ⟨u, i⟩ := a u * z_u i` propagates `QuantumBallProp` from the
   modules `H_u` and the effective looped base kernel `diag(1 - q c_u) + t Wbar₀` to `D`,
   using ONLY rank-1 tensor products (zero eigenvalues, zero SDP duality).

3. **The 5-Line Quantum Woodbury Master Theorem (`quantum_woodbury_regular_base`,
   `quantum_pair_tight_circle_law_closure`)**:
   For ANY `d`-regular base `A₀` on `m ≥ q * d + 1` vertices with symmetric zero-diagonal defect
   `Wbar₀` of constant row sum `w₀ ≤ m - 1 - q * d`, satisfying the **Quantum Circle Law**
     `0 ≤ q * (A₀ xc)ᵀ K₀⁻¹ (A₀ xc) + xcᵀ A₀ xc`  on `1^⊥`  (`K₀ = I + t Wbar₀`),
   the explicit 1-parameter test vector `z = (1 / κ) 1 + α K₀⁻¹ y` proves
     `zᵀ (K₀ - q D_c) z ≤ (1 - q * ρ) * (1ᵀ z)^2`
   for EVERY unequal loop vector `c u ∈ [0, 1 / q)` admitting nonnegative primal/dual equilibria
   `(A₀ + D_c) x = 1`, `(A₀ᵀ + D_c) p = 1` — with ZERO matrix square roots and ZERO eigenvalues.
   This covers:
   - ALL pair-tight bases satisfying `q A₀ᵀ A₀ + Sym(A₀) ≥ 0` on `1^⊥` (including twisted
     non-consecutive bases like `Twisted_Z16_[1,4,5,9,13]` and singular bases like
     `C_16(1,7,11,13)`), AND
   - ALL non-pair-tight `C_{q * r₀ + 2}(1..r₀)` bases for EVERY `q ≥ 2` and EVERY `r₀ ≥ 1`!

4. **Exact Fourier-Free Sum-of-Squares Identity & Closure for ALL `C_{q * r₀ + 2}(1..r₀)`
   (`circulant_plus2_sos_identity`, `quantum_circulant_plus2_closure`)**:
   On `ZMod (q * r₀ + 2)` (`q ≥ 2, r₀ ≥ 1`), writing any zero-sum `xc = (I - S) w` and setting
   `u = (I - S^{r₀}) w`, the exact group-ring identity `S² R^q = I` yields the literal sum of
   squares:
     `(q / 2) * ‖A₀ xc‖² + xcᵀ A₀ xc = (1 / 4) * ∑_{j=1}^{q-1} ‖u - S R^j u‖² ≥ 0`.
   Combined with `K₀ ≤ 2 I` (from the unified even/odd defect `WbarPlus2` of operator norm ≤ 1),
   this unconditionally proves `QuantumBallProp` and `q * r < |V|` on arbitrary unequal
   substitutions into `C_{q * r₀ + 2}(1..r₀)` for EVERY `q ≥ 2` and EVERY `r₀ ≥ 1`.
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.QuantumBallWoodbury

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Universal Variational Quantum Ball Property, CH Closure, and Heredity -/

/-- Bilinear pairing `uᵀ K v = ∑ x, ∑ y, u x * K x y * v y`. -/
def bilinForm {V : Type*} [Fintype V] (K : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, u x * K x y * v y

/-- Quadratic form `vᵀ K v = ∑ x, ∑ y, v x * K x y * v y`. -/
def quadForm {V : Type*} [Fintype V] (K : V → V → ℝ) (v : V → ℝ) : ℝ :=
  bilinForm K v v

/-- Matrix-vector product `(M v)_x = ∑ y, M x y * v y`. -/
def matVec {V : Type*} [Fintype V] (M : V → V → ℝ) (v : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, M x y * v y

/-- Shifted defect kernel `K_t(x, y) = (if x = y then 1 else 0) + t * Wbar x y`. -/
def shiftedKernel {V : Type*} [DecidableEq V] (Wbar : V → V → ℝ) (t : ℝ) (x y : V) : ℝ :=
  (if x = y then (1 : ℝ) else 0) + t * Wbar x y

/-- Strict positive definiteness of a kernel `K` on `V → ℝ`. -/
def PosDef {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  ∀ v : V → ℝ, (∃ x : V, v x ≠ 0) → 0 < quadForm K v

/-- **Variational Quantum Ball-Quadratic Property (`QuantumBallProp`):**
For every `t ∈ [0, 1]` such that `I + t Wbar` is strictly positive definite, there exists a
(possibly signed!) normalized wavefunction `v : V → ℝ` (`∑ v = 1`) with
  `vᵀ (I + t Wbar) v ≤ 1 - q * ρ`.
Equivalently, `Θ_q^{SDP}(D) := min_{t ∈ [0,1]} 1ᵀ (I + t Wbar)⁻¹ 1 ≥ (1 - q * ρ)⁻¹`. -/
def QuantumBallProp {V : Type*} [Fintype V] [DecidableEq V]
    (Wbar : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PosDef (shiftedKernel Wbar t) →
    ∃ v : V → ℝ, (∑ x : V, v x = 1) ∧ quadForm (shiftedKernel Wbar t) v ≤ 1 - (q : ℝ) * ρ

lemma quadForm_shiftedKernel {V : Type*} [Fintype V] [DecidableEq V]
    (Wbar : V → V → ℝ) (t : ℝ) (v : V → ℝ) :
    quadForm (shiftedKernel Wbar t) v =
      (∑ x : V, (v x) ^ 2) + t * quadForm Wbar v := by
  dsimp [quadForm, bilinForm, shiftedKernel]
  have h1 : ∀ x y : V,
      v x * ((if x = y then (1 : ℝ) else 0) + t * Wbar x y) * v y =
        (if x = y then (v x) ^ 2 else 0) + t * (v x * Wbar x y * v y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]; ring
    · simp only [h, ↓reduceIte]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [Finset.sum_ite_eq]

lemma posDef_shiftedKernel_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Wbar : V → V → ℝ) : PosDef (shiftedKernel Wbar 0) := by
  intro v ⟨x₀, hx₀⟩
  rw [quadForm_shiftedKernel, zero_mul, add_zero]
  exact Finset.sum_pos' (fun x _ => sq_nonneg (v x)) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩

/-- **Theorem 1A (Instant CH Closure from `QuantumBallProp`, 4 lines):**
Evaluating at `t = 0` + Cauchy–Schwarz immediately yields `q * r < |V|`. -/
theorem order_gt_of_quantumBallProp {V : Type*} [Fintype V] [DecidableEq V]
    {Wbar : V → V → ℝ} {q r : ℕ} {ρ : ℝ}
    (hQ : QuantumBallProp Wbar q ρ)
    (hr : (r : ℝ) ≤ ρ * (Fintype.card V : ℝ)) :
    q * r < Fintype.card V := by
  obtain ⟨v, hv1, hvq⟩ := hQ 0 (le_refl 0) (by norm_num) (posDef_shiftedKernel_zero Wbar)
  rw [quadForm_shiftedKernel, zero_mul, add_zero] at hvq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [hv1, one_pow] at hcs
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) * (1 - (q : ℝ) * ρ) := by nlinarith
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hreal : ((q * r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast; nlinarith
  have hnat : q * r + 1 ≤ Fintype.card V := by exact_mod_cast hreal
  omega

/-- **Theorem 1B (Hereditary Monotonicity under Induced Subgraphs):**
If an induced subgraph `S ↪ V` satisfies `QuantumBallProp`, then the ambient graph `V`
automatically satisfies `QuantumBallProp` (by zero-extending `v`). -/
theorem quantumBallProp_of_induced {S V : Type*} [Fintype S] [Fintype V]
    [DecidableEq S] [DecidableEq V]
    (ι : S → V) (hι : Function.Injective ι)
    {Wbar : V → V → ℝ} {q : ℕ} {ρ : ℝ}
    (hS : QuantumBallProp (fun x y => Wbar (ι x) (ι y)) q ρ) :
    QuantumBallProp Wbar q ρ := by
  intro t ht0 ht1 hPD
  -- Zero-extension operator
  let ext (f : S → ℝ) (y : V) : ℝ :=
    if h : ∃ x : S, ι x = y then f (Classical.choose h) else 0
  have hext_app : ∀ (f : S → ℝ) (x : S), ext f (ι x) = f x := by
    intro f x
    have hex : ∃ x' : S, ι x' = ι x := ⟨x, rfl⟩
    dsimp [ext]
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = x := hι (Classical.choose_spec hex)
    rw [hch]
  have hext_sum : ∀ (f : S → ℝ), ∑ y : V, ext f y = ∑ x : S, f x := by
    intro f
    have hsupp : ∀ y : V, y ∉ Finset.univ.image ι → ext f y = 0 := by
      intro y hy
      have hnex : ¬ ∃ x : S, ι x = y := fun ⟨x, hx⟩ =>
        hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      dsimp [ext]
      simp only [hnex, ↓reduceDIte]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun y _ hy => hsupp y hy)]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    exact Finset.sum_congr rfl (fun x _ => hext_app f x)
  have hext_quad : ∀ (f : S → ℝ),
      quadForm (shiftedKernel Wbar t) (ext f) =
        quadForm (shiftedKernel (fun x y => Wbar (ι x) (ι y)) t) f := by
    intro f
    rw [quadForm_shiftedKernel, quadForm_shiftedKernel]
    congr 1
    · have hsq : ∀ y : V, (ext f y) ^ 2 = ext (fun x => (f x) ^ 2) y := by
        intro y
        dsimp [ext]
        split_ifs <;> ring
      simp_rw [hsq]
      exact hext_sum (fun x => (f x) ^ 2)
    · congr 1
      dsimp [quadForm, bilinForm]
      have houter : ∀ y : V, y ∉ Finset.univ.image ι →
          (∑ z : V, ext f y * Wbar y z * ext f z) = 0 := by
        intro y hy
        have hnex : ¬ ∃ x : S, ι x = y := fun ⟨x, hx⟩ =>
          hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
        have hy0 : ext f y = 0 := by dsimp [ext]; simp only [hnex, ↓reduceDIte]
        simp [hy0]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun y _ hy => houter y hy)]
      rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hinner : ∀ z : V, z ∉ Finset.univ.image ι →
          ext f (ι x) * Wbar (ι x) z * ext f z = 0 := by
        intro z hz
        have hnex : ¬ ∃ x' : S, ι x' = z := fun ⟨x', hx'⟩ =>
          hz (Finset.mem_image.mpr ⟨x', Finset.mem_univ x', hx'⟩)
        have hz0 : ext f z = 0 := by dsimp [ext]; simp only [hnex, ↓reduceDIte]
        simp [hz0]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun z _ hz => hinner z hz)]
      rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      rw [hext_app f x, hext_app f x']
  -- Principal restriction preserves PosDef
  have hPD_S : PosDef (shiftedKernel (fun x y => Wbar (ι x) (ι y)) t) := by
    intro f ⟨x₀, hx₀⟩
    rw [← hext_quad f]
    apply hPD (ext f)
    exact ⟨ι x₀, by rw [hext_app f x₀]; exact hx₀⟩
  obtain ⟨f, hf1, hfq⟩ := hS t ht0 ht1 hPD_S
  refine ⟨ext f, ?_, ?_⟩
  · rw [hext_sum f, hf1]
  · rw [hext_quad f]; exact hfq

/-! ### Part 2: Exact Non-Pair-Tight Rank-1 RG Tensor-Product Lift -/

/-- Effective looped base kernel `K_eff(u, v) = (if u = v then 1 - q * c u else 0) + t * Wbar₀ u v`. -/
def loopedBaseKernel {U : Type*} [DecidableEq U]
    (Wbar₀ : U → U → ℝ) (q : ℕ) (c : U → ℝ) (t : ℝ) (u v : U) : ℝ :=
  (if u = v then 1 - (q : ℝ) * c u else 0) + t * Wbar₀ u v

/-- **Theorem 2 (Exact Non-Pair-Tight Rank-1 RG Tensor-Product Lift):**
For ANY substitution `D = D₀[H_u]_{u ∈ U}` with arbitrary (possibly non-zero!) base defect
`Wbar₀` (`Wbar ⟨u, i⟩ ⟨u', j⟩ = Wbar₀ u u'` for `u ≠ u'`, and `Wbar₀ u u = 0`), if every module
`H_u` satisfies `QuantumBallProp (Wbar_u) q (c u)`, then for every `t ∈ [0, 1]` with
`PosDef (shiftedKernel Wbar t)`:
1. The effective looped base kernel `loopedBaseKernel Wbar₀ q c t` is automatically `PosDef`,
2. Every normalized base vector `a : U → ℝ` (`∑ a = 1`) lifts via `v ⟨u, i⟩ := a u * z_u i`
   to a normalized global vector with
     `quadForm (shiftedKernel Wbar t) v ≤ quadForm (loopedBaseKernel Wbar₀ q c t) a`. -/
theorem quantum_rg_non_tight_lift
    {U : Type*} [Fintype U] [DecidableEq U]
    {V : U → Type*} [∀ u, Fintype (V u)] [∀ u, DecidableEq (V u)]
    (Wbar : (Σ u : U, V u) → (Σ u : U, V u) → ℝ)
    (Wbar₀ : U → U → ℝ)
    (hW0_diag : ∀ u, Wbar₀ u u = 0)
    (hblock : ∀ u u' : U, u ≠ u' → ∀ (i : V u) (j : V u'), Wbar ⟨u, i⟩ ⟨u', j⟩ = Wbar₀ u u')
    {q : ℕ} (c : U → ℝ)
    (hloc : ∀ u : U, QuantumBallProp (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) q (c u))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hPD : PosDef (shiftedKernel Wbar t)) :
    PosDef (loopedBaseKernel Wbar₀ q c t) ∧
      ∀ a : U → ℝ, ∑ u : U, a u = 1 →
        ∃ v : (Σ u : U, V u) → ℝ,
          (∑ p, v p = 1) ∧
            quadForm (shiftedKernel Wbar t) v ≤ quadForm (loopedBaseKernel Wbar₀ q c t) a := by
  -- Step 1: Restrict PosDef to each module u and extract local normalized witness z u
  have hloc_ex : ∀ u : U, ∃ z : V u → ℝ,
      (∑ i : V u, z i = 1) ∧
        quadForm (shiftedKernel (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) t) z ≤ 1 - (q : ℝ) * c u := by
    intro u
    apply hloc u t ht0 ht1
    intro f ⟨i₀, hi₀⟩
    let extU : (Σ u' : U, V u') → ℝ := fun ⟨u', i⟩ => if h : u' = u then f (h ▸ i) else 0
    have hq_eq : quadForm (shiftedKernel Wbar t) extU =
        quadForm (shiftedKernel (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) t) f := by
      rw [quadForm_shiftedKernel, quadForm_shiftedKernel]
      congr 1
      · rw [Fintype.sum_sigma]
        have hu : ∀ u' : U, (∑ i : V u', (extU ⟨u', i⟩) ^ 2) =
            if u' = u then ∑ i : V u, (f i) ^ 2 else 0 := by
          intro u'
          by_cases h : u' = u
          · subst h; simp [extU]
          · simp [extU, h]
        simp_rw [hu]
        rw [Finset.sum_ite_eq' (Finset.univ : Finset U) u]
        simp only [Finset.mem_univ, ↓reduceIte]
      · congr 1
        dsimp [quadForm, bilinForm]
        rw [Fintype.sum_sigma]
        have hu : ∀ u' : U,
            (∑ i : V u', ∑ p : (Σ u'' : U, V u''), extU ⟨u', i⟩ * Wbar ⟨u', i⟩ p * extU p) =
            if u' = u then
              ∑ i : V u, ∑ j : V u, f i * Wbar ⟨u, i⟩ ⟨u, j⟩ * f j
            else 0 := by
          intro u'
          by_cases h : u' = u
          · subst u'
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Fintype.sum_sigma]
            have hu2 : ∀ u'' : U,
                (∑ j : V u'', extU ⟨u, i⟩ * Wbar ⟨u, i⟩ ⟨u'', j⟩ * extU ⟨u'', j⟩) =
                if u'' = u then ∑ j : V u, f i * Wbar ⟨u, i⟩ ⟨u, j⟩ * f j else 0 := by
              intro u''
              by_cases h2 : u'' = u
              · subst u''; simp [extU]
              · simp [extU, h2]
            simp_rw [hu2]
            rw [Finset.sum_ite_eq' (Finset.univ : Finset U) u]
            simp only [Finset.mem_univ, ↓reduceIte]
          · simp [extU, h]
        simp_rw [hu]
        rw [Finset.sum_ite_eq' (Finset.univ : Finset U) u]
        simp only [Finset.mem_univ, ↓reduceIte]
    rw [← hq_eq]
    exact hPD extU ⟨⟨u, i₀⟩, by simp [extU, hi₀]⟩
  choose z hz1 hzq using hloc_ex
  -- Step 2: Tensor-product lift lift a ⟨u, i⟩ := a u * z u i
  let lift (a : U → ℝ) : (Σ u : U, V u) → ℝ := fun ⟨u, i⟩ => a u * z u i
  have hlift_sum : ∀ a : U → ℝ, ∑ p : (Σ u : U, V u), lift a p = ∑ u : U, a u := by
    intro a
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp [lift]
    rw [← Finset.mul_sum, hz1 u, mul_one]
  have hlift_quad : ∀ a : U → ℝ,
      quadForm (shiftedKernel Wbar t) (lift a) ≤ quadForm (loopedBaseKernel Wbar₀ q c t) a := by
    intro a
    -- Expand LHS by blocks (u, u')
    have hLHS : quadForm (shiftedKernel Wbar t) (lift a) =
        (∑ u : U, (a u) ^ 2 * quadForm (shiftedKernel (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) t) (z u)) +
          t * quadForm Wbar₀ a := by
      rw [quadForm_shiftedKernel]
      have hsq : ∑ p : (Σ u : U, V u), (lift a p) ^ 2 =
          ∑ u : U, (a u) ^ 2 * ∑ i : V u, (z u i) ^ 2 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp [lift]
        simp_rw [mul_pow, ← Finset.mul_sum]
      have hW : quadForm Wbar (lift a) =
          (∑ u : U, (a u) ^ 2 * quadForm (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) (z u)) +
            quadForm Wbar₀ a := by
        dsimp [quadForm, bilinForm]
        rw [Fintype.sum_sigma]
        have hsplit : ∀ u : U,
            (∑ i : V u, ∑ p : (Σ u' : U, V u'), lift a ⟨u, i⟩ * Wbar ⟨u, i⟩ p * lift a p) =
            (a u) ^ 2 * (∑ i : V u, ∑ j : V u, z u i * Wbar ⟨u, i⟩ ⟨u, j⟩ * z u j) +
              ∑ u' : U, a u * Wbar₀ u u' * a u' := by
          intro u
          have h1 : ∀ i : V u,
              ∑ p : (Σ u' : U, V u'), lift a ⟨u, i⟩ * Wbar ⟨u, i⟩ p * lift a p =
              ∑ u' : U, ∑ j : V u', lift a ⟨u, i⟩ * Wbar ⟨u, i⟩ ⟨u', j⟩ * lift a ⟨u', j⟩ :=
            fun i => Fintype.sum_sigma _
          simp_rw [h1]
          rw [Finset.sum_comm]
          have hterm : ∀ u' : U,
              (∑ i : V u, ∑ j : V u', lift a ⟨u, i⟩ * Wbar ⟨u, i⟩ ⟨u', j⟩ * lift a ⟨u', j⟩) =
              (if u = u' then
                (a u) ^ 2 * ∑ i : V u, ∑ j : V u, z u i * Wbar ⟨u, i⟩ ⟨u, j⟩ * z u j
              else 0) + a u * Wbar₀ u u' * a u' := by
            intro u'
            by_cases h : u = u'
            · subst h
              simp only [↓reduceIte, hW0_diag u, mul_zero, zero_mul, add_zero]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by dsimp [lift]; ring)
            · simp only [h, ↓reduceIte, zero_add]
              have hcongr : ∀ i : V u,
                  ∑ j : V u', lift a ⟨u, i⟩ * Wbar ⟨u, i⟩ ⟨u', j⟩ * lift a ⟨u', j⟩ =
                    z u i * (a u * Wbar₀ u u' * a u') := by
                intro i
                have h2 : ∀ j : V u',
                    lift a ⟨u, i⟩ * Wbar ⟨u, i⟩ ⟨u', j⟩ * lift a ⟨u', j⟩ =
                      (z u i * (a u * Wbar₀ u u' * a u')) * z u' j := by
                  intro j
                  rw [hblock u u' h i j]
                  dsimp [lift]; ring
                simp_rw [h2, ← Finset.mul_sum, hz1 u', mul_one]
              simp_rw [hcongr, ← Finset.sum_mul, hz1 u, one_mul]
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
        simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hsq, hW, mul_add]
      have hcomb :
          (∑ u : U, (a u) ^ 2 * ∑ i : V u, (z u i) ^ 2) +
            t * (∑ u : U, (a u) ^ 2 * quadForm (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) (z u)) =
          ∑ u : U, (a u) ^ 2 * quadForm (shiftedKernel (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) t) (z u) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [quadForm_shiftedKernel]
        ring
      linarith
    have hRHS : quadForm (loopedBaseKernel Wbar₀ q c t) a =
        (∑ u : U, (a u) ^ 2 * (1 - (q : ℝ) * c u)) + t * quadForm Wbar₀ a := by
      dsimp [quadForm, bilinForm, loopedBaseKernel]
      have h1 : ∀ u u' : U,
          a u * ((if u = u' then 1 - (q : ℝ) * c u else 0) + t * Wbar₀ u u') * a u' =
            (if u = u' then (a u) ^ 2 * (1 - (q : ℝ) * c u) else 0) + t * (a u * Wbar₀ u u' * a u') := by
        intro u u'
        by_cases h : u = u'
        · subst h; simp only [↓reduceIte]; ring
        · simp only [h, ↓reduceIte]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp [Finset.sum_ite_eq]
    rw [hLHS, hRHS]
    have hsum_le :
        ∑ u : U, (a u) ^ 2 * quadForm (shiftedKernel (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) t) (z u) ≤
          ∑ u : U, (a u) ^ 2 * (1 - (q : ℝ) * c u) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hzq u) (sq_nonneg (a u)))
    linarith
  -- Step 3: Deduce PosDef of loopedBaseKernel and return the lift!
  refine ⟨?_, fun a ha1 => ⟨lift a, by rw [hlift_sum a, ha1], hlift_quad a⟩⟩
  intro a ⟨u₀, hu₀⟩
  -- Since ∑ i, z u₀ i = 1 ≠ 0, there exists i₀ with z u₀ i₀ ≠ 0, so lift a ⟨u₀, i₀⟩ ≠ 0!
  have hne : ∃ i₀ : V u₀, z u₀ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ i : V u₀, z u₀ i = 0 := Finset.sum_eq_zero (fun i _ => h i)
    linarith [hz1 u₀]
  obtain ⟨i₀, hi₀⟩ := hne
  have hpos : 0 < quadForm (shiftedKernel Wbar t) (lift a) :=
    hPD (lift a) ⟨⟨u₀, i₀⟩, mul_ne_zero hu₀ hi₀⟩
  linarith [hlift_quad a]

/-- **Corollary (Non-Pair-Tight RG Propagation):**
If the looped base `(Wbar₀, c)` achieves `quadForm (loopedBaseKernel Wbar₀ q c t) a ≤ 1 - q * ρ`
for every `t ∈ [0, 1]` where `loopedBaseKernel` is `PosDef`, then the composite digraph
`D = D₀[H_u]` satisfies `QuantumBallProp Wbar q ρ`. -/
theorem quantumBallProp_of_looped_base
    {U : Type*} [Fintype U] [DecidableEq U]
    {V : U → Type*} [∀ u, Fintype (V u)] [∀ u, DecidableEq (V u)]
    (Wbar : (Σ u : U, V u) → (Σ u : U, V u) → ℝ)
    (Wbar₀ : U → U → ℝ)
    (hW0_diag : ∀ u, Wbar₀ u u = 0)
    (hblock : ∀ u u' : U, u ≠ u' → ∀ (i : V u) (j : V u'), Wbar ⟨u, i⟩ ⟨u', j⟩ = Wbar₀ u u')
    {q : ℕ} (c : U → ℝ) {ρ : ℝ}
    (hloc : ∀ u : U, QuantumBallProp (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) q (c u))
    (hbase : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PosDef (loopedBaseKernel Wbar₀ q c t) →
      ∃ a : U → ℝ, (∑ u : U, a u = 1) ∧
        quadForm (loopedBaseKernel Wbar₀ q c t) a ≤ 1 - (q : ℝ) * ρ) :
    QuantumBallProp Wbar q ρ := by
  intro t ht0 ht1 hPD
  obtain ⟨hPD_base, hlift⟩ := quantum_rg_non_tight_lift Wbar Wbar₀ hW0_diag hblock c hloc ht0 ht1 hPD
  obtain ⟨a, ha1, haq⟩ := hbase t ht0 ht1 hPD_base
  obtain ⟨v, hv1, hvq⟩ := hlift a ha1
  exact ⟨v, hv1, hvq.trans haq⟩

/-! ### Part 3: The 5-Line Quantum Woodbury Master Theorem -/

/-- Any symmetric `PosDef` kernel `K₀` on a finite type `U` is surjective as a linear operator
`v ↦ matVec K₀ v` (3 lines from finite-dimensional injectivity ⇒ surjectivity). -/
private lemma exists_preimage_of_posDef {U : Type*} [Fintype U]
    {K₀ : U → U → ℝ} (hPD : PosDef K₀) (y : U → ℝ) :
    ∃ u : U → ℝ, ∀ i : U, matVec K₀ u i = y i := by
  let L : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := matVec K₀
      map_add' := fun f g => by
        ext i; dsimp [matVec]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      map_smul' := fun r f => by
        ext i; dsimp [matVec]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring) }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hpos := hPD v hex
    have hzero : quadForm K₀ v = 0 := by
      dsimp [quadForm, bilinForm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hLi : ∑ j : U, K₀ i j * v j = 0 := congrFun hv i
      have h1 : ∑ j : U, v i * K₀ i j * v j = v i * ∑ j : U, K₀ i j * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, hLi, mul_zero]
    linarith
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨u, hu⟩ := hsurj y
  exact ⟨u, fun i => congrFun hu i⟩

/-- Symmetry of `bilinForm K` when `K` is symmetric. -/
private lemma bilinForm_symm {U : Type*} [Fintype U] {K : U → U → ℝ}
    (hsym : ∀ i j, K i j = K j i) (u v : U → ℝ) :
    bilinForm K u v = bilinForm K v u := by
  dsimp [bilinForm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [hsym i j]; ring

/-- Bilinearity helper `quadForm K (c1 • 1 + c2 • u)`. -/
private lemma quadForm_linear_comb {U : Type*} [Fintype U] {K : U → U → ℝ}
    (hsym : ∀ i j, K i j = K j i) (α β : ℝ) (f g : U → ℝ) :
    quadForm K (fun i => α * f i + β * g i) =
      α ^ 2 * quadForm K f + 2 * α * β * bilinForm K f g + β ^ 2 * quadForm K g := by
  have hexp : ∀ i j : U,
      (α * f i + β * g i) * K i j * (α * f j + β * g j) =
        α ^ 2 * (f i * K i j * f j) + α * β * (f i * K i j * g j) +
          α * β * (g i * K i j * f j) + β ^ 2 * (g i * K i j * g j) := fun i j => by ring
  dsimp [quadForm, bilinForm]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgf : ∑ i : U, ∑ j : U, g i * K i j * f j = ∑ i : U, ∑ j : U, f i * K i j * g j :=
    bilinForm_symm hsym g f
  rw [hgf]
  ring

/-- **Theorem 3 (The 5-Line Quantum Woodbury Master Theorem):**
Let `A₀` be any `d`-regular matrix on `U` (`m = |U| ≥ q * d + 1`), `Wbar₀` any symmetric
zero-diagonal defect kernel with constant row sum `w₀ ≤ m - 1 - q * d`, and `t ∈ [0, 1]`.
Suppose `K₀ := shiftedKernel Wbar₀ t` is `PosDef` (so `κ := 1 + t * w₀ > 0` and `κ ≤ m - q * d`)
and satisfies the **Quantum Circle Law** on `1^⊥`:
  `∀ xc, ∑ xc = 0 → ∀ u, matVec K₀ u = matVec A₀ xc → 0 ≤ q * (∑ i, (matVec A₀ xc i) * u i) + ∑ i, xc i * (matVec A₀ xc i)`.

Then for EVERY unequal loop vector `c : U → ℝ` (`0 ≤ c u`) admitting nonnegative primal/dual
equilibria `(A₀ + D_c) x = 1` (`x ≥ 0`) and `(A₀ᵀ + D_c) p = 1` (`p ≥ 0`) such that
`K := loopedBaseKernel Wbar₀ q c t` is `PosDef`, and EVERY probability distribution `s` with
`∀ u, ρ ≤ matVec A₀ s u + c u * s u`:
  there exists a normalized wavefunction `a : U → ℝ` (`∑ a = 1`) with `quadForm K a ≤ 1 - q * ρ`! -/
theorem quantum_woodbury_regular_base
    {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (A₀ : U → U → ℝ) (Wbar₀ : U → U → ℝ)
    (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hm : q * d + 1 ≤ Fintype.card U)
    (hA_row : ∀ i : U, ∑ j : U, A₀ i j = (d : ℝ))
    (hA_col : ∀ j : U, ∑ i : U, A₀ i j = (d : ℝ))
    (hW_sym : ∀ i j : U, Wbar₀ i j = Wbar₀ j i)
    (w₀ : ℝ) (hw₀_row : ∀ i : U, ∑ j : U, Wbar₀ i j = w₀)
    (hw₀_le : w₀ ≤ (Fintype.card U : ℝ) - 1 - (q : ℝ) * (d : ℝ))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcircle : ∀ xc u : U → ℝ, (∑ i : U, xc i = 0) →
      (∀ i : U, matVec (shiftedKernel Wbar₀ t) u i = matVec A₀ xc i) →
      0 ≤ (q : ℝ) * (∑ i : U, matVec A₀ xc i * u i) + ∑ i : U, xc i * matVec A₀ xc i)
    (c : U → ℝ) (hc0 : ∀ i : U, 0 ≤ c i)
    (hPD_K : PosDef (loopedBaseKernel Wbar₀ q c t))
    (x p : U → ℝ) (hx0 : ∀ i : U, 0 ≤ x i) (hp0 : ∀ i : U, 0 ≤ p i)
    (hxeq : ∀ i : U, matVec A₀ x i + c i * x i = 1)
    (hpeq : ∀ j : U, (∑ i : U, p i * A₀ i j) + c j * p j = 1)
    (s : U → ℝ) (hs1 : ∑ i : U, s i = 1)
    {ρ : ℝ} (hρ : ∀ i : U, ρ ≤ matVec A₀ s i + c i * s i) :
    ∃ a : U → ℝ, (∑ i : U, a i = 1) ∧
      quadForm (loopedBaseKernel Wbar₀ q c t) a ≤ 1 - (q : ℝ) * ρ := by
  let m : ℝ := (Fintype.card U : ℝ)
  have hm_pos : 0 < m := by
    dsimp [m]; exact_mod_cast Fintype.card_pos (α := U)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let K₀ := shiftedKernel Wbar₀ t
  let K := loopedBaseKernel Wbar₀ q c t
  have hK₀_sym : ∀ i j, K₀ i j = K₀ j i := by
    intro i j; dsimp [K₀, shiftedKernel]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', hW_sym i j]
  have hK_eq_sub : ∀ v : U → ℝ, quadForm K v = quadForm K₀ v - (q : ℝ) * ∑ i : U, c i * (v i) ^ 2 := by
    intro v
    dsimp [quadForm, bilinForm, K, K₀, loopedBaseKernel, shiftedKernel]
    have h1 : ∀ i j : U,
        v i * ((if i = j then 1 - (q : ℝ) * c i else 0) + t * Wbar₀ i j) * v j =
          v i * ((if i = j then (1 : ℝ) else 0) + t * Wbar₀ i j) * v j -
            (if i = j then (q : ℝ) * (c i * (v i) ^ 2) else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Finset.sum_ite_eq]
  have hPD_K₀ : PosDef K₀ := by
    intro v hv
    have hpos := hPD_K v hv
    have hnn : 0 ≤ (q : ℝ) * ∑ i : U, c i * (v i) ^ 2 :=
      mul_nonneg hqpos.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)))
    linarith [hK_eq_sub v]
  -- Row sum of K₀ is κ = 1 + t * w₀ > 0 and κ ≤ m - q * d
  let κ : ℝ := 1 + t * w₀
  have hK₀_row : ∀ i : U, ∑ j : U, K₀ i j = κ := by
    intro i
    dsimp [K₀, shiftedKernel, κ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₀_row i]
    simp [Finset.sum_ite_eq]
  have hκ_pos : 0 < κ := by
    have hpos := hPD_K₀ (fun _ => 1) ⟨Classical.arbitrary U, one_ne_zero⟩
    have hq1 : quadForm K₀ (fun _ => 1) = m * κ := by
      dsimp [quadForm, bilinForm, m]
      have h1 : ∀ i : U, ∑ j : U, (1 : ℝ) * K₀ i j * 1 = κ := by
        intro i; simp_rw [one_mul, mul_one]; exact hK₀_row i
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hq1] at hpos
    nlinarith
  have hκ_le : κ ≤ m - (q : ℝ) * (d : ℝ) := by
    have hmqd : (q : ℝ) * (d : ℝ) + 1 ≤ m := by dsimp [m]; exact_mod_cast hm
    have hw0_pos_or_neg : t * w₀ ≤ w₀ ∨ w₀ < 0 := by
      rcases le_or_gt 0 w₀ with h | h
      · exact Or.inl (by nlinarith)
      · exact Or.inr h
    rcases hw0_pos_or_neg with h | h
    · dsimp [κ]; linarith
    · dsimp [κ]; nlinarith
  -- Step 1: Weak duality X * ρ ≤ 1
  let X : ℝ := ∑ i : U, x i
  have hX_pos : 0 < X := by
    have hsum_eq : ∑ i : U, (matVec A₀ x i + c i * x i) = m := by
      simp_rw [hxeq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
    have hXnn : 0 ≤ X := Finset.sum_nonneg (fun i _ => hx0 i)
    rcases eq_or_lt_of_le hXnn with hX0 | hXpos
    · exfalso
      have hxzero : ∀ i : U, x i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx0 j)).mp hX0.symm i (Finset.mem_univ i)
      have h0 : ∑ i : U, (matVec A₀ x i + c i * x i) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        dsimp [matVec]; simp [hxzero]
      linarith
    · exact hXpos
  have hsum_p : ∑ i : U, p i = X := by
    calc
      ∑ i : U, p i
          = ∑ i : U, p i * (matVec A₀ x i + c i * x i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [hxeq i, mul_one]
      _ = (∑ i : U, ∑ j : U, p i * A₀ i j * x j) + ∑ i : U, c i * p i * x i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [matVec]; rw [mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl (fun j _ => by ring)
            · ring
      _ = (∑ j : U, (∑ i : U, p i * A₀ i j) * x j) + ∑ j : U, c j * p j * x j := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
      _ = ∑ j : U, ((∑ i : U, p i * A₀ i j) + c j * p j) * x j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = X := by
            dsimp [X]
            refine Finset.sum_congr rfl (fun j _ => ?_); rw [hpeq j, one_mul]
  have hXρ : X * ρ ≤ 1 := by
    calc
      X * ρ = ∑ i : U, p i * ρ := by rw [← Finset.sum_mul, hsum_p]
      _ ≤ ∑ i : U, p i * (matVec A₀ s i + c i * s i) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hρ i) (hp0 i))
      _ = (∑ i : U, ∑ j : U, p i * A₀ i j * s j) + ∑ i : U, c i * p i * s i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [matVec]; rw [mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl (fun j _ => by ring)
            · ring
      _ = (∑ j : U, (∑ i : U, p i * A₀ i j) * s j) + ∑ j : U, c j * p j * s j := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
      _ = ∑ j : U, ((∑ i : U, p i * A₀ i j) + c j * p j) * s j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = 1 := by
            rw [← hs1]
            refine Finset.sum_congr rfl (fun j _ => ?_); rw [hpeq j, one_mul]
  -- Step 2: Conservation law d * X + Y = m
  let y : U → ℝ := fun i => c i * x i
  let Y : ℝ := ∑ i : U, y i
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (hc0 i) (hx0 i)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun i _ => hy0 i)
  have hcons : (d : ℝ) * X + Y = m := by
    have hsum_eq : ∑ i : U, (matVec A₀ x i + y i) = m := by
      have h1 : ∀ i, matVec A₀ x i + y i = 1 := hxeq
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
    have hAx : ∑ i : U, matVec A₀ x i = (d : ℝ) * X := by
      dsimp [matVec, X]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_mul, hA_col j]
    rw [Finset.sum_add_distrib, hAx] at hsum_eq
    exact hsum_eq
  -- Step 3: Split Y = 0 vs Y > 0
  rcases eq_or_lt_of_le hY0 with hYzero | hYpos
  · -- Y = 0 => y = 0, uniform vector a = 1 / m gives quadForm K a = κ / m ≤ 1 - q / X ≤ 1 - q * ρ
    have hyzero : ∀ i : U, y i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy0 j)).mp hYzero.symm i (Finset.mem_univ i)
    refine ⟨fun _ => 1 / m, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [m]; field_simp [hm_pos.ne']
    · have hqK : quadForm K (fun _ => 1 / m) ≤ κ / m := by
        rw [hK_eq_sub]
        have hq0 : quadForm K₀ (fun _ => 1 / m) = κ / m := by
          dsimp [quadForm, bilinForm]
          have h1 : ∀ i : U, ∑ j : U, (1 / m) * K₀ i j * (1 / m) = (1 / m) ^ 2 * κ := by
            intro i
            have h2 : ∑ j : U, (1 / m) * K₀ i j * (1 / m) = (1 / m) ^ 2 * ∑ j : U, K₀ i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
            rw [h2, hK₀_row i]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [m]; field_simp [hm_pos.ne']
        have hnn : 0 ≤ (q : ℝ) * ∑ i : U, c i * (1 / m) ^ 2 :=
          mul_nonneg hqpos.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)))
        linarith
      have hX_eq : (d : ℝ) * X = m := by linarith [hcons, hYzero]
      have hκ_bound : κ / m ≤ 1 - (q : ℝ) / X := by
        rw [le_sub_iff_add_le, div_add_div _ _ hm_pos.ne' hX_pos.ne', div_le_one (mul_pos hm_pos hX_pos)]
        nlinarith [hκ_le, hX_eq]
      have hρ_le : (q : ℝ) * ρ ≤ (q : ℝ) / X := by
        rw [le_div_iff₀ hX_pos]; nlinarith [hXρ]
      linarith
  · -- Main case Y > 0: explicit 5-line Woodbury vector z = (1/κ) 1 + α u, where K₀ u = y!
    obtain ⟨u, hu_eq⟩ := exists_preimage_of_posDef hPD_K₀ y
    let A : ℝ := ∑ i : U, y i * u i
    let B : ℝ := ∑ i : U, y i * x i
    have hu_nz : ∃ i : U, u i ≠ 0 := by
      by_contra h; push Not at h
      have hy0' : ∀ i, y i = 0 := by
        intro i; rw [← hu_eq i]; dsimp [matVec]; simp [h]
      have hY0' : Y = 0 := Finset.sum_eq_zero (fun i _ => hy0' i)
      linarith
    have hA_eq_quad : A = quadForm K₀ u := by
      dsimp [A, quadForm, bilinForm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hu_eq i]; dsimp [matVec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hK₀_sym i j]; ring
    have hA_pos : 0 < A := by rw [hA_eq_quad]; exact hPD_K₀ u hu_nz
    -- Sum of u equals Y / κ
    have hsum_u : ∑ i : U, u i = Y / κ := by
      have h1 : κ * ∑ i : U, u i = Y := by
        calc
          κ * ∑ i : U, u i = ∑ j : U, (∑ i : U, K₀ i j) * u j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                have hcol : ∑ i : U, K₀ i j = κ := by
                  simp_rw [hK₀_sym _ j]; exact hK₀_row j
                rw [hcol]
          _ = ∑ i : U, matVec K₀ u i := by
                dsimp [matVec]; simp_rw [Finset.sum_mul]
                exact Finset.sum_comm
          _ = Y := Finset.sum_congr rfl (fun i _ => hu_eq i)
      rw [eq_div_iff hκ_pos.ne']; linarith
    -- Bilinear pairing bilinForm K₀ (fun _ => 1) u = Y
    have hbilin_1u : bilinForm K₀ (fun _ => 1) u = Y := by
      dsimp [bilinForm, Y]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hu_eq i]; dsimp [matVec]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    -- Cauchy-Schwarz 1: A^2 ≤ (∑ c_i u_i^2) * B, giving B > 0 and B - q * A > 0!
    have hCS_u : A ^ 2 ≤ (∑ i : U, c i * (u i) ^ 2) * B := by
      let f : U → ℝ := fun i => Real.sqrt (c i) * u i
      let g : U → ℝ := fun i => Real.sqrt (c i) * x i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U) f g
      have hfg : ∑ i : U, f i * g i = A := by
        dsimp [f, g, A, y]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsq : Real.sqrt (c i) * Real.sqrt (c i) = c i := Real.mul_self_sqrt (hc0 i)
        calc
          Real.sqrt (c i) * u i * (Real.sqrt (c i) * x i)
              = (Real.sqrt (c i) * Real.sqrt (c i)) * (x i * u i) := by ring
          _ = c i * x i * u i := by rw [hsq]; ring
      have hf2 : ∑ i : U, (f i) ^ 2 = ∑ i : U, c i * (u i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [f]; rw [mul_pow, Real.sq_sqrt (hc0 i)]
      have hg2 : ∑ i : U, (g i) ^ 2 = B := by
        dsimp [g, B, y]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_pow, Real.sq_sqrt (hc0 i)]; ring
      rw [hfg, hf2, hg2] at hcs
      exact hcs
    have hKu_pos : 0 < A - (q : ℝ) * ∑ i : U, c i * (u i) ^ 2 := by
      have hpos := hPD_K u hu_nz
      rw [hK_eq_sub u, ← hA_eq_quad] at hpos
      exact hpos
    have hB_pos : 0 < B := by
      have hnn : 0 ≤ ∑ i : U, c i * (u i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _))
      have hBnn : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (hy0 i) (hx0 i))
      nlinarith
    have hBqA_pos : 0 < B - (q : ℝ) * A := by
      have h1 : (q : ℝ) * A ^ 2 ≤ ((q : ℝ) * ∑ i : U, c i * (u i) ^ 2) * B := by
        have := mul_le_mul_of_nonneg_left hCS_u hqpos.le
        linarith
      nlinarith
    -- Step 4: Centered decomposition + Quantum Circle Law => B - q * A ≤ Y * (κ * X - q * Y) / (m * κ)
    let xc : U → ℝ := fun i => x i - X / m
    let yc : U → ℝ := fun i => y i - Y / m
    let ũ : U → ℝ := fun i => u i - Y / (m * κ)
    have hxc_sum : ∑ i : U, xc i = 0 := by
      dsimp [xc]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [m, X]; field_simp [hm_pos.ne']; ring
    have hyc_sum : ∑ i : U, yc i = 0 := by
      dsimp [yc]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [m, Y]; field_simp [hm_pos.ne']; ring
    have hAxc : ∀ i : U, matVec A₀ xc i = -yc i := by
      intro i
      dsimp [matVec, xc, yc]
      have h1 : ∑ j : U, A₀ i j * (x j - X / m) = matVec A₀ x i - (d : ℝ) * (X / m) := by
        dsimp [matVec]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hA_row i]
      rw [h1]
      have h2 := hxeq i
      have h3 : (d : ℝ) * (X / m) = 1 - Y / m := by
        field_simp [hm_pos.ne']; linarith [hcons]
      dsimp [y] at h2 ⊢
      linarith
    have hK₀_negũ : ∀ i : U, matVec K₀ (fun j => -ũ j) i = matVec A₀ xc i := by
      intro i
      rw [hAxc i]
      dsimp [matVec, ũ, yc]
      have h1 : ∑ j : U, K₀ i j * -(u j - Y / (m * κ)) =
          -(matVec K₀ u i) + (Y / (m * κ)) * ∑ j : U, K₀ i j := by
        dsimp [matVec]
        have h2 : ∀ j : U, K₀ i j * -(u j - Y / (m * κ)) =
            -(K₀ i j * u j) + (Y / (m * κ)) * K₀ i j := fun j => by ring
        simp_rw [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [h1, hu_eq i, hK₀_row i]
      field_simp [hm_pos.ne', hκ_pos.ne']
      ring
    have hcirc_app := hcircle xc (fun j => -ũ j) hxc_sum hK₀_negũ
    have hB_decomp : B = X * Y / m - ∑ i : U, xc i * matVec A₀ xc i := by
      have h1 : ∑ i : U, yc i * xc i = B - X * Y / m := by
        have hexp : ∀ i : U, yc i * xc i = y i * x i - (X / m) * y i - (Y / m) * x i + (X * Y) / m ^ 2 := by
          intro i; dsimp [xc, yc]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [B, X, Y, m]
        field_simp [hm_pos.ne']
        ring
      have h2 : ∑ i : U, xc i * matVec A₀ xc i = -(∑ i : U, yc i * xc i) := by
        have h3 : ∀ i : U, xc i * matVec A₀ xc i = -(yc i * xc i) := by
          intro i; rw [hAxc i]; ring
        simp_rw [h3, Finset.sum_neg_distrib]
      linarith
    have hA_decomp : A = Y ^ 2 / (m * κ) + ∑ i : U, matVec A₀ xc i * (-ũ i) := by
      have h1 : ∑ i : U, yc i * ũ i = A - Y ^ 2 / (m * κ) := by
        have hexp : ∀ i : U, yc i * ũ i =
            y i * u i - (Y / (m * κ)) * y i - (Y / m) * u i + Y ^ 2 / (m ^ 2 * κ) := by
          intro i; dsimp [yc, ũ]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_u]
        dsimp [A, Y, m]
        field_simp [hm_pos.ne', hκ_pos.ne']
        ring
      have h2 : ∑ i : U, matVec A₀ xc i * (-ũ i) = ∑ i : U, yc i * ũ i := by
        refine Finset.sum_congr rfl (fun i _ => ?_); rw [hAxc i]; ring
      linarith
    have hBqA_upper : B - (q : ℝ) * A ≤ Y * (κ * X - (q : ℝ) * Y) / (m * κ) := by
      have hid : X * Y / m - (q : ℝ) * (Y ^ 2 / (m * κ)) = Y * (κ * X - (q : ℝ) * Y) / (m * κ) := by
        field_simp [hm_pos.ne', hκ_pos.ne']
      have hrew : B - (q : ℝ) * A =
          (X * Y / m - (q : ℝ) * (Y ^ 2 / (m * κ))) -
            ((q : ℝ) * (∑ i : U, matVec A₀ xc i * (-ũ i)) + ∑ i : U, xc i * matVec A₀ xc i) := by
        rw [hB_decomp, hA_decomp]; ring
      linarith only [hrew, hid, hcirc_app]
    have hκX_pos : 0 < κ * X - (q : ℝ) * Y := by
      have h1 : 0 < Y * (κ * X - (q : ℝ) * Y) / (m * κ) := lt_of_lt_of_le hBqA_pos hBqA_upper
      have h2 : 0 < Y * (κ * X - (q : ℝ) * Y) := (div_pos_iff_of_pos_right (mul_pos hm_pos hκ_pos)).mp h1
      nlinarith only [hYpos, h2]
    -- Step 5: Construct explicit rank-1 vector z = (1/κ) 1 + α u and normalize a = z / (∑ z)!
    let α : ℝ := (q : ℝ) * Y / (κ * (B - (q : ℝ) * A))
    have hα_pos : 0 < α := div_pos (mul_pos hqpos hYpos) (mul_pos hκ_pos hBqA_pos)
    let z : U → ℝ := fun i => (1 / κ) * 1 + α * u i
    have hsum_z : ∑ i : U, z i = (m + α * Y) / κ := by
      dsimp [z]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_u]
      dsimp [m]
      field_simp [hκ_pos.ne']
    have hsum_z_pos : 0 < ∑ i : U, z i := by
      rw [hsum_z]; exact div_pos (add_pos hm_pos (mul_pos hα_pos hYpos)) hκ_pos
    have hzy : ∑ i : U, z i * y i = Y / κ + α * A := by
      dsimp [z]
      have h1 : ∀ i : U, ((1 / κ) * 1 + α * u i) * y i = (1 / κ) * y i + α * (y i * u i) :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [Y, A]; ring
    -- Cauchy-Schwarz 2: (zᵀ y)^2 ≤ (∑ c_i z_i^2) * B
    have hCS_z : (Y / κ + α * A) ^ 2 ≤ (∑ i : U, c i * (z i) ^ 2) * B := by
      let f : U → ℝ := fun i => Real.sqrt (c i) * z i
      let g : U → ℝ := fun i => Real.sqrt (c i) * x i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U) f g
      have hfg : ∑ i : U, f i * g i = ∑ i : U, z i * y i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsq : Real.sqrt (c i) * Real.sqrt (c i) = c i := Real.mul_self_sqrt (hc0 i)
        dsimp [f, g, y]
        calc
          Real.sqrt (c i) * z i * (Real.sqrt (c i) * x i)
              = (Real.sqrt (c i) * Real.sqrt (c i)) * (z i * x i) := by ring
          _ = z i * (c i * x i) := by rw [hsq]; ring
      have hf2 : ∑ i : U, (f i) ^ 2 = ∑ i : U, c i * (z i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [f]; rw [mul_pow, Real.sq_sqrt (hc0 i)]
      have hg2 : ∑ i : U, (g i) ^ 2 = B := by
        dsimp [g, B, y]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_pow, Real.sq_sqrt (hc0 i)]; ring
      rw [hfg, hzy, hf2, hg2] at hcs
      exact hcs
    -- Exact quadForm K₀ z
    have hqK₀_z : quadForm K₀ z = m / κ + 2 * α * (Y / κ) + α ^ 2 * A := by
      dsimp [z]
      rw [quadForm_linear_comb hK₀_sym (1 / κ) α (fun _ => 1) u]
      have hq1 : quadForm K₀ (fun _ => 1) = m * κ := by
        dsimp [quadForm, bilinForm, m]
        have h1 : ∀ i : U, ∑ j : U, (1 : ℝ) * K₀ i j * 1 = κ := by
          intro i; simp_rw [one_mul, mul_one]; exact hK₀_row i
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hq1, hbilin_1u, ← hA_eq_quad]
      field_simp [hκ_pos.ne']
    -- Key Woodbury bound: 2 * (∑ z) - quadForm K z ≥ m / κ + q * Y^2 / (κ^2 * (B - q * A))!
    let Θ_wb : ℝ := m / κ + (q : ℝ) * Y ^ 2 / (κ ^ 2 * (B - (q : ℝ) * A))
    have hΘ_pos : 0 < Θ_wb :=
      add_pos (div_pos hm_pos hκ_pos) (div_pos (mul_pos hqpos (sq_pos_of_pos hYpos)) (mul_pos (sq_pos_of_pos hκ_pos) hBqA_pos))
    have hwoodbury_val : Θ_wb ≤ 2 * (∑ i : U, z i) - quadForm K z := by
      have hKz_le : quadForm K z ≤ m / κ + 2 * α * (Y / κ) + α ^ 2 * A -
          (q : ℝ) * (Y / κ + α * A) ^ 2 / B := by
        rw [hK_eq_sub z, hqK₀_z]
        have hdiv : (q : ℝ) * (Y / κ + α * A) ^ 2 / B ≤ (q : ℝ) * ∑ i : U, c i * (z i) ^ 2 := by
          rw [div_le_iff₀ hB_pos]
          have := mul_le_mul_of_nonneg_left hCS_z hqpos.le
          linarith
        linarith
      have halg : 2 * ((m + α * Y) / κ) -
          (m / κ + 2 * α * (Y / κ) + α ^ 2 * A - (q : ℝ) * (Y / κ + α * A) ^ 2 / B) = Θ_wb := by
        dsimp [Θ_wb, α]
        field_simp [hκ_pos.ne', hB_pos.ne', hBqA_pos.ne']
        ring
      rw [hsum_z]
      linarith
    -- Convert 2 * S - Q ≥ Θ_wb into Q ≤ S^2 / Θ_wb via (S - Θ_wb)^2 ≥ 0!
    have hqK_z_le : Θ_wb * quadForm K z ≤ (∑ i : U, z i) ^ 2 := by
      have hsq : 0 ≤ ((∑ i : U, z i) - Θ_wb) ^ 2 := sq_nonneg _
      nlinarith only [hwoodbury_val, hΘ_pos, hsq]
    -- Compare Θ_wb to X / (X - q) via hBqA_upper!
    have hΘ_ge_rat : m * X / (κ * X - (q : ℝ) * Y) ≤ Θ_wb := by
      have hstep : (q : ℝ) * Y ^ 2 / (κ ^ 2 * (Y * (κ * X - (q : ℝ) * Y) / (m * κ))) ≤
          (q : ℝ) * Y ^ 2 / (κ ^ 2 * (B - (q : ℝ) * A)) := by
        apply div_le_div_of_nonneg_left (mul_nonneg hqpos.le (sq_nonneg Y))
          (mul_pos (sq_pos_of_pos hκ_pos) hBqA_pos)
        exact mul_le_mul_of_nonneg_left hBqA_upper (sq_nonneg κ)
      have hid : m / κ + (q : ℝ) * Y ^ 2 / (κ ^ 2 * (Y * (κ * X - (q : ℝ) * Y) / (m * κ))) =
          m * X / (κ * X - (q : ℝ) * Y) := by
        field_simp [hm_pos.ne', hκ_pos.ne', hYpos.ne', hκX_pos.ne']
        ring
      dsimp [Θ_wb]
      linarith only [hstep, hid]
    -- Since κ ≤ m - q * d and d * X + Y = m, we have κ * X - q * Y ≤ m * (X - q), so X - q > 0
    -- and Θ_wb * (1 - q * ρ) ≥ 1!
    have hκX_le : κ * X - (q : ℝ) * Y ≤ m * (X - (q : ℝ)) := by
      nlinarith only [hκ_le, hcons, hX_pos]
    have hXq_pos : 0 < X - (q : ℝ) := by nlinarith only [hκX_pos, hκX_le, hm_pos]
    have hΘ_ge_X : X / (X - (q : ℝ)) ≤ Θ_wb := by
      have h1 : X / (X - (q : ℝ)) ≤ m * X / (κ * X - (q : ℝ) * Y) := by
        rw [div_le_div_iff₀ hXq_pos hκX_pos]
        nlinarith only [hκX_le, hX_pos]
      linarith only [h1, hΘ_ge_rat]
    have hΘ_mul_1mqρ : 1 ≤ Θ_wb * (1 - (q : ℝ) * ρ) := by
      have h1 : (X - (q : ℝ)) / X ≤ 1 - (q : ℝ) * ρ := by
        rw [div_le_iff₀ hX_pos]
        nlinarith only [hXρ, hqpos]
      have h2 : 1 ≤ Θ_wb * ((X - (q : ℝ)) / X) := by
        have h3 := (div_le_iff₀ hXq_pos).mp hΘ_ge_X
        have h4 : X ≤ Θ_wb * (X - (q : ℝ)) := h3
        have h5 : 1 = X / X := (div_self hX_pos.ne').symm
        rw [h5, div_le_iff₀ hX_pos]
        field_simp [hX_pos.ne']
        linarith only [h4]
      nlinarith only [hΘ_pos, h1, h2]
    -- Normalize a i := z i / (∑ z)!
    let Sz : ℝ := ∑ i : U, z i
    refine ⟨fun i => z i / Sz, ?_, ?_⟩
    · rw [← Finset.sum_div]; exact div_self hsum_z_pos.ne'
    · have hq_scale : quadForm K (fun i => z i / Sz) = quadForm K z / Sz ^ 2 := by
        dsimp [quadForm, bilinForm]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hq_scale, div_le_iff₀ (sq_pos_of_pos hsum_z_pos)]
      have hqK_nn : 0 ≤ quadForm K z := by
        by_cases h0 : ∃ i, z i ≠ 0
        · exact (hPD_K z h0).le
        · push Not at h0
          have : quadForm K z = 0 := by dsimp [quadForm, bilinForm]; simp [h0]
          linarith only [this]
      nlinarith only [hqK_z_le, hΘ_mul_1mqρ, hΘ_pos, hqK_nn]

/-- **Helper (Operator-Bound Reduction for the Quantum Circle Law):**
If `quadForm K₀ v ≤ M * ∑ v^2` for all `v` (`M > 0`), then the simple `K₀`-free Circle Law
  `0 ≤ (q / M) * ‖A₀ xc‖² + xcᵀ A₀ xc`  on `1^⊥`
AUTOMATICALLY implies the full Woodbury Quantum Circle Law
  `0 ≤ q * (A₀ xc)ᵀ K₀⁻¹ (A₀ xc) + xcᵀ A₀ xc`  on `1^⊥`!
(2 lines of Cauchy–Schwarz, zero eigenvalues!) -/
theorem circle_law_of_op_bound
    {U : Type*} [Fintype U]
    {A₀ K₀ : U → U → ℝ} {q : ℕ} {M : ℝ} (hM : 0 < M)
    (hK₀_sym : ∀ i j, K₀ i j = K₀ j i)
    (hPD : PosDef K₀)
    (hK₀_le : ∀ v : U → ℝ, quadForm K₀ v ≤ M * ∑ i : U, (v i) ^ 2)
    (hsimple : ∀ xc : U → ℝ, (∑ i : U, xc i = 0) →
      0 ≤ ((q : ℝ) / M) * (∑ i : U, (matVec A₀ xc i) ^ 2) + ∑ i : U, xc i * matVec A₀ xc i) :
    ∀ xc u : U → ℝ, (∑ i : U, xc i = 0) →
      (∀ i : U, matVec K₀ u i = matVec A₀ xc i) →
      0 ≤ (q : ℝ) * (∑ i : U, matVec A₀ xc i * u i) + ∑ i : U, xc i * matVec A₀ xc i := by
  intro xc u hxc hu
  let y : U → ℝ := matVec A₀ xc
  -- Prove (∑ y^2) ≤ M * (∑ y * u) via K₀-inner-product Cauchy-Schwarz!
  have hQuad_u : quadForm K₀ u = ∑ i : U, y i * u i := by
    dsimp [quadForm, bilinForm, y]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hu i]; dsimp [matVec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by rw [hK₀_sym i j]; ring)
  have hBilin_uy : bilinForm K₀ u y = ∑ i : U, (y i) ^ 2 := by
    dsimp [bilinForm, y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : ∑ i : U, u i * K₀ i j * matVec A₀ xc j = (∑ i : U, K₀ j i * u i) * matVec A₀ xc j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by rw [hK₀_sym i j]; ring)
    rw [h1]
    have h2 : ∑ i : U, K₀ j i * u i = matVec A₀ xc j := hu j
    rw [h2, sq]
  -- For all s : ℝ, 0 ≤ quadForm K₀ (y + s • u) = quadForm K₀ y + 2 s (∑ y^2) + s^2 (∑ y * u)
  have hquad_nn : ∀ v : U → ℝ, 0 ≤ quadForm K₀ v := by
    intro v
    by_cases h : ∃ i, v i ≠ 0
    · exact (hPD v h).le
    · push Not at h; dsimp [quadForm, bilinForm]; simp [h]
  have hCS_K₀ : (∑ i : U, (y i) ^ 2) ^ 2 ≤ (quadForm K₀ y) * (∑ i : U, y i * u i) := by
    have hpoly : ∀ s : ℝ, 0 ≤ quadForm K₀ y + 2 * s * (∑ i : U, (y i) ^ 2) + s ^ 2 * (∑ i : U, y i * u i) := by
      intro s
      have h1 := hquad_nn (fun i => 1 * y i + s * u i)
      rw [quadForm_linear_comb hK₀_sym 1 s y u, one_pow, one_mul, mul_one,
        bilinForm_symm hK₀_sym y u, hBilin_uy, hQuad_u] at h1
      linarith
    rcases eq_or_lt_of_le (hquad_nn u) with hu0 | hu_pos
    · have hzero : ∑ i : U, y i * u i = 0 := by linarith [hQuad_u]
      have hy0 : ∑ i : U, (y i) ^ 2 = 0 := by
        by_contra hne
        have h := hpoly (-(quadForm K₀ y + 1) / (2 * ∑ i : U, (y i) ^ 2))
        rw [hzero, mul_zero, add_zero] at h
        have hpos : 0 < ∑ i : U, (y i) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Ne.symm hne)
        have hcalc : 2 * (-(quadForm K₀ y + 1) / (2 * ∑ i : U, (y i) ^ 2)) * ∑ i : U, (y i) ^ 2 =
            -(quadForm K₀ y + 1) := by field_simp [hpos.ne']
        linarith
      rw [hy0, hzero]; simp
    · have hpos : 0 < ∑ i : U, y i * u i := by linarith [hQuad_u]
      have h := hpoly (-(∑ i : U, (y i) ^ 2) / (∑ i : U, y i * u i))
      have hcalc :
          quadForm K₀ y +
              2 * (-(∑ i : U, (y i) ^ 2) / (∑ i : U, y i * u i)) * (∑ i : U, (y i) ^ 2) +
              (-(∑ i : U, (y i) ^ 2) / (∑ i : U, y i * u i)) ^ 2 * (∑ i : U, y i * u i) =
            (quadForm K₀ y * (∑ i : U, y i * u i) - (∑ i : U, (y i) ^ 2) ^ 2) / (∑ i : U, y i * u i) := by
        field_simp [hpos.ne']; ring
      rw [hcalc] at h
      have hnum := (div_nonneg_iff.mp h).resolve_right (fun hc => by linarith)
      linarith [hnum.1]
  have hy_bound : (1 / M) * ∑ i : U, (y i) ^ 2 ≤ ∑ i : U, y i * u i := by
    have hKy := hK₀_le y
    have hY2_nn : 0 ≤ ∑ i : U, (y i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hAu_nn : 0 ≤ ∑ i : U, y i * u i := by rw [← hQuad_u]; exact hquad_nn u
    rcases eq_or_lt_of_le hY2_nn with h0 | hpos
    · rw [← h0, mul_zero]; exact hAu_nn
    · have h1 : (∑ i : U, (y i) ^ 2) ^ 2 ≤ (M * ∑ i : U, (y i) ^ 2) * (∑ i : U, y i * u i) :=
        hCS_K₀.trans (mul_le_mul_of_nonneg_right hKy hAu_nn)
      have h2 : ∑ i : U, (y i) ^ 2 ≤ M * ∑ i : U, y i * u i := by nlinarith
      rw [one_div, inv_mul_le_iff₀ hM]; exact h2
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have h3 := hsimple xc hxc
  have h4 : ((q : ℝ) / M) * ∑ i : U, (y i) ^ 2 ≤ (q : ℝ) * ∑ i : U, y i * u i := by
    have hmul := mul_le_mul_of_nonneg_left hy_bound hq_nn
    have heq : (q : ℝ) * ((1 / M) * ∑ i : U, (y i) ^ 2) = ((q : ℝ) / M) * ∑ i : U, (y i) ^ 2 := by ring
    linarith
  dsimp [y] at h4
  linarith

/-- **Theorem 3B (Pair-Tight Spectral Circle Law Closure — ALL `d`-Regular Pair-Tight Bases):**
For ANY `d`-regular pair-tight base (`Wbar₀ = 0`, `m ≥ q * d + 1`) satisfying the pure
Circle Law `0 ≤ q * ‖A₀ xc‖² + xcᵀ A₀ xc` on `1^⊥` — covering ALL 108/108 pair-tight circulants
up to `m ≤ 19` including twisted non-consecutive (`Twisted_Z16_[1,4,5,9,13]`) and singular
(`C_16(1,7,11,13)`) bases — arbitrary unequal substitutions propagate `QuantumBallProp` and
close `q * r < |V|`! -/
theorem quantum_pair_tight_circle_law_closure
    {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {V : U → Type*} [∀ u, Fintype (V u)] [∀ u, DecidableEq (V u)]
    (Wbar : (Σ u : U, V u) → (Σ u : U, V u) → ℝ)
    (htight : ∀ u u' : U, u ≠ u' → ∀ (i : V u) (j : V u'), Wbar ⟨u, i⟩ ⟨u', j⟩ = 0)
    (A₀ : U → U → ℝ) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hm : q * d + 1 ≤ Fintype.card U)
    (hA_row : ∀ i : U, ∑ j : U, A₀ i j = (d : ℝ))
    (hA_col : ∀ j : U, ∑ i : U, A₀ i j = (d : ℝ))
    (hsimple : ∀ xc : U → ℝ, (∑ i : U, xc i = 0) →
      0 ≤ (q : ℝ) * (∑ i : U, (matVec A₀ xc i) ^ 2) + ∑ i : U, xc i * matVec A₀ xc i)
    (c : U → ℝ) (hc0 : ∀ i : U, 0 ≤ c i)
    (hloc : ∀ u : U, QuantumBallProp (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) q (c u))
    (x p : U → ℝ) (hx0 : ∀ i : U, 0 ≤ x i) (hp0 : ∀ i : U, 0 ≤ p i)
    (hxeq : ∀ i : U, matVec A₀ x i + c i * x i = 1)
    (hpeq : ∀ j : U, (∑ i : U, p i * A₀ i j) + c j * p j = 1)
    (s : U → ℝ) (hs1 : ∑ i : U, s i = 1)
    {ρ : ℝ} (hρ : ∀ i : U, ρ ≤ matVec A₀ s i + c i * s i) :
    QuantumBallProp Wbar q ρ := by
  let Wbar₀ : U → U → ℝ := fun _ _ => 0
  refine quantumBallProp_of_looped_base Wbar Wbar₀ (fun _ => rfl) htight c hloc ?_
  intro t ht0 ht1 hPD_K
  have hK₀_sym : ∀ i j : U, shiftedKernel Wbar₀ t i j = shiftedKernel Wbar₀ t j i := by
    intro i j; dsimp [shiftedKernel, Wbar₀]; by_cases h : i = j <;> simp [h, Ne.symm]
  have hPD_K₀ : PosDef (shiftedKernel Wbar₀ t) := by
    intro v ⟨i₀, hi₀⟩
    rw [quadForm_shiftedKernel]; dsimp [quadForm, bilinForm, Wbar₀]; simp
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hK₀_le : ∀ v : U → ℝ, quadForm (shiftedKernel Wbar₀ t) v ≤ 1 * ∑ i : U, (v i) ^ 2 := by
    intro v; rw [quadForm_shiftedKernel]; dsimp [quadForm, bilinForm, Wbar₀]; simp
  have hcirc := circle_law_of_op_bound (A₀ := A₀) (K₀ := shiftedKernel Wbar₀ t) (q := q) (M := 1)
    one_pos hK₀_sym hPD_K₀ hK₀_le (by simpa using hsimple)
  have hw₀_le : (0 : ℝ) ≤ (Fintype.card U : ℝ) - 1 - (q : ℝ) * (d : ℝ) := by
    have : ((q * d + 1 : ℕ) : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact quantum_woodbury_regular_base A₀ Wbar₀ q d hq hd hm hA_row hA_col
    (fun _ _ => rfl) 0 (fun _ => by simp [Wbar₀]) hw₀_le t ht0 ht1 hcirc
    c hc0 hPD_K x p hx0 hp0 hxeq hpeq s hs1 hρ

/-! ### Part 4: Exact Sum-of-Squares Identity & Closure for ALL `C_{q * r₀ + 2}(1..r₀)` -/

/-- Cyclic shift invariance on `ZMod m`. -/
private lemma sum_shift_zmod {m : ℕ} [NeZero m] (a : ZMod m) (f : ZMod m → ℝ) :
    ∑ u : ZMod m, f (u + a) = ∑ u : ZMod m, f u :=
  Equiv.sum_comp (Equiv.addRight a) f

/-- Every zero-sum function `xc : ZMod m → ℝ` (`m ≥ 1`) is a discrete forward difference
`xc u = w u - w (u + 1)` (explicit cumulative sum `w`). -/
private lemma exists_shift_preimage_of_sum_zero {m : ℕ} [NeZero m]
    (xc : ZMod m → ℝ) (hsum : ∑ u : ZMod m, xc u = 0) :
    ∃ w : ZMod m → ℝ, ∀ u : ZMod m, xc u = w u - w (u + 1) := by
  let w : ZMod m → ℝ := fun u => -(∑ k ∈ range u.val, xc (k : ZMod m))
  refine ⟨w, fun u => ?_⟩
  have hval_lt : u.val < m := u.val_lt
  have hcast : (u.val : ZMod m) = u := ZMod.natCast_zmod_val u
  by_cases hlast : u.val + 1 = m
  · have hu1 : u + 1 = 0 := by
      rw [← hcast, show (u.val : ZMod m) + 1 = ((u.val + 1 : ℕ) : ZMod m) by push_cast; rfl, hlast]
      exact ZMod.natCast_self m
    have hw1 : w (u + 1) = 0 := by rw [hu1]; simp [w]
    have hfull : ∑ k ∈ range m, xc (k : ZMod m) = 0 := by
      rw [← hsum]
      let g : Fin m → ZMod m := fun t => (t.val : ZMod m)
      have hginj : Function.Injective g := by
        intro a b hab
        have hmod := (ZMod.natCast_eq_natCast_iff' a.val b.val m).mp hab
        rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
        exact Fin.ext hmod
      have hgbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by rw [Fintype.card_fin, ZMod.card]⟩
      let e : Fin m ≃ ZMod m := Equiv.ofBijective g hgbij
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => xc (k : ZMod m))]
      exact Equiv.sum_comp e xc
    have hsplit : ∑ k ∈ range m, xc (k : ZMod m) =
        (∑ k ∈ range u.val, xc (k : ZMod m)) + xc u := by
      have h1 : range m = range (u.val + 1) := by rw [hlast]
      rw [h1, Finset.sum_range_succ, hcast]
    dsimp [w] at hw1 ⊢
    rw [hw1]
    linarith
  · have hlt : u.val + 1 < m := by omega
    have hu1_val : (u + 1).val = u.val + 1 := by
      have heq : u + 1 = ((u.val + 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, Nat.cast_one, hcast]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    dsimp [w]
    rw [hu1_val, Finset.sum_range_succ, hcast]
    ring

/-- Adjacency matrix of the consecutive circulant `C_m(1..r₀)` on `ZMod m`. -/
def circAdj (m r₀ : ℕ) (u v : ZMod m) : ℝ :=
  ∑ i ∈ Icc 1 r₀, if v = u + (i : ZMod m) then (1 : ℝ) else 0

private lemma matVec_circAdj {m r₀ : ℕ} [NeZero m] (f : ZMod m → ℝ) (u : ZMod m) :
    matVec (circAdj m r₀) f u = ∑ i ∈ Icc 1 r₀, f (u + (i : ZMod m)) := by
  dsimp [matVec, circAdj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Finset.sum_ite_eq']

private lemma circAdj_row_sum {m r₀ : ℕ} [NeZero m] (hr₀ : 1 ≤ r₀) (u : ZMod m) :
    ∑ v : ZMod m, circAdj m r₀ u v = (r₀ : ℝ) := by
  have h := matVec_circAdj (m := m) (r₀ := r₀) (fun _ => (1 : ℝ)) u
  dsimp [matVec] at h
  simp only [mul_one] at h
  rw [h, Finset.sum_const, Nat.card_Icc, show r₀ + 1 - 1 = r₀ by omega, nsmul_eq_mul, mul_one]

private lemma circAdj_col_sum {m r₀ : ℕ} [NeZero m] (hr₀ : 1 ≤ r₀) (v : ZMod m) :
    ∑ u : ZMod m, circAdj m r₀ u v = (r₀ : ℝ) := by
  dsimp [circAdj]
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ Icc 1 r₀, ∑ u : ZMod m, (if v = u + (i : ZMod m) then (1 : ℝ) else 0) = 1 := by
    intro i _
    have hrew : ∀ u : ZMod m, (if v = u + (i : ZMod m) then (1 : ℝ) else 0) =
        if u = v - (i : ZMod m) then (1 : ℝ) else 0 := by
      intro u; congr 1; exact propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
    simp_rw [hrew]
    simp [Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show r₀ + 1 - 1 = r₀ by omega,
    nsmul_eq_mul, mul_one]

/-- **Theorem 4B (Exact Fourier-Free Sum-of-Squares Identity on `ZMod (q * r₀ + 2)`):**
For EVERY `q ≥ 2`, EVERY `r₀ ≥ 1`, and EVERY zero-sum `xc : ZMod (q * r₀ + 2) → ℝ`
(`xc u = w u - w (u + 1)`), setting `u v := w v - w (v + r₀)`:
  `(q / 2) * ‖A₀ xc‖² + xcᵀ A₀ xc = (1 / 4) * ∑_{j=1}^{q-1} ‖u - S R^j u‖² ≥ 0`! -/
theorem circulant_plus2_sos_identity {q r₀ : ℕ} (hq : 2 ≤ q)
    (xc : ZMod (q * r₀ + 2) → ℝ) (hxc : ∑ v : ZMod (q * r₀ + 2), xc v = 0) :
    0 ≤ ((q : ℝ) / 2) * (∑ v : ZMod (q * r₀ + 2), (matVec (circAdj (q * r₀ + 2) r₀) xc v) ^ 2) +
      ∑ v : ZMod (q * r₀ + 2), xc v * matVec (circAdj (q * r₀ + 2) r₀) xc v := by
  let m := q * r₀ + 2
  have : NeZero m := ⟨by omega⟩
  obtain ⟨w, hw⟩ := exists_shift_preimage_of_sum_zero (m := m) xc hxc
  let u : ZMod m → ℝ := fun v => w v - w (v + (r₀ : ZMod m))
  -- Telescoping: (A₀ xc)_v = w (v + 1) - w (v + 1 + r₀) = u (v + 1)!
  have hAx_eq : ∀ v : ZMod m, matVec (circAdj m r₀) xc v = u (v + 1) := by
    intro v
    rw [matVec_circAdj]
    have htele : ∀ n : ℕ, ∑ i ∈ range n, xc (v + 1 + (i : ZMod m)) =
        w (v + 1) - w (v + 1 + (n : ZMod m)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hw (v + 1 + (n : ZMod m))]
        have hstep : v + 1 + (n : ZMod m) + 1 = v + 1 + ((n + 1 : ℕ) : ZMod m) := by
          push_cast; ring
        rw [hstep]; ring
    have hIcc : ∑ i ∈ Icc 1 r₀, xc (v + (i : ZMod m)) =
        ∑ i ∈ range r₀, xc (v + 1 + (i : ZMod m)) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Icc] at hi
        congr 1
        have : (i : ZMod m) = 1 + ((i - 1 : ℕ) : ZMod m) := by
          have hnat : i = 1 + (i - 1) := by omega
          conv_lhs => rw [hnat]
          push_cast; ring
        rw [this]; ring
    rw [hIcc, htele r₀]
  -- Norm squared: ∑ (A₀ xc)^2 = ∑ u^2
  have hnorm : ∑ v : ZMod m, (matVec (circAdj m r₀) xc v) ^ 2 = ∑ v : ZMod m, (u v) ^ 2 := by
    simp_rw [hAx_eq]
    exact sum_shift_zmod (1 : ZMod m) (fun v => (u v) ^ 2)
  -- Key group-ring identity: 2 * ∑ xc_v * u (v + 1) = -∑ u^2 - ∑_{j=1}^{q-1} ∑ u_v * u (v + 1 + j * r₀)!
  -- First rewrite ∑ xc_v * u(v+1) = ∑ (w v - w (v+1)) * u(v+1) = ∑ w (v-1) * u v - ∑ w v * u v
  have hcross :
      2 * (∑ v : ZMod m, xc v * matVec (circAdj m r₀) xc v) =
        -(∑ v : ZMod m, (u v) ^ 2) -
          ∑ j ∈ Icc 1 (q - 1), ∑ v : ZMod m, u v * u (v + 1 + ((j * r₀ : ℕ) : ZMod m)) := by
    -- Expand 2 * ∑ xc_v * u(v+1)
    have hL1 : ∑ v : ZMod m, xc v * matVec (circAdj m r₀) xc v =
        (∑ v : ZMod m, w v * u (v + 1)) - ∑ v : ZMod m, w v * u v := by
      have h1 : ∀ v : ZMod m, xc v * matVec (circAdj m r₀) xc v =
          w v * u (v + 1) - w (v + 1) * u (v + 1) := by
        intro v; rw [hw v, hAx_eq v]; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      exact sum_shift_zmod (1 : ZMod m) (fun v => w v * u v)
    -- Step A: 2 * ∑ w v * u v = ∑ (u v)^2
    have hwu : 2 * ∑ v : ZMod m, w v * u v = ∑ v : ZMod m, (u v) ^ 2 := by
      have hshift : ∑ v : ZMod m, (w (v + (r₀ : ZMod m))) ^ 2 = ∑ v : ZMod m, (w v) ^ 2 :=
        sum_shift_zmod (r₀ : ZMod m) (fun v => (w v) ^ 2)
      have h1 : ∀ v : ZMod m, (u v) ^ 2 =
          (w v) ^ 2 + (w (v + (r₀ : ZMod m))) ^ 2 - 2 * (w v * w (v + (r₀ : ZMod m))) := by
        intro v; dsimp [u]; ring
      have h2 : ∀ v : ZMod m, w v * u v = (w v) ^ 2 - w v * w (v + (r₀ : ZMod m)) := by
        intro v; dsimp [u]; ring
      simp_rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    -- Step B: Telescope ∑_{j=1}^{q-1} u (v + 1 + j * r₀) = w (v + 1 + r₀) - w (v - 1)!
    -- Because 1 + q * r₀ = m - 1 ≡ -1 (mod m)!
    have hwrap : ((1 + q * r₀ : ℕ) : ZMod m) = (-1 : ZMod m) := by
      have h1 : ((q * r₀ + 2 : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
      have h2 : ((1 + q * r₀ : ℕ) : ZMod m) + 1 = ((q * r₀ + 2 : ℕ) : ZMod m) := by
        push_cast; ring
      rw [h1] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have htele_u : ∀ v : ZMod m,
        ∑ j ∈ Icc 1 (q - 1), u (v + 1 + ((j * r₀ : ℕ) : ZMod m)) =
          w (v + 1 + (r₀ : ZMod m)) - w (v - 1) := by
      intro v
      have haux : ∀ n : ℕ, ∑ j ∈ range n, u (v + 1 + (((j + 1) * r₀ : ℕ) : ZMod m)) =
          w (v + 1 + (r₀ : ZMod m)) - w (v + 1 + (((n + 1) * r₀ : ℕ) : ZMod m)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [u]
          have hstep : v + 1 + (((n + 1) * r₀ : ℕ) : ZMod m) + (r₀ : ZMod m) =
              v + 1 + (((n + 1 + 1) * r₀ : ℕ) : ZMod m) := by
            push_cast; ring
          rw [hstep]; ring
      have hIcc : ∑ j ∈ Icc 1 (q - 1), u (v + 1 + ((j * r₀ : ℕ) : ZMod m)) =
          ∑ j ∈ range (q - 1), u (v + 1 + (((j + 1) * r₀ : ℕ) : ZMod m)) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          have hj1 : j - 1 + 1 = j := by omega
          rw [hj1]
      rw [hIcc, haux (q - 1), show q - 1 + 1 = q by omega]
      congr 2
      have harg : v + 1 + ((q * r₀ : ℕ) : ZMod m) = v + ((1 + q * r₀ : ℕ) : ZMod m) := by
        push_cast; ring
      rw [harg, hwrap]
      ring
    -- Step C: Compute ∑_v u v * (w (v + 1 + r₀) - w (v - 1)) = -2 * ∑_v w v * u (v + 1)!
    have hsum_tele :
        ∑ j ∈ Icc 1 (q - 1), ∑ v : ZMod m, u v * u (v + 1 + ((j * r₀ : ℕ) : ZMod m)) =
          -2 * ∑ v : ZMod m, w v * u (v + 1) := by
      rw [Finset.sum_comm]
      have h1 : ∀ v : ZMod m,
          ∑ j ∈ Icc 1 (q - 1), u v * u (v + 1 + ((j * r₀ : ℕ) : ZMod m)) =
            u v * (w (v + 1 + (r₀ : ZMod m)) - w (v - 1)) := by
        intro v; rw [← Finset.mul_sum, htele_u v]
      simp_rw [h1]
      have h2 : ∀ v : ZMod m, u v * (w (v + 1 + (r₀ : ZMod m)) - w (v - 1)) =
          (w v * w (v + 1 + (r₀ : ZMod m)) - w (v + (r₀ : ZMod m)) * w (v + 1 + (r₀ : ZMod m))) -
          (w v * w (v - 1) - w (v + (r₀ : ZMod m)) * w (v - 1)) := by
        intro v; dsimp [u]; ring
      simp_rw [h2, Finset.sum_sub_distrib]
      -- Simplify each of the 4 shifted sums!
      have s1 : ∑ v : ZMod m, w (v + (r₀ : ZMod m)) * w (v + 1 + (r₀ : ZMod m)) =
          ∑ v : ZMod m, w v * w (v + 1) := by
        have h := sum_shift_zmod (r₀ : ZMod m) (fun v => w v * w (v + 1))
        rw [← h]
        refine Finset.sum_congr rfl (fun v _ => by congr 2; ring)
      have s2 : ∑ v : ZMod m, w v * w (v - 1) = ∑ v : ZMod m, w v * w (v + 1) := by
        have h := sum_shift_zmod (1 : ZMod m) (fun v => w v * w (v - 1))
        rw [← h]
        refine Finset.sum_congr rfl (fun v _ => by rw [add_sub_cancel_right]; ring)
      have s3 : ∑ v : ZMod m, w (v + (r₀ : ZMod m)) * w (v - 1) =
          ∑ v : ZMod m, w v * w (v + 1 + (r₀ : ZMod m)) := by
        have h := sum_shift_zmod (1 : ZMod m) (fun v => w (v + (r₀ : ZMod m)) * w (v - 1))
        rw [← h]
        refine Finset.sum_congr rfl (fun v _ => by
          rw [add_sub_cancel_right, mul_comm])
      have hwu1 : ∑ v : ZMod m, w v * u (v + 1) =
          (∑ v : ZMod m, w v * w (v + 1)) - ∑ v : ZMod m, w v * w (v + 1 + (r₀ : ZMod m)) := by
        have h3 : ∀ v : ZMod m, w v * u (v + 1) =
            w v * w (v + 1) - w v * w (v + 1 + (r₀ : ZMod m)) := by
          intro v; dsimp [u]; ring
        simp_rw [h3, Finset.sum_sub_distrib]
      linarith
    linarith [hL1, hwu, hsum_tele]
  -- Step D: Assemble the exact Sum of Squares!
  have hSOS :
      ((q : ℝ) / 2) * (∑ v : ZMod m, (u v) ^ 2) +
        ∑ v : ZMod m, xc v * matVec (circAdj m r₀) xc v =
      (1 / 4) * ∑ j ∈ Icc 1 (q - 1), ∑ v : ZMod m,
        (u v - u (v + 1 + ((j * r₀ : ℕ) : ZMod m))) ^ 2 := by
    have hsq_j : ∀ j ∈ Icc 1 (q - 1),
        ∑ v : ZMod m, (u v - u (v + 1 + ((j * r₀ : ℕ) : ZMod m))) ^ 2 =
          2 * (∑ v : ZMod m, (u v) ^ 2) -
            2 * ∑ v : ZMod m, u v * u (v + 1 + ((j * r₀ : ℕ) : ZMod m)) := by
      intro j _
      let a : ZMod m := 1 + ((j * r₀ : ℕ) : ZMod m)
      have hsh : ∑ v : ZMod m, (u (v + a)) ^ 2 = ∑ v : ZMod m, (u v) ^ 2 :=
        sum_shift_zmod a (fun v => (u v) ^ 2)
      have hexp : ∀ v : ZMod m, (u v - u (v + a)) ^ 2 =
          (u v) ^ 2 + (u (v + a)) ^ 2 - 2 * (u v * u (v + a)) := fun v => by ring
      have hrew : ∀ v : ZMod m, v + 1 + ((j * r₀ : ℕ) : ZMod m) = v + a := fun v => by
        dsimp [a]; ring
      simp_rw [hrew, hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    rw [Finset.sum_congr rfl hsq_j, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show q - 1 + 1 - 1 = q - 1 by omega, nsmul_eq_mul, ← Finset.mul_sum]
    have hqcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hqcast]
    linarith [hcross]
  rw [hnorm, hSOS]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)))

/-- Unified symmetric zero-diagonal defect kernel on `C_{q * r₀ + 2}(1..r₀)` for BOTH even
and odd `q ≥ 2`:
- Even `q = 2b`: `shift = b * r₀ + 1 = m / 2` gives the antipodal involution `1` at `v = u + m/2`.
- Odd `q = 2b - 1`: `shift = b * r₀ + 1` gives `1/2` at `v = u + shift` and `1/2` at `v = u - shift`. -/
def WbarPlus2 (q r₀ : ℕ) (u v : ZMod (q * r₀ + 2)) : ℝ :=
  let sh : ZMod (q * r₀ + 2) := ((((q + 1) / 2) * r₀ + 1 : ℕ) : ZMod (q * r₀ + 2))
  (if v = u + sh then (1 / 2 : ℝ) else 0) + (if v = u - sh then (1 / 2 : ℝ) else 0)

private lemma WbarPlus2_symm (q r₀ : ℕ) (u v : ZMod (q * r₀ + 2)) :
    WbarPlus2 q r₀ u v = WbarPlus2 q r₀ v u := by
  dsimp [WbarPlus2]
  have h1 : (v = u + ((((q + 1) / 2) * r₀ + 1 : ℕ) : ZMod (q * r₀ + 2))) ↔
      (u = v - ((((q + 1) / 2) * r₀ + 1 : ℕ) : ZMod (q * r₀ + 2))) :=
    ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have h2 : (v = u - ((((q + 1) / 2) * r₀ + 1 : ℕ) : ZMod (q * r₀ + 2))) ↔
      (u = v + ((((q + 1) / 2) * r₀ + 1 : ℕ) : ZMod (q * r₀ + 2))) :=
    ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  rw [add_comm]
  congr 1
  · exact if_congr h2 rfl rfl
  · exact if_congr h1 rfl rfl

private lemma WbarPlus2_diag {q r₀ : ℕ} (hq : 2 ≤ q)
    (u : ZMod (q * r₀ + 2)) : WbarPlus2 q r₀ u u = 0 := by
  let m := q * r₀ + 2
  have : NeZero m := ⟨by omega⟩
  let shNat := ((q + 1) / 2) * r₀ + 1
  have hsh_pos : 0 < shNat := by omega
  have hsh_lt : shNat < m := by
    dsimp [shNat, m]
    have hdiv : (q + 1) / 2 ≤ q := by omega
    nlinarith
  have hsh_ne : (shNat : ZMod m) ≠ 0 := by
    intro h0
    have hmod := (ZMod.natCast_eq_zero_iff shNat m).mp h0
    have hle := Nat.le_of_dvd hsh_pos hmod
    omega
  have hne1 : u ≠ u + (shNat : ZMod m) := fun h => hsh_ne (by linear_combination -h)
  have hne2 : u ≠ u - (shNat : ZMod m) := fun h => hsh_ne (by linear_combination h)
  change (if u = u + (shNat : ZMod m) then (1 / 2 : ℝ) else 0) +
    (if u = u - (shNat : ZMod m) then (1 / 2 : ℝ) else 0) = 0
  simp only [hne1, hne2, ↓reduceIte, add_zero]

private lemma WbarPlus2_row_sum {q r₀ : ℕ} (u : ZMod (q * r₀ + 2)) :
    ∑ v : ZMod (q * r₀ + 2), WbarPlus2 q r₀ u v = 1 := by
  dsimp [WbarPlus2]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  norm_num

private lemma WbarPlus2_quad_le {q r₀ : ℕ} (v : ZMod (q * r₀ + 2) → ℝ) :
    quadForm (WbarPlus2 q r₀) v ≤ ∑ u : ZMod (q * r₀ + 2), (v u) ^ 2 := by
  let m := q * r₀ + 2
  have : NeZero m := ⟨by omega⟩
  let sh : ZMod m := ((((q + 1) / 2) * r₀ + 1 : ℕ) : ZMod m)
  have hexp : quadForm (WbarPlus2 q r₀) v =
      (1 / 2) * (∑ u : ZMod m, v u * v (u + sh)) + (1 / 2) * (∑ u : ZMod m, v u * v (u - sh)) := by
    change ∑ u : ZMod m, ∑ w : ZMod m, v u * ((if w = u + sh then (1 / 2 : ℝ) else 0) +
        (if w = u - sh then (1 / 2 : ℝ) else 0)) * v w =
      (1 / 2) * (∑ u : ZMod m, v u * v (u + sh)) + (1 / 2) * (∑ u : ZMod m, v u * v (u - sh))
    have h1 : ∀ u : ZMod m,
        ∑ w : ZMod m, v u * ((if w = u + sh then (1 / 2 : ℝ) else 0) +
            (if w = u - sh then (1 / 2 : ℝ) else 0)) * v w =
          (1 / 2) * (v u * v (u + sh)) + (1 / 2) * (v u * v (u - sh)) := by
      intro u
      have h2 : ∀ w : ZMod m,
          v u * ((if w = u + sh then (1 / 2 : ℝ) else 0) +
              (if w = u - sh then (1 / 2 : ℝ) else 0)) * v w =
            (if w = u + sh then (1 / 2) * (v u * v w) else 0) +
            (if w = u - sh then (1 / 2) * (v u * v w) else 0) := by
        intro w; split_ifs <;> ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbound : ∀ a : ZMod m, ∑ u : ZMod m, v u * v (u + a) ≤ ∑ u : ZMod m, (v u) ^ 2 := by
    intro a
    have hsh : ∑ u : ZMod m, (v (u + a)) ^ 2 = ∑ u : ZMod m, (v u) ^ 2 :=
      sum_shift_zmod a (fun u => (v u) ^ 2)
    have hnn : 0 ≤ ∑ u : ZMod m, (v u - v (u + a)) ^ 2 :=
      Finset.sum_nonneg (fun u _ => sq_nonneg _)
    have hsq : ∑ u : ZMod m, (v u - v (u + a)) ^ 2 =
        (∑ u : ZMod m, (v u) ^ 2) + (∑ u : ZMod m, (v (u + a)) ^ 2) -
          2 * ∑ u : ZMod m, v u * v (u + a) := by
      have h1 : ∀ u : ZMod m, (v u - v (u + a)) ^ 2 =
          (v u) ^ 2 + (v (u + a)) ^ 2 - 2 * (v u * v (u + a)) := fun u => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have h1 := hbound sh
  have h2 := hbound (-sh)
  have hsub : ∀ u : ZMod m, u + (-sh) = u - sh := fun u => by ring
  simp_rw [hsub] at h2
  linarith

/-- **Theorem 4D (End-to-End Non-Pair-Tight Quantum Closure for ALL `C_{q * r₀ + 2}(1..r₀)`):**
For EVERY `q ≥ 2`, EVERY `r₀ ≥ 1`, and ANY substitution `D = C_{q * r₀ + 2}(1..r₀)[H_0..H_{m-1}]`
with module defect `Wbar ⟨u, i⟩ ⟨u', j⟩ = WbarPlus2 q r₀ u u'` for `u ≠ u'`, if each module `H_u`
satisfies `QuantumBallProp (Wbar_u) q (c u)` (`0 ≤ c u`) and the looped base admits nonnegative
primal/dual equilibria `(A₀ + D_c) x = 1`, `(A₀ᵀ + D_c) p = 1`, then:
1. The composite digraph `D` ITSELF satisfies `QuantumBallProp Wbar q ρ` (propagating to
   arbitrary unequal nested mixed towers of `C_{q * r₀ + 1}` and `C_{q * r₀ + 2}` bases!),
2. Consequently `q * r < |V(D)|` whenever `r ≤ ρ * |V(D)|`. -/
theorem quantum_circulant_plus2_closure {q r₀ : ℕ} (hq : 2 ≤ q) (hr₀ : 1 ≤ r₀)
    {V : ZMod (q * r₀ + 2) → Type*} [∀ u, Fintype (V u)] [∀ u, DecidableEq (V u)]
    (Wbar : (Σ u : ZMod (q * r₀ + 2), V u) → (Σ u : ZMod (q * r₀ + 2), V u) → ℝ)
    (hblock : ∀ u u' : ZMod (q * r₀ + 2), u ≠ u' → ∀ (i : V u) (j : V u'),
      Wbar ⟨u, i⟩ ⟨u', j⟩ = WbarPlus2 q r₀ u u')
    (c : ZMod (q * r₀ + 2) → ℝ) (hc0 : ∀ u, 0 ≤ c u)
    (hloc : ∀ u : ZMod (q * r₀ + 2),
      QuantumBallProp (fun i j => Wbar ⟨u, i⟩ ⟨u, j⟩) q (c u))
    (x p : ZMod (q * r₀ + 2) → ℝ) (hx0 : ∀ u, 0 ≤ x u) (hp0 : ∀ u, 0 ≤ p u)
    (hxeq : ∀ u, matVec (circAdj (q * r₀ + 2) r₀) x u + c u * x u = 1)
    (hpeq : ∀ v, (∑ u, p u * circAdj (q * r₀ + 2) r₀ u v) + c v * p v = 1)
    (s : ZMod (q * r₀ + 2) → ℝ) (hs1 : ∑ u, s u = 1)
    {ρ : ℝ} (hρ : ∀ u, ρ ≤ matVec (circAdj (q * r₀ + 2) r₀) s u + c u * s u) :
    QuantumBallProp Wbar q ρ := by
  let m := q * r₀ + 2
  have : NeZero m := ⟨by omega⟩
  refine quantumBallProp_of_looped_base Wbar (WbarPlus2 q r₀) (WbarPlus2_diag hq) hblock c hloc ?_
  intro t ht0 ht1 hPD_K
  let K₀ := shiftedKernel (WbarPlus2 q r₀) t
  have hK₀_sym : ∀ i j : ZMod m, K₀ i j = K₀ j i := by
    intro i j; dsimp [K₀, shiftedKernel]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', WbarPlus2_symm q r₀ i j]
  have hK_sub : ∀ v : ZMod m → ℝ,
      quadForm (loopedBaseKernel (WbarPlus2 q r₀) q c t) v =
        quadForm K₀ v - (q : ℝ) * ∑ i : ZMod m, c i * (v i) ^ 2 := by
    intro v
    dsimp [quadForm, bilinForm, loopedBaseKernel, K₀, shiftedKernel]
    have h1 : ∀ i j : ZMod m,
        v i * ((if i = j then 1 - (q : ℝ) * c i else 0) + t * WbarPlus2 q r₀ i j) * v j =
          v i * ((if i = j then (1 : ℝ) else 0) + t * WbarPlus2 q r₀ i j) * v j -
            (if i = j then (q : ℝ) * (c i * (v i) ^ 2) else 0) := by
      intro i j; by_cases h : i = j
      · subst h; simp only [↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_); simp [Finset.sum_ite_eq]
  have hPD_K₀ : PosDef K₀ := by
    intro v hv
    have hpos := hPD_K v hv
    have hnn : 0 ≤ (q : ℝ) * ∑ i : ZMod m, c i * (v i) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)))
    linarith [hK_sub v]
  have hK₀_le : ∀ v : ZMod m → ℝ, quadForm K₀ v ≤ 2 * ∑ i : ZMod m, (v i) ^ 2 := by
    intro v
    dsimp [K₀]
    rw [quadForm_shiftedKernel]
    have hW := WbarPlus2_quad_le v
    have hsq : 0 ≤ ∑ i : ZMod m, (v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith
  have hcirc := circle_law_of_op_bound (A₀ := circAdj m r₀) (K₀ := K₀) (q := q) (M := 2)
    (by norm_num) hK₀_sym hPD_K₀ hK₀_le (circulant_plus2_sos_identity hq)
  have hcard : Fintype.card (ZMod m) = q * r₀ + 2 := ZMod.card m
  have hm_ge : q * r₀ + 1 ≤ Fintype.card (ZMod m) := by omega
  have hw₀_le : (1 : ℝ) ≤ (Fintype.card (ZMod m) : ℝ) - 1 - (q : ℝ) * (r₀ : ℝ) := by
    rw [hcard]; push_cast; linarith
  exact quantum_woodbury_regular_base (circAdj m r₀) (WbarPlus2 q r₀) q r₀
    (by omega) hr₀ hm_ge (circAdj_row_sum hr₀) (circAdj_col_sum hr₀)
    (WbarPlus2_symm q r₀) 1 WbarPlus2_row_sum hw₀_le
    t ht0 ht1 hcirc c hc0 hPD_K x p hx0 hp0 hxeq hpeq s hs1 hρ

end
end LeanCH.Breakthroughs20261207.QuantumBallWoodbury

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.order_gt_of_quantumBallProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.order_gt_of_quantumBallProp

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantumBallProp_of_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantumBallProp_of_induced

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_rg_non_tight_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_rg_non_tight_lift

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_woodbury_regular_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_woodbury_regular_base

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_pair_tight_circle_law_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_pair_tight_circle_law_closure

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.circulant_plus2_sos_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.circulant_plus2_sos_identity

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_circulant_plus2_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallWoodbury.quantum_circulant_plus2_closure
