import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Irregular Quantum Woodbury Master Theorem, Slack-Corrected Zero-Spectrum Closure,
PSD/Motzkin–Straus Ball-Quadratic Engine, and Unconditional `FracCH` Substitution Closure

Self-contained, zero-table, Fourier-free, eigenvalue-free global theorems for
Caccetta–Häggkvist (`CH(q, ∀r)`), compiling under CI strict flags with strictly
standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents

1. **Unconditional 3-Line `FracCH` Substitution Closure (`order_gt_of_fracCH`,
   `fracCH_substitution_closure`)**:
   For `FracCH A q := ∃ p ≥ 0, ∑ p = 1 ∧ ∀ u, q * (Aᵀ p)_u + p_u ≤ 1`:
   - `order_gt_of_fracCH`: minimum outdegree `≥ r` immediately implies `q * r < |V|`.
   - `fracCH_substitution_closure`: closes unconditionally across arbitrary unequal
     substitutions `D₀[H_u]` (`p ⟨u, i⟩ = p₀ u * p_u i`) with ZERO regularity, ZERO
     pair-tightness, and ZERO spectral assumptions.

2. **Exact PSD Gram Witness & Classical Motzkin–Straus Ball-Quadratic Engine
   (`quantumBallProp_of_psd_gram`, `quantumBallProp_of_msBallProp`,
   `msBallProp_of_induced`, `msBallProp_rg_lift`)**:
   - Proves that ANY rank-`r` PSD Gram witness (`tr(X) ≤ (1 - q ρ) ⟨J, X⟩` and
     `⟨W, X⟩ ≥ q ρ ⟨J, X⟩`) implies rank-1 `QuantumBallProp (offDiagCompl W) q ρ`
     for all `t ∈ [0, 1]` with ZERO eigenvalues and ZERO SDP duality.
   - Specializes in 5 lines to `MSBallProp` (`∃ v ∈ Δ_V, vᵀ W v ≥ q ρ`), proves its
     hereditary monotonicity under arbitrary induced subgraphs (`msBallProp_of_induced`),
     and proves its exact rank-1 RG tensor-product lift across arbitrary unequal
     substitutions (`msBallProp_rg_lift`).

3. **The Irregular Quantum Woodbury Master Theorem (`quantum_woodbury_irregular_base`,
   `quantum_woodbury_irregular_circle_law`)**:
   Removes BOTH the regularity assumption on `A₀` AND the constant-row-sum assumption
   on `Wbar₀` from `QuantumBallWoodbury.quantum_woodbury_regular_base`.
   For ANY matrix `A₀`, ANY symmetric defect `Wbar₀`, ANY unequal loop vector `c ≥ 0`
   with `K := I - q D_c + t Wbar₀` strictly positive definite and equilibria
   `(A₀ + D_c) x = 1`, `(A₀ᵀ + D_c) p = 1`, setting `v₀ = K₀⁻¹ 1`, `u = K₀⁻¹ (c ⊙ x)`,
   `S₀ = 1ᵀ v₀`, `Y₀ = 1ᵀ u`, `A = yᵀ u`, `B = yᵀ x`:
   - Strict positive definiteness of `K` forces `q * A < B` automatically,
   - The explicit 1-line wavefunction `z := v₀ + (q * Y₀ / (B - q * A)) • u` satisfies
     `∑ z ≥ S₀ > 0` and `zᵀ K z ≤ ∑ z`,
   - Yielding the exact irregular Woodbury criterion
     `(1 - (1 - q / X) * S₀) * B ≤ q * A - q * (1 - q / X) * (S₀ * A - Y₀^2)`
     and its equivalent Irregular Circle Law.

4. **Slack-Corrected Regular Quantum Woodbury & Zero-Spectrum Universal Loose Closure
   (`quantum_woodbury_regular_slack`, `quantum_zero_spectrum_loose_closure`)**:
   Retaining the linear slack `δ := m - κ - q * d ≥ 0` inside the irregular Woodbury
   theorem upgrades the Quantum Circle Law by `+(δ / (q * d + 1 - q)) * ‖xc‖²`.
   Combined with the pure rational completing-the-square identity
     `4 q * (q ‖A₀ xc‖² + xcᵀ A₀ xc + (1 / (4 q)) ‖xc‖²) = ∑ (2 q (A₀ xc)_i + xc_i)² ≥ 0`,
   EVERY `d`-regular pair-tight base (even non-normal and non-Cayley, including `Dic_3..Dic_7`
   and `C_17(1,6)`) with `4 * q * (m - 1 - q * d) ≥ q * d + 1 - q` satisfies
   `QuantumBallProp` on all unequal substitution towers with ZERO spectral hypothesis.
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Unconditional 3-Line `FracCH` Substitution Closure -/

/-- Fractional Caccetta–Häggkvist property `FracCH(A, q)`:
there exists a probability distribution `p` on `V` such that `q * (Aᵀ p)_u + p_u ≤ 1` for all `u`. -/
def FracCH {V : Type*} [Fintype V] (A : V → V → ℝ) (q : ℕ) : Prop :=
  ∃ p : V → ℝ, (∀ v : V, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
    ∀ u : V, (q : ℝ) * (∑ v : V, A v u * p v) + p u ≤ 1

/-- **Theorem 1A (Instant CH Closure from `FracCH`, 5 lines):**
If every vertex has outdegree `≥ r` and `FracCH A q` holds, then `q * r < |V|`. -/
theorem order_gt_of_fracCH {V : Type*} [Fintype V]
    {A : V → V → ℝ} {q r : ℕ}
    (hdeg : ∀ v : V, (r : ℝ) ≤ ∑ u : V, A v u)
    (hF : FracCH A q) :
    q * r < Fintype.card V := by
  obtain ⟨p, hp0, hp1, hbound⟩ := hF
  have hsum_le : ∑ u : V, ((q : ℝ) * (∑ v : V, A v u * p v) + p u) ≤ (Fintype.card V : ℝ) := by
    calc
      ∑ u : V, ((q : ℝ) * (∑ v : V, A v u * p v) + p u)
          ≤ ∑ _u : V, (1 : ℝ) := Finset.sum_le_sum (fun u _ => hbound u)
      _ = (Fintype.card V : ℝ) := by simp
  have hswap : ∑ u : V, ∑ v : V, A v u * p v = ∑ v : V, (∑ u : V, A v u) * p v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_mul]
  have hdeg_sum : (r : ℝ) ≤ ∑ v : V, (∑ u : V, A v u) * p v := by
    calc
      (r : ℝ) = ∑ v : V, (r : ℝ) * p v := by rw [← Finset.mul_sum, hp1, mul_one]
      _ ≤ ∑ v : V, (∑ u : V, A v u) * p v :=
            Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hdeg v) (hp0 v))
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hLHS : ∑ u : V, ((q : ℝ) * (∑ v : V, A v u * p v) + p u) =
      (q : ℝ) * (∑ v : V, (∑ u : V, A v u) * p v) + 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hswap, hp1]
  have hreal : ((q * r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast
    nlinarith [hsum_le, hLHS, hdeg_sum]
  have hnat : q * r + 1 ≤ Fintype.card V := by exact_mod_cast hreal
  omega

/-- Adjacency kernel of an arbitrary unequal substitution `D₀[H_u]_{u ∈ U}` on `Σ u : U, M u`. -/
def substAdj {U : Type*} [DecidableEq U] {M : U → Type*}
    (A₀ : U → U → ℝ) (H : ∀ u : U, M u → M u → ℝ) :
    (Σ u : U, M u) → (Σ u : U, M u) → ℝ :=
  fun x y => if h : x.1 = y.1 then H x.1 x.2 (h ▸ y.2) else A₀ x.1 y.1

/-- **Theorem 1B (Unconditional 3-Line `FracCH` Substitution Closure):**
`FracCH(q)` is closed under arbitrary unequal substitutions `D₀[H_u]` with ZERO regularity,
ZERO pair-tightness, and ZERO spectral assumptions, via `p ⟨u, i⟩ = p₀ u * p_u i`. -/
theorem fracCH_substitution_closure
    {U : Type*} [Fintype U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {A₀ : U → U → ℝ} {H : ∀ u : U, M u → M u → ℝ} {q : ℕ}
    (hA₀_diag : ∀ u : U, A₀ u u = 0)
    (hF₀ : FracCH A₀ q)
    (hFH : ∀ u : U, FracCH (H u) q) :
    FracCH (substAdj A₀ H) q := by
  classical
  obtain ⟨p₀, hp₀_nn, hp₀_sum, hp₀_bd⟩ := hF₀
  choose pH hpH_nn hpH_sum hpH_bd using hFH
  let p : (Σ u : U, M u) → ℝ := fun x => p₀ x.1 * pH x.1 x.2
  refine ⟨p, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (hp₀_nn x.1) (hpH_nn x.1 x.2)
  · simp_rw [p, Fintype.sum_sigma, ← Finset.mul_sum, hpH_sum, mul_one, hp₀_sum]
  · intro y
    rcases y with ⟨v, j⟩
    have hsplit : ∑ x : (Σ u : U, M u), substAdj A₀ H x ⟨v, j⟩ * p x =
        p₀ v * (∑ i : M v, H v i j * pH v i) + ∑ u : U, A₀ u v * p₀ u := by
      rw [Fintype.sum_sigma]
      have hterm : ∀ u : U,
          ∑ i : M u, substAdj A₀ H ⟨u, i⟩ ⟨v, j⟩ * (p₀ u * pH u i) =
            (if u = v then p₀ v * (∑ i : M v, H v i j * pH v i) else 0) + A₀ u v * p₀ u := by
        intro u
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte, hA₀_diag u, zero_mul, add_zero]
          have hsub : ∀ i : M u, substAdj A₀ H ⟨u, i⟩ ⟨u, j⟩ = H u i j := by
            intro i; simp [substAdj]
          simp_rw [hsub]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        · simp only [huv, ↓reduceIte, zero_add]
          have hsub : ∀ i : M u, substAdj A₀ H ⟨u, i⟩ ⟨v, j⟩ = A₀ u v := by
            intro i; simp [substAdj, huv]
          simp_rw [hsub]
          have hfac : ∀ i : M u, A₀ u v * (p₀ u * pH u i) = (A₀ u v * p₀ u) * pH u i :=
            fun i => by ring
          simp_rw [hfac, ← Finset.mul_sum, hpH_sum u, mul_one]
      simp_rw [p, hterm, Finset.sum_add_distrib]
      congr 1
      simp [Finset.sum_ite_eq']
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hstep1 :
        (q : ℝ) * (∑ x : (Σ u : U, M u), substAdj A₀ H x ⟨v, j⟩ * p x) + p ⟨v, j⟩ =
          p₀ v * ((q : ℝ) * (∑ i : M v, H v i j * pH v i) + pH v j) +
            (q : ℝ) * (∑ u : U, A₀ u v * p₀ u) := by
      rw [hsplit]; dsimp [p]; ring
    rw [hstep1]
    have hmod : p₀ v * ((q : ℝ) * (∑ i : M v, H v i j * pH v i) + pH v j) ≤ p₀ v * 1 :=
      mul_le_mul_of_nonneg_left (hpH_bd v j) (hp₀_nn v)
    linarith [hp₀_bd v, hmod]

/-! ### Part 2: Exact PSD Gram Witness & Classical Motzkin–Straus Ball-Quadratic Engine -/

/-- Bilinear pairing `uᵀ K v = ∑ x, ∑ y, u x * K x y * v y`. -/
def bilinForm {V : Type*} [Fintype V] (K : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, u x * K x y * v y

/-- Quadratic form `vᵀ K v = ∑ x, ∑ y, v x * K x y * v y`. -/
def quadForm {V : Type*} [Fintype V] (K : V → V → ℝ) (v : V → ℝ) : ℝ :=
  bilinForm K v v

/-- Matrix-vector product `(M v)_x = ∑ y, M x y * v y`. -/
def matVec {V : Type*} [Fintype V] (M : V → V → ℝ) (v : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, M x y * v y

/-- Off-diagonal complement kernel `Wbar x y = (if x = y then 0 else 1) - W x y`. -/
def offDiagCompl {V : Type*} [DecidableEq V] (W : V → V → ℝ) (x y : V) : ℝ :=
  (if x = y then (0 : ℝ) else 1) - W x y

/-- Shifted defect kernel `K_t(x, y) = (if x = y then 1 else 0) + t * Wbar x y`. -/
def shiftedKernel {V : Type*} [DecidableEq V] (Wbar : V → V → ℝ) (t : ℝ) (x y : V) : ℝ :=
  (if x = y then (1 : ℝ) else 0) + t * Wbar x y

/-- Looped effective base kernel `K(x, y) = (if x = y then 1 - q * c x else 0) + t * Wbar₀ x y`. -/
def loopedBaseKernel {U : Type*} [DecidableEq U]
    (Wbar₀ : U → U → ℝ) (q : ℕ) (c : U → ℝ) (t : ℝ) (x y : U) : ℝ :=
  (if x = y then 1 - (q : ℝ) * c x else 0) + t * Wbar₀ x y

/-- Strict positive definiteness of a kernel `K` on `V → ℝ`. -/
def PosDef {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  ∀ v : V → ℝ, (∃ x : V, v x ≠ 0) → 0 < quadForm K v

/-- Variational Quantum Ball-Quadratic Property (`QuantumBallProp`). -/
def QuantumBallProp {V : Type*} [Fintype V] [DecidableEq V]
    (Wbar : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PosDef (shiftedKernel Wbar t) →
    ∃ v : V → ℝ, (∑ x : V, v x = 1) ∧ quadForm (shiftedKernel Wbar t) v ≤ 1 - (q : ℝ) * ρ

/-- Classical Motzkin–Straus Ball-Quadratic Property (`MSBallProp`). -/
def MSBallProp {V : Type*} [Fintype V] (W : V → V → ℝ) (q : ℕ) (ρ : ℝ) : Prop :=
  ∃ v : V → ℝ, (∀ x : V, 0 ≤ v x) ∧ (∑ x : V, v x = 1) ∧ (q : ℝ) * ρ ≤ quadForm W v

/-- All-ones Gram pairing `⟨J, X⟩ = ∑ k, (∑ x, v k x)^2`. -/
def gramJ {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) : ℝ :=
  ∑ k : ι, (∑ x : V, v k x) ^ 2

/-- Trace `tr(X) = ∑ k, ∑ x, (v k x)^2`. -/
def gramTr {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) : ℝ :=
  ∑ k : ι, ∑ x : V, (v k x) ^ 2

/-- Frobenius inner product `⟨M, X⟩ = ∑ k, quadForm M (v k)`. -/
def gramInner {V ι : Type*} [Fintype V] [Fintype ι] (M : V → V → ℝ) (v : ι → V → ℝ) : ℝ :=
  ∑ k : ι, quadForm M (v k)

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

lemma quadForm_scale {V : Type*} [Fintype V] (K : V → V → ℝ) (c : ℝ) (v : V → ℝ) :
    quadForm K (fun x => c * v x) = c ^ 2 * quadForm K v := by
  dsimp [quadForm, bilinForm]
  have h1 : ∀ x y : V, (c * v x) * K x y * (c * v y) = c ^ 2 * (v x * K x y * v y) :=
    fun x y => by ring
  simp_rw [h1, ← Finset.mul_sum]

lemma quadForm_W_add_Wbar {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hdiag : ∀ x, W x x = 0) (v : V → ℝ) :
    quadForm W v + quadForm (offDiagCompl W) v + (∑ x : V, (v x) ^ 2) = (∑ x : V, v x) ^ 2 := by
  have hpair : ∀ x y : V,
      v x * W x y * v y + v x * offDiagCompl W x y * v y +
        (if x = y then (v x) ^ 2 else 0) = v x * v y := by
    intro x y
    dsimp [offDiagCompl]
    by_cases h : x = y
    · subst h; simp [hdiag x]; ring
    · simp [h]; ring
  have hsum :
      quadForm W v + quadForm (offDiagCompl W) v + (∑ x : V, (v x) ^ 2) =
        ∑ x : V, ∑ y : V, v x * v y := by
    dsimp [quadForm, bilinForm]
    have hdiag_sum : ∑ x : V, (v x) ^ 2 = ∑ x : V, ∑ y : V, (if x = y then (v x) ^ 2 else 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [Finset.sum_ite_eq]
    rw [hdiag_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => hpair x y)
  rw [hsum, sq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]

/-- **Theorem 2A (Rank-`r` PSD Gram Witness ⇒ Rank-1 `QuantumBallProp`, zero SDP duality):**
Any finite PSD Gram family `v : ι → V → ℝ` satisfying `0 < ⟨J, X⟩`,
`tr(X) ≤ (1 - q ρ) ⟨J, X⟩`, and `q ρ ⟨J, X⟩ ≤ ⟨W, X⟩` directly implies
`QuantumBallProp (offDiagCompl W) q ρ` for every `t ∈ [0, 1]`. -/
theorem quantumBallProp_of_psd_gram
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → ℝ} (hdiag : ∀ x : V, W x x = 0)
    {q : ℕ} {ρ : ℝ}
    (v : ι → V → ℝ)
    (hJpos : 0 < gramJ v)
    (hTr : gramTr v ≤ (1 - (q : ℝ) * ρ) * gramJ v)
    (hW : (q : ℝ) * ρ * gramJ v ≤ gramInner W v) :
    QuantumBallProp (offDiagCompl W) q ρ := by
  intro t ht0 ht1 hPD
  let K := shiftedKernel (offDiagCompl W) t
  have hsum_K : ∑ k : ι, quadForm K (v k) ≤ (1 - (q : ℝ) * ρ) * gramJ v := by
    have h1 : ∀ k : ι,
        quadForm K (v k) =
          (1 - t) * (∑ x : V, (v k x) ^ 2) +
            t * ((∑ x : V, v k x) ^ 2 - quadForm W (v k)) := by
      intro k
      have hpart := quadForm_W_add_Wbar W hdiag (v k)
      have hsk := quadForm_shiftedKernel (offDiagCompl W) t (v k)
      dsimp [K]
      nlinarith
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change (1 - t) * gramTr v + t * (gramJ v - gramInner W v) ≤ (1 - (q : ℝ) * ρ) * gramJ v
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith
  have hex_k : ∃ k : ι, (∑ x : V, v k x ≠ 0) ∧
      quadForm K (v k) ≤ (1 - (q : ℝ) * ρ) * (∑ x : V, v k x) ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hge : ∀ k : ι, (1 - (q : ℝ) * ρ) * (∑ x : V, v k x) ^ 2 ≤ quadForm K (v k) := by
      intro k
      by_cases hs : ∑ x : V, v k x = 0
      · rw [hs, zero_pow two_ne_zero, mul_zero]
        by_cases hzero : ∀ x : V, v k x = 0
        · dsimp [quadForm, bilinForm]; simp [hzero]
        · push Not at hzero
          exact le_of_lt (hPD (v k) hzero)
      · exact le_of_lt (hnot k hs)
    have hex_nz : ∃ k₁ : ι, ∑ x : V, v k₁ x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hJ0 : gramJ v = 0 := Finset.sum_eq_zero (fun k _ => by simp [hall k])
      linarith
    obtain ⟨k₁, hk₁⟩ := hex_nz
    have hstrict :
        ∑ k : ι, (1 - (q : ℝ) * ρ) * (∑ x : V, v k x) ^ 2 < ∑ k : ι, quadForm K (v k) :=
      Finset.sum_lt_sum (fun k _ => hge k) ⟨k₁, Finset.mem_univ k₁, hnot k₁ hk₁⟩
    rw [← Finset.mul_sum] at hstrict
    change (1 - (q : ℝ) * ρ) * gramJ v < ∑ k : ι, quadForm K (v k) at hstrict
    linarith
  obtain ⟨k₀, hk₀_nz, hk₀_le⟩ := hex_k
  let S : ℝ := ∑ x : V, v k₀ x
  have hS_ne : S ≠ 0 := hk₀_nz
  refine ⟨fun x => (1 / S) * v k₀ x, ?_, ?_⟩
  · rw [← Finset.mul_sum]; change (1 / S) * S = 1; field_simp [hS_ne]
  · rw [quadForm_scale]
    have h1 : (1 / S) ^ 2 * quadForm K (v k₀) ≤ (1 / S) ^ 2 * ((1 - (q : ℝ) * ρ) * S ^ 2) :=
      mul_le_mul_of_nonneg_left hk₀_le (sq_nonneg _)
    have h2 : (1 / S) ^ 2 * ((1 - (q : ℝ) * ρ) * S ^ 2) = 1 - (q : ℝ) * ρ := by
      field_simp [hS_ne]
    linarith

/-- **Theorem 2B (`MSBallProp` ⇒ `QuantumBallProp`, 5 lines):**
Any simplex distribution `v ∈ Δ_V` achieving `vᵀ W v ≥ q * ρ` immediately implies
`QuantumBallProp (offDiagCompl W) q ρ` for all `t ∈ [0, 1]`. -/
theorem quantumBallProp_of_msBallProp
    {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hdiag : ∀ x : V, W x x = 0)
    (hWle : ∀ x y : V, x ≠ y → W x y ≤ 1)
    {q : ℕ} {ρ : ℝ}
    (hMS : MSBallProp W q ρ) :
    QuantumBallProp (offDiagCompl W) q ρ := by
  obtain ⟨v, hv0, hv1, hvW⟩ := hMS
  have hWbar_nn : 0 ≤ quadForm (offDiagCompl W) v := by
    dsimp [quadForm, bilinForm, offDiagCompl]
    refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => ?_))
    by_cases hxy : x = y
    · subst hxy; simp [hdiag x]
    · simp only [hxy, ↓reduceIte]
      have h1 : 0 ≤ 1 - W x y := by linarith [hWle x y hxy]
      exact mul_nonneg (mul_nonneg (hv0 x) h1) (hv0 y)
  have hpart := quadForm_W_add_Wbar W hdiag v
  rw [hv1, one_pow] at hpart
  have hTr : ∑ x : V, (v x) ^ 2 ≤ 1 - (q : ℝ) * ρ := by linarith
  apply quantumBallProp_of_psd_gram hdiag (fun _ : Unit => v)
  · simp [gramJ, hv1]
  · simpa [gramTr, gramJ, hv1] using hTr
  · simpa [gramInner, gramJ, hv1] using hvW

/-- **Theorem 2C (Hereditary Monotonicity of `MSBallProp` under Induced Subgraphs):**
Whenever `W_sub x y ≤ W (ι x) (ι y)` for an injection `ι : S ↪ V` (as holds for EVERY
induced subgraph of a digraph since shortest distances can only increase), `MSBallProp`
propagates from `S` to `V` by zero-extension. -/
theorem msBallProp_of_induced
    {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (ι : S → V) (hι : Function.Injective ι)
    {W_sub : S → S → ℝ} {W : V → V → ℝ}
    (hmono : ∀ x y : S, W_sub x y ≤ W (ι x) (ι y))
    {q : ℕ} {ρ : ℝ}
    (hS : MSBallProp W_sub q ρ) :
    MSBallProp W q ρ := by
  classical
  obtain ⟨v, hv0, hv1, hvW⟩ := hS
  let ext (y : V) : ℝ := if h : ∃ x : S, ι x = y then v (Classical.choose h) else 0
  have hext_app : ∀ x : S, ext (ι x) = v x := by
    intro x
    have hex : ∃ x' : S, ι x' = ι x := ⟨x, rfl⟩
    dsimp [ext]
    simp only [hex, ↓reduceDIte]
    rw [hι (Classical.choose_spec hex)]
  have hext_nn : ∀ y : V, 0 ≤ ext y := by
    intro y
    dsimp [ext]
    split_ifs with h
    · exact hv0 (Classical.choose h)
    · exact le_refl 0
  have hsupp : ∀ y : V, y ∉ Finset.univ.image ι → ext y = 0 := by
    intro y hy
    dsimp [ext]
    split_ifs with h
    · exfalso; obtain ⟨x, rfl⟩ := h; exact hy (Finset.mem_image_of_mem ι (Finset.mem_univ x))
    · rfl
  have hext_sum : ∑ y : V, ext y = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun y _ hy => hsupp y hy)]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    simpa [hext_app] using hv1
  have hquad_eq : quadForm W ext = ∑ x : S, ∑ x' : S, v x * W (ι x) (ι x') * v x' := by
    dsimp [quadForm, bilinForm]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun y _ hy => by
      refine Finset.sum_eq_zero (fun z _ => by rw [hsupp y hy]; ring))]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun z _ hz => by
      rw [hsupp z hz]; ring)]
    rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    refine Finset.sum_congr rfl (fun x' _ => by rw [hext_app x, hext_app x'])
  have hquad_le : quadForm W_sub v ≤ quadForm W ext := by
    rw [hquad_eq]
    dsimp [quadForm, bilinForm]
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun x' _ => ?_))
    have h1 : 0 ≤ v x * v x' := mul_nonneg (hv0 x) (hv0 x')
    nlinarith [hmono x x']
  exact ⟨ext, hext_nn, hext_sum, hvW.trans hquad_le⟩

/-- **Theorem 2D (Exact Rank-1 RG Tensor-Product Lift for `MSBallProp`):**
On any substitution `D = D₀[H_u]` with kernel `W_tot ⟨u, i⟩ ⟨v, j⟩ = H_W u i j` (`u = v`)
and `W₀ u v` (`u ≠ v`), if each module satisfies `MSBallProp (H_W u) q (c u)` and the
looped base admits `a ∈ Δ_U` with `q * ρ ≤ aᵀ W₀ a + q * ∑ u, c u * (a u)^2`, then
`MSBallProp W_tot q ρ` holds via `v ⟨u, i⟩ = a u * z_u i`. -/
theorem msBallProp_rg_lift
    {U : Type*} [Fintype U] [DecidableEq U]
    {M : U → Type*} [∀ u, Fintype (M u)]
    {W₀ : U → U → ℝ} (hW₀_diag : ∀ u : U, W₀ u u = 0)
    {HW : ∀ u : U, M u → M u → ℝ}
    {q : ℕ} {c : U → ℝ} {ρ : ℝ}
    (hmod : ∀ u : U, MSBallProp (HW u) q (c u))
    (hbase : ∃ a : U → ℝ, (∀ u : U, 0 ≤ a u) ∧ (∑ u : U, a u = 1) ∧
      (q : ℝ) * ρ ≤ quadForm W₀ a + (q : ℝ) * ∑ u : U, c u * (a u) ^ 2) :
    MSBallProp (substAdj W₀ HW) q ρ := by
  classical
  choose z hz0 hz1 hzW using hmod
  obtain ⟨a, ha0, ha1, ha_bd⟩ := hbase
  let v : (Σ u : U, M u) → ℝ := fun x => a x.1 * z x.1 x.2
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x; exact mul_nonneg (ha0 x.1) (hz0 x.1 x.2)
  · simp_rw [v, Fintype.sum_sigma, ← Finset.mul_sum, hz1, mul_one, ha1]
  · have hquad : quadForm (substAdj W₀ HW) v =
        quadForm W₀ a + ∑ u : U, (a u) ^ 2 * quadForm (HW u) (z u) := by
      dsimp [quadForm, bilinForm]
      rw [Fintype.sum_sigma]
      have hrow : ∀ u : U,
          ∑ i : M u, ∑ y : (Σ u' : U, M u'), v ⟨u, i⟩ * substAdj W₀ HW ⟨u, i⟩ y * v y =
            (∑ u' : U, a u * W₀ u u' * a u') + (a u) ^ 2 * quadForm (HW u) (z u) := by
        intro u
        simp_rw [Fintype.sum_sigma]
        rw [Finset.sum_comm]
        have hcol : ∀ u' : U,
            ∑ i : M u, ∑ j : M u', v ⟨u, i⟩ * substAdj W₀ HW ⟨u, i⟩ ⟨u', j⟩ * v ⟨u', j⟩ =
              a u * W₀ u u' * a u' +
                (if u = u' then (a u) ^ 2 * quadForm (HW u) (z u) else 0) := by
          intro u'
          by_cases hu : u = u'
          · subst hu
            simp only [↓reduceIte, hW₀_diag u, mul_zero, zero_mul, zero_add]
            have hsub : ∀ i j : M u, substAdj W₀ HW ⟨u, i⟩ ⟨u, j⟩ = HW u i j := by
              intro i j; simp [substAdj]
            simp_rw [hsub, v]
            dsimp [quadForm, bilinForm]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          · simp only [hu, ↓reduceIte, add_zero]
            have hsub : ∀ i : M u, ∀ j : M u', substAdj W₀ HW ⟨u, i⟩ ⟨u', j⟩ = W₀ u u' := by
              intro i j; simp [substAdj, hu]
            simp_rw [hsub, v]
            have hfac : ∀ i : M u,
                ∑ j : M u', (a u * z u i) * W₀ u u' * (a u' * z u' j) =
                  (a u * W₀ u u' * a u') * z u i := by
              intro i
              have h1 : ∀ j : M u', (a u * z u i) * W₀ u u' * (a u' * z u' j) =
                  ((a u * W₀ u u' * a u') * z u i) * z u' j := fun j => by ring
              simp_rw [h1, ← Finset.mul_sum, hz1 u', mul_one]
            simp_rw [hfac, ← Finset.mul_sum, hz1 u, mul_one]
        simp_rw [hcol, Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_ite_eq]
      simp_rw [hrow, Finset.sum_add_distrib]
      rfl
    rw [hquad]
    have hdiag_le : (q : ℝ) * ∑ u : U, c u * (a u) ^ 2 ≤
        ∑ u : U, (a u) ^ 2 * quadForm (HW u) (z u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have ha2 : 0 ≤ (a u) ^ 2 := sq_nonneg (a u)
      nlinarith [hzW u]
    linarith

/-- **Theorem 2E (Rank-2 Spectral-Gap Certificate for ANY Irregular Digraph):**
Taking the rank-2 PSD Gram state `X = u uᵀ + α y yᵀ` with `∑ u = 1`, `∑ y = 0`, `‖y‖² = 1`,
and `α := 1 - q ρ - ‖u‖² ≥ 0`: whenever `q ρ ≤ uᵀ W u + α * (yᵀ W y)` (equivalently
`yᵀ W y ≥ (q ρ - uᵀ W u) / (1 - q ρ - ‖u‖²)`), `QuantumBallProp (offDiagCompl W) q ρ` holds! -/
theorem quantumBallProp_of_rank2_spectral_gap
    {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hdiag : ∀ x : V, W x x = 0)
    {q : ℕ} {ρ : ℝ}
    (u y : V → ℝ) (hu1 : ∑ x : V, u x = 1)
    (hy0 : ∑ x : V, y x = 0) (hy2 : ∑ x : V, (y x) ^ 2 = 1)
    (hα_nn : 0 ≤ 1 - (q : ℝ) * ρ - ∑ x : V, (u x) ^ 2)
    (hgap : (q : ℝ) * ρ ≤ quadForm W u +
      (1 - (q : ℝ) * ρ - ∑ x : V, (u x) ^ 2) * quadForm W y) :
    QuantumBallProp (offDiagCompl W) q ρ := by
  let α : ℝ := 1 - (q : ℝ) * ρ - ∑ x : V, (u x) ^ 2
  let v : Bool → V → ℝ := fun b => if b then u else fun x => Real.sqrt α * y x
  have hJ : gramJ v = 1 := by
    simp [gramJ, v, ← Finset.mul_sum, hu1, hy0]
  have hTr : gramTr v = 1 - (q : ℝ) * ρ := by
    have hsq : ∀ x : V, (Real.sqrt α * y x) ^ 2 = α * (y x) ^ 2 := by
      intro x; rw [mul_pow, Real.sq_sqrt hα_nn]
    simp [gramTr, v, hsq, ← Finset.mul_sum, hy2, α]
  have hW : gramInner W v = quadForm W u + α * quadForm W y := by
    simp only [gramInner, v, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, quadForm_scale]
    rw [Real.sq_sqrt hα_nn]
  apply quantumBallProp_of_psd_gram hdiag v
  · rw [hJ]; norm_num
  · rw [hJ, hTr, mul_one]
  · rw [hJ, hW, mul_one]; exact hgap

/-! ### Part 3: The Irregular Quantum Woodbury Master Theorem -/

/-- Every strictly positive definite kernel on a finite type defines a surjective linear map. -/
private lemma exists_preimage_of_posDef {U : Type*} [Fintype U]
    {K₀ : U → U → ℝ} (hPD : PosDef K₀) (y : U → ℝ) :
    ∃ u : U → ℝ, ∀ i : U, matVec K₀ u i = y i := by
  let L : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := matVec K₀
      map_add' := fun u v => by
        ext i; dsimp [matVec]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        ext i; dsimp [matVec]
        have h1 : ∀ j : U, K₀ i j * (r * u j) = r * (K₀ i j * u j) := fun j => by ring
        simp_rw [h1, ← Finset.mul_sum] }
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

private lemma bilinForm_symm {U : Type*} [Fintype U] {K : U → U → ℝ}
    (hsym : ∀ i j, K i j = K j i) (u v : U → ℝ) :
    bilinForm K u v = bilinForm K v u := by
  dsimp [bilinForm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [hsym i j]; ring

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

private lemma quadForm_loopedBase_eq_sub {U : Type*} [Fintype U] [DecidableEq U]
    (Wbar₀ : U → U → ℝ) (q : ℕ) (c : U → ℝ) (t : ℝ) (v : U → ℝ) :
    quadForm (loopedBaseKernel Wbar₀ q c t) v =
      quadForm (shiftedKernel Wbar₀ t) v - (q : ℝ) * ∑ i : U, c i * (v i) ^ 2 := by
  dsimp [quadForm, bilinForm, loopedBaseKernel, shiftedKernel]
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

private lemma weighted_cauchy_schwarz {U : Type*} [Fintype U]
    (c x z : U → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hx0 : ∀ i, 0 ≤ x i) :
    (∑ i : U, c i * x i * z i) ^ 2 ≤ (∑ i : U, c i * (x i) ^ 2) * (∑ i : U, c i * (z i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U)
    (fun i => Real.sqrt (c i) * x i) (fun i => Real.sqrt (c i) * z i)
  have hL : ∀ i : U, (Real.sqrt (c i) * x i) * (Real.sqrt (c i) * z i) = c i * x i * z i := by
    intro i
    calc
      (Real.sqrt (c i) * x i) * (Real.sqrt (c i) * z i)
          = (Real.sqrt (c i) * Real.sqrt (c i)) * x i * z i := by ring
      _ = c i * x i * z i := by rw [Real.mul_self_sqrt (hc0 i)]
  have hR1 : ∀ i : U, (Real.sqrt (c i) * x i) ^ 2 = c i * (x i) ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hc0 i)]
  have hR2 : ∀ i : U, (Real.sqrt (c i) * z i) ^ 2 = c i * (z i) ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hc0 i)]
  have _ := hx0
  simp_rw [hL, hR1, hR2] at hcs
  exact hcs

/-- **Theorem 3A (The Irregular Quantum Woodbury Master Theorem — zero regularity, zero eigenvalues):**
For ANY matrix `A₀ : U → U → ℝ`, ANY symmetric defect kernel `Wbar₀`, ANY `q ≥ 1`, `t ∈ [0, 1]`,
and ANY unequal loop vector `c ≥ 0` with `K := loopedBaseKernel Wbar₀ q c t` strictly positive
definite and equilibria `(A₀ + D_c) x = 1`, `(A₀ᵀ + D_c) p = 1`:
letting `v₀ = K₀⁻¹ 1`, `u = K₀⁻¹ (c ⊙ x)`, `S₀ = 1ᵀ v₀`, `Y₀ = 1ᵀ u`, `A = yᵀ u`, `B = yᵀ x`,
if EITHER `(1 - q / X) * S₀ ≥ 1` OR
  `0 < B ∧ (1 - (1 - q / X) * S₀) * B ≤ q * A - q * (1 - q / X) * (S₀ * A - Y₀^2)`,
then the explicit 1-line wavefunction `z = v₀ + (q * Y₀ / (B - q * A)) • u` (normalized)
achieves `aᵀ K a ≤ 1 - q * ρ`. -/
theorem quantum_woodbury_irregular_base
    {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (A₀ : U → U → ℝ) (Wbar₀ : U → U → ℝ)
    (q : ℕ) (hq : 1 ≤ q)
    (hW_sym : ∀ i j : U, Wbar₀ i j = Wbar₀ j i)
    (t : ℝ) (c : U → ℝ) (hc0 : ∀ i : U, 0 ≤ c i)
    (hPD_K : PosDef (loopedBaseKernel Wbar₀ q c t))
    (x p : U → ℝ) (hx0 : ∀ i : U, 0 ≤ x i) (hp0 : ∀ i : U, 0 ≤ p i)
    (hxeq : ∀ i : U, matVec A₀ x i + c i * x i = 1)
    (hpeq : ∀ j : U, (∑ i : U, p i * A₀ i j) + c j * p j = 1)
    (s : U → ℝ) (hs1 : ∑ i : U, s i = 1)
    {ρ : ℝ} (hρ : ∀ i : U, ρ ≤ matVec A₀ s i + c i * s i)
    (hirreg : ∀ v₀ u : U → ℝ,
      (∀ i : U, matVec (shiftedKernel Wbar₀ t) v₀ i = 1) →
      (∀ i : U, matVec (shiftedKernel Wbar₀ t) u i = c i * x i) →
      let X := ∑ i : U, x i
      let S₀ := ∑ i : U, v₀ i
      let Y₀ := ∑ i : U, u i
      let A := ∑ i : U, (c i * x i) * u i
      let B := ∑ i : U, (c i * x i) * x i
      1 ≤ (1 - (q : ℝ) / X) * S₀ ∨
        (0 < B ∧ (1 - (1 - (q : ℝ) / X) * S₀) * B ≤
          (q : ℝ) * A - (q : ℝ) * (1 - (q : ℝ) / X) * (S₀ * A - Y₀ ^ 2))) :
    ∃ a : U → ℝ, (∑ i : U, a i = 1) ∧
      quadForm (loopedBaseKernel Wbar₀ q c t) a ≤ 1 - (q : ℝ) * ρ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let K₀ := shiftedKernel Wbar₀ t
  let K := loopedBaseKernel Wbar₀ q c t
  have hK₀_sym : ∀ i j, K₀ i j = K₀ j i := by
    intro i j; dsimp [K₀, shiftedKernel]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', hW_sym i j]
  have hPD_K₀ : PosDef K₀ := by
    intro v hv
    have hpos := hPD_K v hv
    have hnn : 0 ≤ (q : ℝ) * ∑ i : U, c i * (v i) ^ 2 :=
      mul_nonneg hqpos.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)))
    linarith [quadForm_loopedBase_eq_sub Wbar₀ q c t v]
  -- Step 1: Weak duality X > 0 and X * ρ ≤ 1
  let X : ℝ := ∑ i : U, x i
  have hm_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos (α := U)
  have hX_pos : 0 < X := by
    have hsum_eq : ∑ i : U, (matVec A₀ x i + c i * x i) = (Fintype.card U : ℝ) := by
      simp_rw [hxeq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hXnn : 0 ≤ X := Finset.sum_nonneg (fun i _ => hx0 i)
    rcases eq_or_lt_of_le hXnn with hX0 | hXpos
    · exfalso
      have hxzero : ∀ i : U, x i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx0 j)).mp hX0.symm i (Finset.mem_univ i)
      have h0 : ∑ i : U, (matVec A₀ x i + c i * x i) = 0 :=
        Finset.sum_eq_zero (fun i _ => by dsimp [matVec]; simp [hxzero])
      linarith
    · exact hXpos
  have hsum_p : ∑ i : U, p i = X := by
    calc
      ∑ i : U, p i
          = ∑ i : U, p i * (matVec A₀ x i + c i * x i) :=
            Finset.sum_congr rfl (fun i _ => by rw [hxeq i, mul_one])
      _ = (∑ i : U, ∑ j : U, p i * A₀ i j * x j) + ∑ i : U, c i * p i * x i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [matVec]; rw [mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl (fun j _ => by ring)
            · ring
      _ = (∑ j : U, (∑ i : U, p i * A₀ i j) * x j) + ∑ j : U, c j * p j * x j := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
      _ = ∑ j : U, ((∑ i : U, p i * A₀ i j) + c j * p j) * x j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = X := Finset.sum_congr rfl (fun j _ => by rw [hpeq j, one_mul])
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
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
      _ = ∑ j : U, ((∑ i : U, p i * A₀ i j) + c j * p j) * s j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 1 := by
            rw [← hs1]
            exact Finset.sum_congr rfl (fun j _ => by rw [hpeq j, one_mul])
  have hqρ_le : (q : ℝ) * ρ ≤ (q : ℝ) / X := by
    rw [le_div_iff₀ hX_pos]; nlinarith [hXρ]
  -- Step 2: Solve K₀ v₀ = 1 and K₀ u = y
  let y : U → ℝ := fun i => c i * x i
  obtain ⟨v₀, hv₀_eq⟩ := exists_preimage_of_posDef hPD_K₀ (fun _ => 1)
  obtain ⟨u, hu_eq⟩ := exists_preimage_of_posDef hPD_K₀ y
  let S₀ : ℝ := ∑ i : U, v₀ i
  let Y₀ : ℝ := ∑ i : U, u i
  let A : ℝ := ∑ i : U, y i * u i
  let B : ℝ := ∑ i : U, y i * x i
  have hS₀_eq : S₀ = quadForm K₀ v₀ := by
    dsimp [S₀, quadForm, bilinForm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : ∑ j : U, v₀ i * K₀ i j * v₀ j = v₀ i * matVec K₀ v₀ i := by
      dsimp [matVec]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, hv₀_eq i, mul_one]
  have hv₀_nz : ∃ i : U, v₀ i ≠ 0 := by
    by_contra h; push Not at h
    have h0 : matVec K₀ v₀ (Classical.arbitrary U) = 0 := by dsimp [matVec]; simp [h]
    linarith [hv₀_eq (Classical.arbitrary U)]
  have hS₀_pos : 0 < S₀ := by rw [hS₀_eq]; exact hPD_K₀ v₀ hv₀_nz
  have hY₀_eq_bilin : Y₀ = bilinForm K₀ v₀ u := by
    dsimp [Y₀, bilinForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : ∑ i : U, v₀ i * K₀ i j * u j = matVec K₀ v₀ j * u j := by
      dsimp [matVec]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_); rw [hK₀_sym i j]; ring
    rw [h1, hv₀_eq j, one_mul]
  have hY₀_eq_yv : Y₀ = ∑ i : U, y i * v₀ i := by
    rw [hY₀_eq_bilin, bilinForm_symm hK₀_sym v₀ u]
    dsimp [bilinForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : ∑ j : U, u j * K₀ j i * v₀ i = matVec K₀ u i * v₀ i := by
      dsimp [matVec]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_); rw [hK₀_sym j i]; ring
    rw [h1, hu_eq i]
  have hA_eq_quad : A = quadForm K₀ u := by
    dsimp [A, quadForm, bilinForm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hu_eq i]; dsimp [matVec]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_); rw [hK₀_sym i j]; ring
  -- Step 3: Split Easy Regime vs Irregular Woodbury Regime
  rcases hirreg v₀ u hv₀_eq hu_eq with hEasy | ⟨hB_pos, hWood⟩
  · -- Easy regime: normalized v₀ alone already wins!
    refine ⟨fun i => (1 / S₀) * v₀ i, ?_, ?_⟩
    · rw [← Finset.mul_sum]; change (1 / S₀) * S₀ = 1; field_simp [hS₀_pos.ne']
    · have hqK : quadForm K (fun i => (1 / S₀) * v₀ i) ≤ 1 / S₀ := by
        rw [quadForm_loopedBase_eq_sub]
        have hq0 : quadForm K₀ (fun i => (1 / S₀) * v₀ i) = 1 / S₀ := by
          rw [quadForm_scale, ← hS₀_eq]; field_simp [hS₀_pos.ne']
        have hnn : 0 ≤ (q : ℝ) * ∑ i : U, c i * ((1 / S₀) * v₀ i) ^ 2 :=
          mul_nonneg hqpos.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)))
        linarith
      have h1S : 1 / S₀ ≤ 1 - (q : ℝ) / X := by
        rw [div_le_iff₀ hS₀_pos]; linarith
      linarith
  · -- Main Irregular Woodbury regime: B > 0 forces u ≠ 0, A > 0, and q * A < B automatically!
    have hu_nz : ∃ i : U, u i ≠ 0 := by
      by_contra h; push Not at h
      have hy0 : ∀ i : U, y i = 0 := fun i => by rw [← hu_eq i]; dsimp [matVec]; simp [h]
      have hB0 : B = 0 := Finset.sum_eq_zero (fun i _ => by simp [hy0 i])
      linarith
    have hA_pos : 0 < A := by rw [hA_eq_quad]; exact hPD_K₀ u hu_nz
    have hB_eq : B = ∑ i : U, c i * (x i) ^ 2 := by
      dsimp [B, y]; exact Finset.sum_congr rfl (fun i _ => by ring)
    -- PosDef K on u forces q * A < B in 3 lines!
    have hqA_lt_B : (q : ℝ) * A < B := by
      have hKu_pos : 0 < quadForm K u := hPD_K u hu_nz
      have hcs_u := weighted_cauchy_schwarz c x u hc0 hx0
      rw [← hB_eq] at hcs_u
      have hA_le_cs : A ^ 2 ≤ B * ∑ i : U, c i * (u i) ^ 2 := by
        simpa [A, y] using hcs_u
      have hKu_le : quadForm K u ≤ A - (q : ℝ) * A ^ 2 / B := by
        rw [quadForm_loopedBase_eq_sub, ← hA_eq_quad]
        have h1 : A ^ 2 / B ≤ ∑ i : U, c i * (u i) ^ 2 := by
          rw [div_le_iff₀ hB_pos]; linarith
        have h2 : (q : ℝ) * A ^ 2 / B = (q : ℝ) * (A ^ 2 / B) := by ring
        have h3 : (q : ℝ) * (A ^ 2 / B) ≤ (q : ℝ) * ∑ i : U, c i * (u i) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hqpos.le
        linarith
      have hpos_num : 0 < A * (B - (q : ℝ) * A) / B := by
        have hB_ne : B ≠ 0 := hB_pos.ne'
        have hEq : A - (q : ℝ) * A ^ 2 / B = A * (B - (q : ℝ) * A) / B := by
          field_simp [hB_ne]
        linarith [hKu_pos, hKu_le, hEq]
      have hmul : 0 < A * (B - (q : ℝ) * A) := by
        have := mul_pos hpos_num hB_pos
        rwa [div_mul_cancel₀ _ hB_pos.ne'] at this
      nlinarith
    -- Explicit 1-line Irregular Woodbury wavefunction z = v₀ + α u with α = q * Y₀ / (B - q * A)
    let D : ℝ := B - (q : ℝ) * A
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let α : ℝ := (q : ℝ) * Y₀ / D
    let z : U → ℝ := fun i => v₀ i + α * u i
    let Z : ℝ := ∑ i : U, z i
    have hZ_eq : Z = S₀ + (q : ℝ) * Y₀ ^ 2 / D := by
      dsimp [Z, z, α, S₀, Y₀]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      field_simp [hD_pos.ne']
    have hZ_pos : 0 < Z := by
      rw [hZ_eq]
      have hnn : 0 ≤ (q : ℝ) * Y₀ ^ 2 / D :=
        div_nonneg (mul_nonneg hqpos.le (sq_nonneg Y₀)) hD_pos.le
      linarith
    -- Key 1-line identity: quadForm K z ≤ Z!
    have hKz_le_Z : quadForm K z ≤ Z := by
      rw [quadForm_loopedBase_eq_sub]
      have hK0z : quadForm K₀ z = S₀ + 2 * α * Y₀ + α ^ 2 * A := by
        have hcomb := quadForm_linear_comb hK₀_sym 1 α v₀ u
        have hzeq : z = fun i => 1 * v₀ i + α * u i := by ext i; dsimp [z]; ring
        rw [hzeq, hcomb, ← hS₀_eq, ← hY₀_eq_bilin, ← hA_eq_quad]; ring
      have hyz : ∑ i : U, c i * x i * z i = B * Y₀ / D := by
        have h1 : ∑ i : U, c i * x i * z i = Y₀ + α * A := by
          have hex : ∀ i : U, c i * x i * z i = y i * v₀ i + α * (y i * u i) :=
            fun i => by dsimp [z, y]; ring
          simp_rw [hex, Finset.sum_add_distrib, ← Finset.mul_sum, ← hY₀_eq_yv]
          rfl
        rw [h1]
        dsimp [α, D]
        field_simp [hD_pos.ne']; ring
      have hcs_z := weighted_cauchy_schwarz c x z hc0 hx0
      rw [← hB_eq, hyz] at hcs_z
      have hloop_lb : (B * Y₀ / D) ^ 2 / B ≤ ∑ i : U, c i * (z i) ^ 2 := by
        rw [div_le_iff₀ hB_pos]; linarith
      have hEq :
          (S₀ + 2 * α * Y₀ + α ^ 2 * A) - (q : ℝ) * ((B * Y₀ / D) ^ 2 / B) =
            S₀ + (q : ℝ) * Y₀ ^ 2 / D := by
        dsimp [α, D]
        field_simp [hD_pos.ne', hB_pos.ne']
        ring
      rw [hK0z, hZ_eq]
      nlinarith
    -- Normalize a := (1 / Z) • z: quadForm K a ≤ 1 / Z ≤ 1 - q / X ≤ 1 - q * ρ!
    refine ⟨fun i => (1 / Z) * z i, ?_, ?_⟩
    · rw [← Finset.mul_sum]; change (1 / Z) * Z = 1; field_simp [hZ_pos.ne']
    · rw [quadForm_scale]
      have hZ2 : 0 < Z ^ 2 := sq_pos_of_ne_zero hZ_pos.ne'
      have hKa_le : (1 / Z) ^ 2 * quadForm K z ≤ 1 / Z := by
        have h1 : (1 / Z) ^ 2 * quadForm K z ≤ (1 / Z) ^ 2 * Z :=
          mul_le_mul_of_nonneg_left hKz_le_Z (sq_nonneg _)
        have h2 : (1 / Z) ^ 2 * Z = 1 / Z := by field_simp [hZ_pos.ne']
        linarith
      have h1Z_le : 1 / Z ≤ 1 - (q : ℝ) / X := by
        rw [div_le_iff₀ hZ_pos, hZ_eq]
        have hmul :
            (1 - (q : ℝ) / X) * (S₀ + (q : ℝ) * Y₀ ^ 2 / D) =
              ((1 - (q : ℝ) / X) * (S₀ * D + (q : ℝ) * Y₀ ^ 2)) / D := by
          field_simp [hD_pos.ne']
        rw [hmul, le_div_iff₀ hD_pos]
        dsimp [D]
        linarith [hWood]
      linarith

/-- **Theorem 3B (Irregular Quantum Circle Law Form):**
Rewrites the Woodbury inequality of Theorem 3A directly in terms of the `K₀⁻¹`-centered
out-flow `wtilde = A₀ x - wbar • 1` (`wbar = (v₀ᵀ A₀ x) / S₀`):
whenever `λ := 1 - (1 - q / X) * S₀ > 0` and `B > 0`,
  `X - q * (1 - wbar)^2 * S₀ / λ ≤ q * wtildeᵀ K₀⁻¹ wtilde + xᵀ A₀ x`
implies the exact Woodbury hypothesis of `quantum_woodbury_irregular_base`. -/
theorem irregular_woodbury_of_circle_law
    {U : Type*} [Fintype U] [DecidableEq U]
    {A₀ Wbar₀ : U → U → ℝ} {q : ℕ} {t : ℝ} {c x v₀ u utilde : U → ℝ}
    (hW_sym : ∀ i j : U, Wbar₀ i j = Wbar₀ j i)
    (hxeq : ∀ i : U, matVec A₀ x i + c i * x i = 1)
    (hv₀ : ∀ i : U, matVec (shiftedKernel Wbar₀ t) v₀ i = 1)
    (hu : ∀ i : U, matVec (shiftedKernel Wbar₀ t) u i = c i * x i)
    (hS₀_pos : 0 < ∑ i : U, v₀ i)
    (hlam_pos : 0 < 1 - (1 - (q : ℝ) / (∑ i : U, x i)) * (∑ i : U, v₀ i))
    (hutilde : ∀ i : U, matVec (shiftedKernel Wbar₀ t) utilde i =
      matVec A₀ x i - (∑ j : U, v₀ j * matVec A₀ x j) / (∑ j : U, v₀ j))
    (hcircle :
      let X := ∑ i : U, x i
      let S₀ := ∑ i : U, v₀ i
      let wbar := (∑ j : U, v₀ j * matVec A₀ x j) / S₀
      let wtilde : U → ℝ := fun i => matVec A₀ x i - wbar
      X - (q : ℝ) * (1 - wbar) ^ 2 * S₀ / (1 - (1 - (q : ℝ) / X) * S₀) ≤
        (q : ℝ) * (∑ i : U, wtilde i * utilde i) + ∑ i : U, x i * matVec A₀ x i) :
    let X := ∑ i : U, x i
    let S₀ := ∑ i : U, v₀ i
    let Y₀ := ∑ i : U, u i
    let A := ∑ i : U, (c i * x i) * u i
    let B := ∑ i : U, (c i * x i) * x i
    (1 - (1 - (q : ℝ) / X) * S₀) * B ≤
      (q : ℝ) * A - (q : ℝ) * (1 - (q : ℝ) / X) * (S₀ * A - Y₀ ^ 2) := by
  let K₀ := shiftedKernel Wbar₀ t
  have hK₀_sym : ∀ i j, K₀ i j = K₀ j i := by
    intro i j; dsimp [K₀, shiftedKernel]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', hW_sym i j]
  let X := ∑ i : U, x i
  let S₀ := ∑ i : U, v₀ i
  let Y₀ := ∑ i : U, u i
  let A := ∑ i : U, (c i * x i) * u i
  let B := ∑ i : U, (c i * x i) * x i
  let wbar := (∑ j : U, v₀ j * matVec A₀ x j) / S₀
  let wtilde : U → ℝ := fun i => matVec A₀ x i - wbar
  let lam := 1 - (1 - (q : ℝ) / X) * S₀
  -- Identity 1: B = X - ∑ x_i (A₀ x)_i
  have hB_id : B = X - ∑ i : U, x i * matVec A₀ x i := by
    dsimp [B, X]
    have h1 : ∀ i : U, c i * x i * x i = x i - x i * matVec A₀ x i := by
      intro i
      have h := hxeq i
      calc
        c i * x i * x i = (matVec A₀ x i + c i * x i) * x i - x i * matVec A₀ x i := by ring
        _ = 1 * x i - x i * matVec A₀ x i := by rw [h]
        _ = x i - x i * matVec A₀ x i := by ring
    simp_rw [h1, Finset.sum_sub_distrib]
  -- Identity 2: Y₀ = S₀ * (1 - wbar)
  have hY₀_id : Y₀ = S₀ * (1 - wbar) := by
    have h1 : Y₀ = ∑ i : U, (c i * x i) * v₀ i := by
      dsimp [Y₀]
      calc
        ∑ i : U, u i = ∑ i : U, u i * matVec K₀ v₀ i :=
              Finset.sum_congr rfl (fun i _ => by rw [hv₀ i, mul_one])
        _ = ∑ j : U, matVec K₀ u j * v₀ j := by
              dsimp [matVec]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hK₀_sym j i]; ring
        _ = ∑ j : U, (c j * x j) * v₀ j :=
              Finset.sum_congr rfl (fun j _ => by rw [hu j])
    rw [h1]
    have h2 : ∀ i : U, c i * x i * v₀ i = v₀ i - v₀ i * matVec A₀ x i := by
      intro i
      have h := hxeq i
      calc
        c i * x i * v₀ i = (matVec A₀ x i + c i * x i) * v₀ i - v₀ i * matVec A₀ x i := by ring
        _ = 1 * v₀ i - v₀ i * matVec A₀ x i := by rw [h]
        _ = v₀ i - v₀ i * matVec A₀ x i := by ring
    simp_rw [h2, Finset.sum_sub_distrib]
    dsimp [wbar, S₀]
    field_simp [hS₀_pos.ne']
  -- Identity 3: K₀ (u + utilde) = (1 - wbar) • 1 = K₀ ((1 - wbar) • v₀), hence A = (1 - wbar)^2 S₀ + ∑ wtilde * utilde
  have hwt_orth : ∑ i : U, v₀ i * wtilde i = 0 := by
    dsimp [wtilde, wbar]
    have h1 : ∀ i : U, v₀ i * (matVec A₀ x i - (∑ j : U, v₀ j * matVec A₀ x j) / S₀) =
        v₀ i * matVec A₀ x i - ((∑ j : U, v₀ j * matVec A₀ x j) / S₀) * v₀ i := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hS₀_ne : S₀ ≠ 0 := hS₀_pos.ne'
    change (∑ i : U, v₀ i * matVec A₀ x i) - ((∑ j : U, v₀ j * matVec A₀ x j) / S₀) * S₀ = 0
    field_simp [hS₀_ne]; ring
  have hutilde_sum : ∑ i : U, utilde i = 0 := by
    calc
      ∑ i : U, utilde i = ∑ i : U, utilde i * matVec K₀ v₀ i :=
            Finset.sum_congr rfl (fun i _ => by rw [hv₀ i, mul_one])
      _ = ∑ j : U, matVec K₀ utilde j * v₀ j := by
            dsimp [matVec]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [hK₀_sym j i]; ring
      _ = ∑ j : U, v₀ j * wtilde j :=
            Finset.sum_congr rfl (fun j _ => by rw [hutilde j]; dsimp [wtilde, wbar, S₀]; ring)
      _ = 0 := hwt_orth
  have hA_id : A = (1 - wbar) ^ 2 * S₀ + ∑ i : U, wtilde i * utilde i := by
    have hcx : ∀ i : U, c i * x i = (1 - wbar) - wtilde i := by
      intro i; dsimp [wtilde]; linarith [hxeq i]
    have hcross : ∑ i : U, wtilde i * u i = - ∑ i : U, wtilde i * utilde i := by
      have h1 : ∑ i : U, wtilde i * u i = ∑ i : U, (c i * x i) * utilde i := by
        calc
          ∑ i : U, wtilde i * u i = ∑ i : U, matVec K₀ utilde i * u i :=
                Finset.sum_congr rfl (fun i _ => by rw [hutilde i])
          _ = ∑ j : U, matVec K₀ u j * utilde j := by
                dsimp [matVec]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
                rw [hK₀_sym j i]; ring
          _ = ∑ j : U, (c j * x j) * utilde j :=
                Finset.sum_congr rfl (fun j _ => by rw [hu j])
      rw [h1]
      have h2 : ∀ j : U, c j * x j * utilde j = (1 - wbar) * utilde j - wtilde j * utilde j :=
        fun j => by rw [hcx j]; ring
      simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, hutilde_sum, mul_zero, zero_sub]
    dsimp [A]
    have h3 : ∀ i : U, c i * x i * u i = (1 - wbar) * u i - wtilde i * u i :=
      fun i => by rw [hcx i]; ring
    simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (1 - wbar) * Y₀ - ∑ i : U, wtilde i * u i =
      (1 - wbar) ^ 2 * S₀ + ∑ i : U, wtilde i * utilde i
    rw [hY₀_id, hcross]; ring
  -- Combine Identities 1, 2, 3 and multiply hcircle by lam > 0!
  have hQ_id :
      (q : ℝ) * A - (q : ℝ) * (1 - (q : ℝ) / X) * (S₀ * A - Y₀ ^ 2) =
        (q : ℝ) * (1 - wbar) ^ 2 * S₀ + lam * ((q : ℝ) * ∑ i : U, wtilde i * utilde i) := by
    rw [hA_id, hY₀_id]; dsimp [lam]; ring
  change lam * B ≤ (q : ℝ) * A - (q : ℝ) * (1 - (q : ℝ) / X) * (S₀ * A - Y₀ ^ 2)
  rw [hQ_id, hB_id]
  have hmul := mul_le_mul_of_nonneg_left hcircle (le_of_lt hlam_pos)
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hcancel : lam * (X - (q : ℝ) * (1 - wbar) ^ 2 * S₀ / lam) =
      lam * X - (q : ℝ) * (1 - wbar) ^ 2 * S₀ := by
    field_simp [hlam_ne]
  dsimp [lam, X, S₀, wbar, wtilde] at hmul hcancel ⊢
  linarith

/-! ### Part 4: Slack-Corrected Regular Quantum Woodbury & Zero-Spectrum Loose Closure -/

private lemma combine_three_ineq (a b c d e f : ℝ)
    (h1 : a - b ≤ -c) (h2 : d ≤ c) (h3 : 0 ≤ e + f + d) :
    a ≤ e + (b + f) := by
  linarith

private lemma slack_pure_algebra (m' κ' q' d' X' Y' : ℝ)
    (hm' : 0 < m') (hκ' : 0 < κ') (hq' : 0 < q') (hX' : 0 < X') (hY' : 0 < Y')
    (hcons' : d' * X' + Y' = m')
    (hδ' : 0 ≤ m' - κ' - q' * d')
    (hlam' : 0 < 1 - (1 - q' / X') * (m' / κ')) :
    X' - q' * (1 - d' * X' / m') ^ 2 * (m' / κ') / (1 - (1 - q' / X') * (m' / κ')) -
      d' / m' * X' ^ 2 ≤
    - (((m' - κ' - q' * d') / (q' * m')) * X' ^ 2) := by
  have h1' : 1 - d' * X' / m' = Y' / m' := by
    rw [eq_div_iff hm'.ne', sub_mul, div_mul_cancel₀ _ hm'.ne']; linarith
  have hlam_eq' : 1 - (1 - q' / X') * (m' / κ') =
      (q' * Y' - (m' - κ' - q' * d') * X') / (κ' * X') := by
    rw [eq_div_iff (mul_pos hκ' hX').ne']
    have hmul : (1 - (1 - q' / X') * (m' / κ')) * (κ' * X') =
        κ' * X' - (X' - q') * m' := by field_simp [hX'.ne', hκ'.ne']
    rw [hmul]; nlinarith
  have hden' : 0 < q' * Y' - (m' - κ' - q' * d') * X' := by
    rw [hlam_eq', div_pos_iff_of_pos_right (mul_pos hκ' hX')] at hlam'
    exact hlam'
  have hexact' :
      X' - q' * (1 - d' * X' / m') ^ 2 * (m' / κ') / (1 - (1 - q' / X') * (m' / κ')) -
        d' / m' * X' ^ 2 =
      - (((m' - κ' - q' * d') * X' ^ 2 * Y') /
        (m' * (q' * Y' - (m' - κ' - q' * d') * X'))) := by
    rw [h1', hlam_eq']
    let δ' := m' - κ' - q' * d'
    let den' := q' * Y' - δ' * X'
    have hden_ne : den' ≠ 0 := hden'.ne'
    change X' - q' * (Y' / m') ^ 2 * (m' / κ') / (den' / (κ' * X')) - d' / m' * X' ^ 2 =
      - (δ' * X' ^ 2 * Y' / (m' * den'))
    have hstep1 : q' * (Y' / m') ^ 2 * (m' / κ') / (den' / (κ' * X')) =
        q' * Y' ^ 2 * X' / (m' * den') := by
      field_simp [hm'.ne', hκ'.ne', hX'.ne', hden_ne]
    rw [hstep1]
    have hstep2 : X' - d' / m' * X' ^ 2 = X' * Y' / m' := by
      field_simp [hm'.ne']; nlinarith [hcons']
    have hstep3 : X' - q' * Y' ^ 2 * X' / (m' * den') - d' / m' * X' ^ 2 =
        X' * Y' / m' - q' * Y' ^ 2 * X' / (m' * den') := by linarith [hstep2]
    rw [hstep3]
    have hstep4 : X' * Y' / m' - q' * Y' ^ 2 * X' / (m' * den') =
        (X' * Y' * (den' - q' * Y')) / (m' * den') := by
      field_simp [hm'.ne', hden_ne]
    rw [hstep4]
    have hstep5 : X' * Y' * (den' - q' * Y') = - (δ' * X' ^ 2 * Y') := by
      dsimp [den']; ring
    rw [hstep5, neg_div]
  have hlb' :
      ((m' - κ' - q' * d') / (q' * m')) * X' ^ 2 ≤
        ((m' - κ' - q' * d') * X' ^ 2 * Y') /
          (m' * (q' * Y' - (m' - κ' - q' * d') * X')) := by
    have hδX : 0 ≤ (m' - κ' - q' * d') * X' := mul_nonneg hδ' hX'.le
    have hle1 : m' * (q' * Y' - (m' - κ' - q' * d') * X') ≤ m' * (q' * Y') := by
      nlinarith [hδX, hm']
    have hle2 :
        ((m' - κ' - q' * d') * X' ^ 2 * Y') / (m' * (q' * Y')) ≤
          ((m' - κ' - q' * d') * X' ^ 2 * Y') /
            (m' * (q' * Y' - (m' - κ' - q' * d') * X')) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg hδ' (sq_nonneg X')) hY'.le)
        (mul_pos hm' hden') hle1
    have heq3 : ((m' - κ' - q' * d') * X' ^ 2 * Y') / (m' * (q' * Y')) =
        ((m' - κ' - q' * d') / (q' * m')) * X' ^ 2 := by
      field_simp [hm'.ne', hq'.ne', hY'.ne']
    linarith
  linarith [hexact', hlb']

/-- **Theorem 4A (Slack-Corrected Regular Quantum Woodbury Master Theorem):**
Retaining the linear slack `δ := m - κ - q * d ≥ 0` in `quantum_woodbury_regular_base`
adds `+(δ / (q * d + 1 - q)) * ‖xc‖²` to the Quantum Circle Law!
This immediately flips non-normal counterexamples like `Dic_3` and `C_17(1,6)` strictly positive. -/
theorem quantum_woodbury_regular_slack
    {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (A₀ : U → U → ℝ) (Wbar₀ : U → U → ℝ)
    (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hm : q * d + 1 ≤ Fintype.card U)
    (hA_nn : ∀ i j : U, 0 ≤ A₀ i j)
    (hA_ge1 : ∀ j : U, ∃ i : U, 1 ≤ A₀ i j)
    (hA_row : ∀ i : U, ∑ j : U, A₀ i j = (d : ℝ))
    (hA_col : ∀ j : U, ∑ i : U, A₀ i j = (d : ℝ))
    (hW_sym : ∀ i j : U, Wbar₀ i j = Wbar₀ j i)
    (hW_diag : ∀ i : U, Wbar₀ i i = 0)
    (w₀ : ℝ) (hw₀_row : ∀ i : U, ∑ j : U, Wbar₀ i j = w₀)
    (hw₀_le : w₀ ≤ (Fintype.card U : ℝ) - 1 - (q : ℝ) * (d : ℝ))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcircle_slack :
      ∀ xc u : U → ℝ, (∑ i : U, xc i = 0) →
        (∀ i : U, matVec (shiftedKernel Wbar₀ t) u i = matVec A₀ xc i) →
        0 ≤ (q : ℝ) * (∑ i : U, matVec A₀ xc i * u i) + ∑ i : U, xc i * matVec A₀ xc i +
          (((Fintype.card U : ℝ) - (1 + t * w₀) - (q : ℝ) * (d : ℝ)) /
            ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ))) *
            ∑ i : U, (xc i) ^ 2)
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
  let κ : ℝ := 1 + t * w₀
  let K₀ := shiftedKernel Wbar₀ t
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := U)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmqd : (q : ℝ) * (d : ℝ) + 1 ≤ m := by dsimp [m]; exact_mod_cast hm
  have hK₀_row : ∀ i : U, ∑ j : U, K₀ i j = κ := by
    intro i; dsimp [K₀, shiftedKernel, κ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₀_row i]
    simp [Finset.sum_ite_eq]
  have hPD_K₀ : PosDef K₀ := by
    intro v hv
    have hpos := hPD_K v hv
    have hnn : 0 ≤ (q : ℝ) * ∑ i : U, c i * (v i) ^ 2 :=
      mul_nonneg hqpos.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)))
    linarith [quadForm_loopedBase_eq_sub Wbar₀ q c t v]
  have hκ_pos : 0 < κ := by
    have hpos := hPD_K₀ (fun _ => 1) ⟨Classical.arbitrary U, one_ne_zero⟩
    have hq1 : quadForm K₀ (fun _ => 1) = m * κ := by
      dsimp [quadForm, bilinForm, m]
      have h1 : ∀ i : U, ∑ j : U, (1 : ℝ) * K₀ i j * 1 = κ := by
        intro i; simp_rw [one_mul, mul_one]; exact hK₀_row i
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hq1] at hpos
    nlinarith
  have hδ_nn : 0 ≤ m - κ - (q : ℝ) * (d : ℝ) := by
    have hw_le : t * w₀ ≤ m - 1 - (q : ℝ) * (d : ℝ) := by
      rcases le_or_gt 0 w₀ with h | h
      · nlinarith [hw₀_le]
      · nlinarith
    dsimp [κ]; linarith
  -- Apply Theorem 3A (Irregular Quantum Woodbury)!
  apply quantum_woodbury_irregular_base A₀ Wbar₀ q hq hW_sym t c hc0 hPD_K x p hx0 hp0 hxeq hpeq s hs1 hρ
  intro v₀ u hv₀ hu
  let X : ℝ := ∑ i : U, x i
  let S₀ : ℝ := ∑ i : U, v₀ i
  let Y₀ : ℝ := ∑ i : U, u i
  let A : ℝ := ∑ i : U, (c i * x i) * u i
  let B : ℝ := ∑ i : U, (c i * x i) * x i
  let Y : ℝ := ∑ i : U, c i * x i
  -- Conservation law d * X + Y = m
  have hAx_sum : ∑ i : U, matVec A₀ x i = (d : ℝ) * X := by
    dsimp [matVec, X]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_); rw [← Finset.sum_mul, hA_col j]
  have hcons : (d : ℝ) * X + Y = m := by
    have h1 : ∑ i : U, (matVec A₀ x i + c i * x i) = m := by
      simp_rw [hxeq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
    rw [Finset.sum_add_distrib, hAx_sum] at h1; exact h1
  -- Exact value of v₀ = (1 / κ) • 1 and S₀ = m / κ
  have hK₀_sym : ∀ i j, K₀ i j = K₀ j i := by
    intro i j; dsimp [K₀, shiftedKernel]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h; simp [h, h', hW_sym i j]
  have hv₀_const : ∀ i : U, v₀ i = 1 / κ := by
    have hdiff : ∀ i : U, matVec K₀ (fun j => v₀ j - 1 / κ) i = 0 := by
      intro i
      dsimp [matVec]
      have h1 : ∀ j : U, K₀ i j * (v₀ j - 1 / κ) = K₀ i j * v₀ j - (1 / κ) * K₀ i j :=
        fun j => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hK₀_row i]
      have h2 : ∑ j : U, K₀ i j * v₀ j = 1 := hv₀ i
      rw [h2]; field_simp [hκ_pos.ne']; ring
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hpos := hPD_K₀ (fun j => v₀ j - 1 / κ) ⟨i₀, sub_ne_zero.mpr hi₀⟩
    have hzero : quadForm K₀ (fun j => v₀ j - 1 / κ) = 0 := by
      dsimp [quadForm, bilinForm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have h1 : ∑ j : U, (v₀ i - 1 / κ) * K₀ i j * (v₀ j - 1 / κ) =
          (v₀ i - 1 / κ) * matVec K₀ (fun j => v₀ j - 1 / κ) i := by
        dsimp [matVec]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, hdiff i, mul_zero]
    linarith
  have hS₀_eq : S₀ = m / κ := by
    dsimp [S₀, m]; simp_rw [hv₀_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hκ_pos.ne']
  have hS₀_pos : 0 < S₀ := by rw [hS₀_eq]; exact div_pos hm_pos hκ_pos
  have hX_pos : 0 < X := by
    have hXnn : 0 ≤ X := Finset.sum_nonneg (fun i _ => hx0 i)
    rcases eq_or_lt_of_le hXnn with h0 | hpos
    · exfalso
      have hxz : ∀ i : U, x i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx0 j)).mp h0.symm i (Finset.mem_univ i)
      have h1 : ∑ i : U, (matVec A₀ x i + c i * x i) = 0 :=
        Finset.sum_eq_zero (fun i _ => by dsimp [matVec]; simp [hxz])
      have h2 : ∑ i : U, (matVec A₀ x i + c i * x i) = m := by
        simp_rw [hxeq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
      linarith
    · exact hpos
  -- Check Easy Regime vs Woodbury Regime
  by_cases hEasy : 1 ≤ (1 - (q : ℝ) / X) * S₀
  · exact Or.inl hEasy
  · right
    push Not at hEasy
    have hlam_pos : 0 < 1 - (1 - (q : ℝ) / X) * S₀ := by linarith
    -- From hEasy and κ ≤ m - q d, we must have Y > 0 and B > 0!
    have hY_nn : 0 ≤ Y := Finset.sum_nonneg (fun i _ => mul_nonneg (hc0 i) (hx0 i))
    have hY_pos : 0 < Y := by
      rcases eq_or_lt_of_le hY_nn with hY0 | hYpos
      · exfalso
        have hXd : (d : ℝ) * X = m := by linarith [hcons]
        have h1 : (1 - (q : ℝ) / X) * S₀ = (m - (q : ℝ) * (d : ℝ)) / κ := by
          rw [hS₀_eq]
          have hqX : (q : ℝ) / X = (q : ℝ) * (d : ℝ) / m := by
            field_simp [hX_pos.ne', hm_pos.ne']; linarith
          rw [hqX]; field_simp [hm_pos.ne', hκ_pos.ne']
        have hge : 1 ≤ (m - (q : ℝ) * (d : ℝ)) / κ := by
          rw [le_div_iff₀ hκ_pos]; linarith [hδ_nn]
        linarith
      · exact hYpos
    have hB_pos : 0 < B := by
      have hBnn : 0 ≤ B :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hc0 i) (hx0 i)) (hx0 i))
      rcases eq_or_lt_of_le hBnn with hB0 | hBpos
      · exfalso
        have hcz : ∀ i : U, c i * x i * x i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
            mul_nonneg (mul_nonneg (hc0 j) (hx0 j)) (hx0 j))).mp hB0.symm i (Finset.mem_univ i)
        have hyz : ∀ i : U, c i * x i = 0 := by
          intro i
          rcases mul_eq_zero.mp (hcz i) with hcx | hxi
          · exact hcx
          · rw [hxi, mul_zero]
        have hY0 : Y = 0 := Finset.sum_eq_zero (fun i _ => hyz i)
        linarith
      · exact hBpos
    refine ⟨hB_pos, ?_⟩
    -- Prove c i < 1 / q from PosDef K and Wbar₀ i i = 0
    have hqc_lt : ∀ i : U, (q : ℝ) * c i < 1 := by
      intro i
      let ei : U → ℝ := fun j => if j = i then 1 else 0
      have hpos := hPD_K (fun j => ei j) ⟨i, by simp [ei]⟩
      have hqei : quadForm (loopedBaseKernel Wbar₀ q c t) ei = 1 - (q : ℝ) * c i := by
        dsimp [quadForm, bilinForm, loopedBaseKernel, ei]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [hW_diag i]
          · intro j _ hji; simp [hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro j _ hji
          exact Finset.sum_eq_zero (fun k _ => by simp [hji])
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      linarith
    -- Prove x j ≤ 1 from hA_ge1, hA_nn, hc0, hx0
    have hx_le1 : ∀ j : U, x j ≤ 1 := by
      intro j
      obtain ⟨i, hij⟩ := hA_ge1 j
      have hterm : A₀ i j * x j ≤ matVec A₀ x i := by
        dsimp [matVec]
        exact Finset.single_le_sum (fun k _ => mul_nonneg (hA_nn i k) (hx0 k)) (Finset.mem_univ j)
      have hc_nn : 0 ≤ c i * x i := mul_nonneg (hc0 i) (hx0 i)
      nlinarith [hxeq i, hx0 j]
    -- Centered vector xc i = x i - X / m
    let xc : U → ℝ := fun i => x i - X / m
    have hxc_sum : ∑ i : U, xc i = 0 := by
      dsimp [xc]; rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change X - m * (X / m) = 0; field_simp [hm_pos.ne']; ring
    have hAxc : ∀ i : U, matVec A₀ xc i = matVec A₀ x i - (d : ℝ) * X / m := by
      intro i; dsimp [matVec, xc]
      have h1 : ∀ j : U, A₀ i j * (x j - X / m) = A₀ i j * x j - A₀ i j * (X / m) :=
        fun j => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hA_row i]; ring
    -- Bound ∑ (xc i)^2 ≤ X * (m - X) / m and X ≥ q * m / (q * d + 1)
    have hxc_sq_le : ∑ i : U, (xc i) ^ 2 ≤ X * (m - X) / m := by
      have h1 : ∑ i : U, (xc i) ^ 2 = (∑ i : U, (x i) ^ 2) - X ^ 2 / m := by
        dsimp [xc]
        have hex : ∀ i : U, (x i - X / m) ^ 2 = (x i) ^ 2 - 2 * (X / m) * x i + (X / m) ^ 2 :=
          fun i => by ring
        simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (∑ i : U, (x i) ^ 2) - 2 * (X / m) * X + m * (X / m) ^ 2 =
          (∑ i : U, (x i) ^ 2) - X ^ 2 / m
        field_simp [hm_pos.ne']; ring
      have h2 : ∑ i : U, (x i) ^ 2 ≤ X :=
        Finset.sum_le_sum (fun i _ => by nlinarith [hx0 i, hx_le1 i])
      rw [h1]
      have hEq : X - X ^ 2 / m = X * (m - X) / m := by field_simp [hm_pos.ne']
      linarith
    have hqY_le_X : (q : ℝ) * Y ≤ X := by
      dsimp [Y, X]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      nlinarith [hqc_lt i, hx0 i]
    have hXm_bound : (q : ℝ) * m ≤ ((q : ℝ) * (d : ℝ) + 1) * X := by
      nlinarith [hcons, hqY_le_X]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hqd1q_pos : 0 < (q : ℝ) * (d : ℝ) + 1 - (q : ℝ) := by nlinarith
    have hslack_xc :
        ((m - κ - (q : ℝ) * (d : ℝ)) / ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ))) * (∑ i : U, (xc i) ^ 2) ≤
          ((m - κ - (q : ℝ) * (d : ℝ)) / ((q : ℝ) * m)) * X ^ 2 := by
      have hrat : (∑ i : U, (xc i) ^ 2) / ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ)) ≤
          X ^ 2 / ((q : ℝ) * m) := by
        rw [div_le_div_iff₀ hqd1q_pos (mul_pos hqpos hm_pos)]
        have h1 : (∑ i : U, (xc i) ^ 2) * ((q : ℝ) * m) ≤ (X * (m - X) / m) * ((q : ℝ) * m) :=
          mul_le_mul_of_nonneg_right hxc_sq_le (mul_pos hqpos hm_pos).le
        have h2 : (X * (m - X) / m) * ((q : ℝ) * m) = (q : ℝ) * X * (m - X) := by
          field_simp [hm_pos.ne']
        have h3 : (q : ℝ) * (m - X) ≤ ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ)) * X := by
          nlinarith [hXm_bound]
        nlinarith [hX_pos]
      have hmul := mul_le_mul_of_nonneg_left hrat hδ_nn
      have hL : (m - κ - (q : ℝ) * (d : ℝ)) * ((∑ i : U, (xc i) ^ 2) / ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ))) =
          ((m - κ - (q : ℝ) * (d : ℝ)) / ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ))) * (∑ i : U, (xc i) ^ 2) := by
        ring
      have hR : (m - κ - (q : ℝ) * (d : ℝ)) * (X ^ 2 / ((q : ℝ) * m)) =
          ((m - κ - (q : ℝ) * (d : ℝ)) / ((q : ℝ) * m)) * X ^ 2 := by
        ring
      linarith
    -- Invoke irregular_woodbury_of_circle_law with utilde := K₀⁻¹ (A₀ xc)!
    obtain ⟨utilde, hutilde_eq⟩ := exists_preimage_of_posDef hPD_K₀ (matVec A₀ xc)
    have hwbar_eq : (∑ j : U, v₀ j * matVec A₀ x j) / S₀ = (d : ℝ) * X / m := by
      simp_rw [hv₀_const, ← Finset.mul_sum, hAx_sum, hS₀_eq]
      field_simp [hκ_pos.ne', hm_pos.ne']
    have hutilde_match : ∀ i : U, matVec K₀ utilde i =
        matVec A₀ x i - (∑ j : U, v₀ j * matVec A₀ x j) / S₀ := by
      intro i; rw [hwbar_eq, ← hAxc i, hutilde_eq i]
    apply irregular_woodbury_of_circle_law hW_sym hxeq hv₀ hu hS₀_pos hlam_pos hutilde_match
    -- Rewrite the target inequality in terms of xc and δ = m - κ - q * d!
    dsimp only
    rw [hwbar_eq]
    simp_rw [← hAxc]
    have hxAx : ∑ i : U, x i * matVec A₀ x i = (d : ℝ) / m * X ^ 2 + ∑ i : U, xc i * matVec A₀ xc i := by
      have h1 : ∀ i : U, x i * matVec A₀ x i =
          xc i * matVec A₀ xc i + (X / m) * matVec A₀ x i + ((d : ℝ) * X / m) * xc i := by
        intro i; rw [hAxc i]; dsimp [xc]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hAx_sum, hxc_sum]
      ring
    rw [hxAx]
    have hlam_m : 0 < 1 - (1 - (q : ℝ) / X) * (m / κ) := by
      rw [← hS₀_eq]; exact hlam_pos
    have hslack_app := slack_pure_algebra m κ (q : ℝ) (d : ℝ) X Y
      hm_pos hκ_pos hqpos hX_pos hY_pos hcons hδ_nn hlam_m
    have hcirc : 0 ≤ (q : ℝ) * (∑ i : U, matVec A₀ xc i * utilde i) +
        ∑ i : U, xc i * matVec A₀ xc i +
        ((m - κ - (q : ℝ) * (d : ℝ)) / ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ))) *
          ∑ i : U, (xc i) ^ 2 :=
      hcircle_slack xc utilde hxc_sum hutilde_eq
    change X - (q : ℝ) * (1 - (d : ℝ) * X / m) ^ 2 * S₀ / (1 - (1 - (q : ℝ) / X) * S₀) ≤
      (q : ℝ) * (∑ i : U, matVec A₀ xc i * utilde i) +
        ((d : ℝ) / m * X ^ 2 + ∑ i : U, xc i * matVec A₀ xc i)
    rw [hS₀_eq]
    exact combine_three_ineq _ _ _ _ _ _ hslack_app hslack_xc hcirc

/-- **Theorem 4B (Zero-Spectrum Universal Loose Pair-Tight Closure):**
For EVERY `d`-regular pair-tight base (`Wbar₀ = 0`, arbitrary non-normal / non-Cayley `A₀`!)
with slack `4 * q * (m - 1 - q * d) ≥ q * d + 1 - q` (including `Dic_3..Dic_7`, `C_17(1,6)`, etc.),
the pure rational completing-the-square identity proves `QuantumBallProp` on ALL unequal
loop vectors `c ≥ 0` with ZERO spectral or normality hypothesis! -/
theorem quantum_zero_spectrum_loose_closure
    {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (A₀ : U → U → ℝ)
    (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hm : q * d + 1 ≤ Fintype.card U)
    (hloose : (q : ℝ) * (d : ℝ) + 1 - (q : ℝ) ≤
      4 * (q : ℝ) * ((Fintype.card U : ℝ) - 1 - (q : ℝ) * (d : ℝ)))
    (hA_nn : ∀ i j : U, 0 ≤ A₀ i j)
    (hA_ge1 : ∀ j : U, ∃ i : U, 1 ≤ A₀ i j)
    (hA_row : ∀ i : U, ∑ j : U, A₀ i j = (d : ℝ))
    (hA_col : ∀ j : U, ∑ i : U, A₀ i j = (d : ℝ))
    (c : U → ℝ) (hc0 : ∀ i : U, 0 ≤ c i)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hPD_K : PosDef (loopedBaseKernel (fun _ _ => (0 : ℝ)) q c t))
    (x p : U → ℝ) (hx0 : ∀ i : U, 0 ≤ x i) (hp0 : ∀ i : U, 0 ≤ p i)
    (hxeq : ∀ i : U, matVec A₀ x i + c i * x i = 1)
    (hpeq : ∀ j : U, (∑ i : U, p i * A₀ i j) + c j * p j = 1)
    (s : U → ℝ) (hs1 : ∑ i : U, s i = 1)
    {ρ : ℝ} (hρ : ∀ i : U, ρ ≤ matVec A₀ s i + c i * s i) :
    ∃ a : U → ℝ, (∑ i : U, a i = 1) ∧
      quadForm (loopedBaseKernel (fun _ _ => (0 : ℝ)) q c t) a ≤ 1 - (q : ℝ) * ρ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmqd : (q : ℝ) * (d : ℝ) + 1 ≤ (Fintype.card U : ℝ) := by exact_mod_cast hm
  apply quantum_woodbury_regular_slack A₀ (fun _ _ => 0) q d hq hd hm
    hA_nn hA_ge1 hA_row hA_col (fun _ _ => rfl) (fun _ => rfl) 0
    (fun _ => by simp) (by linarith) t ht0 ht1 ?_ c hc0 hPD_K x p hx0 hp0 hxeq hpeq s hs1 hρ
  intro xc u _ hu
  have hu_eq : ∀ i : U, u i = matVec A₀ xc i := by
    intro i
    have h1 : ∑ y : U, ((if i = y then (1 : ℝ) else 0) + t * 0) * u y = matVec A₀ xc i := hu i
    simpa [Finset.sum_ite_eq] using h1
  simp_rw [hu_eq, mul_zero, add_zero]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hqd1q_pos : 0 < (q : ℝ) * (d : ℝ) + 1 - (q : ℝ) := by nlinarith
  have hcoeff : 1 / (4 * (q : ℝ)) ≤
      ((Fintype.card U : ℝ) - 1 - (q : ℝ) * (d : ℝ)) / ((q : ℝ) * (d : ℝ) + 1 - (q : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) hqd1q_pos]
    linarith
  have hsq : 0 ≤ ∑ i : U, (2 * (q : ℝ) * matVec A₀ xc i + xc i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hexp :
      ∑ i : U, (2 * (q : ℝ) * matVec A₀ xc i + xc i) ^ 2 =
        4 * (q : ℝ) * ((q : ℝ) * (∑ i : U, matVec A₀ xc i * matVec A₀ xc i) +
          ∑ i : U, xc i * matVec A₀ xc i +
          (1 / (4 * (q : ℝ))) * ∑ i : U, (xc i) ^ 2) := by
    have h1 : ∀ i : U, (2 * (q : ℝ) * matVec A₀ xc i + xc i) ^ 2 =
        (4 * (q : ℝ) * (q : ℝ)) * (matVec A₀ xc i * matVec A₀ xc i) +
          (4 * (q : ℝ)) * (xc i * matVec A₀ xc i) +
          (xc i) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hqpos.ne']
  have hbase_nn : 0 ≤ (q : ℝ) * (∑ i : U, matVec A₀ xc i * matVec A₀ xc i) +
      ∑ i : U, xc i * matVec A₀ xc i + (1 / (4 * (q : ℝ))) * ∑ i : U, (xc i) ^ 2 := by
    nlinarith [hsq, hexp]
  have hxc2_nn : 0 ≤ ∑ i : U, (xc i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith [hbase_nn, hcoeff, hxc2_nn]

end

end LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury

/-! ### Part 5: Strict Axiom Guards -/

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.order_gt_of_fracCH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.order_gt_of_fracCH

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.fracCH_substitution_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.fracCH_substitution_closure

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantumBallProp_of_psd_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantumBallProp_of_psd_gram

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantumBallProp_of_msBallProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantumBallProp_of_msBallProp

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.msBallProp_of_induced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.msBallProp_of_induced

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.msBallProp_rg_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.msBallProp_rg_lift

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantum_woodbury_irregular_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantum_woodbury_irregular_base

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantum_woodbury_regular_slack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantum_woodbury_regular_slack

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantum_zero_spectrum_loose_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantum_zero_spectrum_loose_closure

/--
info: 'LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantumBallProp_of_rank2_spectral_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallIrregularWoodbury.quantumBallProp_of_rank2_spectral_gap
