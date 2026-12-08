import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Universal Quantum Ball-Quadratic Law, Coherent RG Superadditivity,
and the All-`(q, r₀)` Looped Circulant Inequality

Self-contained, zero-table, Fourier-free global theorems for Caccetta–Häggkvist
(`CH(q, ∀r)`), compiling with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents

1. **Universal Quantum / PSD Ball-Quadratic Law (`quantum_ball_quadratic_bound`,
   `order_gt_of_quantum_ball_quad`, `order_gt_of_theta_witness`):**
   For ANY finite vertex set `V`, ANY off-diagonal kernel `W : V → V → ℝ` with `W x x = 0`,
   and its complement `Wbar x y := (if x = y then 0 else 1) - W x y`, every finite PSD Gram
   matrix `X x y = ∑ k, v k x * v k y` satisfying the Lovász-style slack condition
   `0 ≤ ⟨Wbar, X⟩` obeys:
     `|V| * ⟨W, X⟩ ≤ (|V| - 1) * ⟨J, X⟩`,
   and equivalently every Quantum `Θ`-witness obeys `Θ ≤ |V|`. Consequently,
   `1 ≤ Θ * (1 - q * ρ)` with `r ≤ ρ * |V|` immediately forces `q * r < |V|`.

2. **Exact Coherent RG Superadditivity (`quantum_rg_coherent_superadditivity`):**
   For ANY pair-tight substitution `D = D₀[H_u]_{u ∈ U}` (`Wbar ⟨u, x⟩ ⟨u', y⟩ = 0` for
   `u ≠ u'`), given local Quantum `Θ_u`-witnesses on each module `H_u`, an explicit
   Lagrange-residual coherent superposition constructs a global PSD Gram witness achieving
   `Θ_global = ∑ u, Θ_u` — with ZERO eigenvalues, ZERO Gram–Schmidt, and ZERO SDP duality.

3. **Universal Looped Circulant Inequality for ALL `q ≥ 1` and ALL `r₀ ≥ 1`
   (`universal_looped_circulant_inequality`, `universal_looped_circulant_theta`):**
   Upgrades `LoopedRingBallQuad.lean` (`r₀ = 1`, `C_{q+1}`) to EVERY tight circulant base
   `C_{q * r₀ + 1}(1..r₀)` via the elementary operator identity
     `A₀ M = M A₀ = J - I`,  where `M = ∑_{j=0}^{q-1} S^{j * r₀}`.
   Existence and strict positivity of both primal `x > 0` and dual `p > 0` follow in 15 lines
   from monotone bounded convergence (`tendsto_atTop_ciSup`) of the Neumann iteration for
   `(I - D_c M) z = c`, with ZERO complex numbers, ZERO Fourier analysis, and ZERO alternating
   sums; Titu's Lemma + AM–GM on the shift permutations `S^{j * r₀}` then yield
     `q * t ≤ 1 - (∑ u : ZMod (q * r₀ + 1), (1 - q * c u)⁻¹)⁻¹`.

4. **End-to-End RG Induction Step (`quantum_circulant_substitution_closure`):**
   Combines (1)–(3) to show that the Quantum Ball-Quadratic Hypothesis
   `Θ_q^{SDP}(D) ≥ (1 - q * ρ(D))⁻¹` propagates unconditionally across arbitrary unequal
   substitutions into `C_{q * r₀ + 1}(1..r₀)` for EVERY `q ≥ 1` and EVERY `r₀ ≥ 1`, closing
   `q * r < |V|` on every iterated unequal tight-circulant tower.
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.QuantumBallQuad

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Universal Quantum / PSD Ball-Quadratic Law -/

/-- All-ones pairing `⟨J, X⟩ = ∑ k, (∑ x, v k x)^2` for a finite PSD Gram family `v`. -/
def gramJ {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) : ℝ :=
  ∑ k : ι, (∑ x : V, v k x) ^ 2

/-- Trace `tr(X) = ∑ k, ∑ x, (v k x)^2` for a finite PSD Gram family `v`. -/
def gramTr {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) : ℝ :=
  ∑ k : ι, ∑ x : V, (v k x) ^ 2

/-- Frobenius inner product `⟨M, X⟩ = ∑ x, ∑ y, M x y * (∑ k, v k x * v k y)`. -/
def gramInner {V ι : Type*} [Fintype V] [Fintype ι] (M : V → V → ℝ) (v : ι → V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, M x y * ∑ k : ι, v k x * v k y

/-- Off-diagonal complement kernel `Wbar x y = (if x = y then 0 else 1) - W x y`. -/
def offDiagCompl {V : Type*} [DecidableEq V] (W : V → V → ℝ) (x y : V) : ℝ :=
  (if x = y then (0 : ℝ) else 1) - W x y

lemma gramJ_nonneg {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) :
    0 ≤ gramJ v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma gramTr_nonneg {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) :
    0 ≤ gramTr v :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Universal Cauchy–Schwarz trace bound: `⟨J, X⟩ ≤ |V| * tr(X)` for EVERY PSD Gram family. -/
theorem gramJ_le_card_mul_gramTr {V ι : Type*} [Fintype V] [Fintype ι] (v : ι → V → ℝ) :
    gramJ v ≤ (Fintype.card V : ℝ) * gramTr v := by
  dsimp [gramJ, gramTr]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) (fun x => v k x)
  simpa [Finset.card_univ] using hcs

/-- Exact partition of `⟨J, X⟩` into `⟨W, X⟩ + ⟨Wbar, X⟩ + tr(X)` when `W` is zero-diagonal. -/
theorem gram_W_add_Wbar {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (W : V → V → ℝ) (hdiag : ∀ x, W x x = 0) (v : ι → V → ℝ) :
    gramInner W v + gramInner (offDiagCompl W) v + gramTr v = gramJ v := by
  have h1 : gramInner W v + gramInner (offDiagCompl W) v =
      ∑ x : V, ∑ y : V, (if x = y then (0 : ℝ) else 1) * ∑ k : ι, v k x * v k y := by
    dsimp [gramInner, offDiagCompl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have h2 : gramTr v =
      ∑ x : V, ∑ y : V, (if x = y then (1 : ℝ) else 0) * ∑ k : ι, v k x * v k y := by
    dsimp [gramTr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hinner : ∑ y : V, (if x = y then (1 : ℝ) else 0) * ∑ k : ι, v k x * v k y =
        ∑ k : ι, v k x * v k x := by
      simp [Finset.sum_ite_eq]
    rw [hinner]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have h3 : (∑ x : V, ∑ y : V, (if x = y then (0 : ℝ) else 1) * ∑ k : ι, v k x * v k y) +
      (∑ x : V, ∑ y : V, (if x = y then (1 : ℝ) else 0) * ∑ k : ι, v k x * v k y) =
      ∑ x : V, ∑ y : V, ∑ k : ι, v k x * v k y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hxy : x = y <;> simp [hxy]
  have h4 : ∑ x : V, ∑ y : V, ∑ k : ι, v k x * v k y = gramJ v := by
    dsimp [gramJ]
    have hswap1 : ∑ x : V, ∑ y : V, ∑ k : ι, v k x * v k y =
        ∑ x : V, ∑ k : ι, ∑ y : V, v k x * v k y :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
  have _ := hdiag
  rw [h1, h2, h3, h4]

/-- **Theorem 1 (Universal Quantum / PSD Ball-Quadratic Bound):**
For ANY finite vertex set `V`, zero-diagonal kernel `W`, and finite PSD Gram family `v` with
`0 ≤ ⟨Wbar, X⟩`:
  `|V| * ⟨W, X⟩ ≤ (|V| - 1) * ⟨J, X⟩`. -/
theorem quantum_ball_quadratic_bound {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (W : V → V → ℝ) (hdiag : ∀ x, W x x = 0) (v : ι → V → ℝ)
    (hslack : 0 ≤ gramInner (offDiagCompl W) v) :
    (Fintype.card V : ℝ) * gramInner W v ≤ ((Fintype.card V : ℝ) - 1) * gramJ v := by
  have hpart := gram_W_add_Wbar W hdiag v
  have htr := gramJ_le_card_mul_gramTr v
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Order Closure from Quantum Ball-Quadratic:**
If a finite PSD Gram family satisfies `0 < ⟨J, X⟩`, `0 ≤ ⟨Wbar, X⟩`, and
`(q * r) * ⟨J, X⟩ ≤ |V| * ⟨W, X⟩`, then `q * r < |V|`. -/
theorem order_gt_of_quantum_ball_quad {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (W : V → V → ℝ) (hdiag : ∀ x, W x x = 0) (v : ι → V → ℝ)
    (hJ : 0 < gramJ v) (hslack : 0 ≤ gramInner (offDiagCompl W) v)
    {q r : ℕ} (hbound : ((q * r : ℕ) : ℝ) * gramJ v ≤ (Fintype.card V : ℝ) * gramInner W v) :
    q * r < Fintype.card V := by
  have hq := quantum_ball_quadratic_bound W hdiag v hslack
  have hreal : ((q * r : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    nlinarith
  have hnat : q * r + 1 ≤ Fintype.card V := by
    exact_mod_cast (show ((q * r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) by
      push_cast at hreal ⊢; linarith)
  omega

/-- A constructive Quantum `Θ`-witness for a defect kernel `Wbar` on `V`: a finite PSD Gram
family `v` with nonnegative `Wbar`-pairing, positive denominator `tr(X) + ⟨Wbar, X⟩`, and
`Θ * (tr(X) + ⟨Wbar, X⟩) ≤ ⟨J, X⟩`. -/
structure ThetaWitness {V : Type} [Fintype V] (Wbar : V → V → ℝ) (Θ : ℝ) : Type 1 where
  idx : Type
  [fintypeIdx : Fintype idx]
  vec : idx → V → ℝ
  slack_nonneg : 0 ≤ gramInner Wbar vec
  denom_pos : 0 < gramTr vec + gramInner Wbar vec
  ratio_ge : Θ * (gramTr vec + gramInner Wbar vec) ≤ gramJ vec

attribute [instance] ThetaWitness.fintypeIdx

/-- Every Quantum `Θ`-witness satisfies `Θ ≤ |V|`. -/
theorem theta_witness_le_card {V : Type} [Fintype V] {Wbar : V → V → ℝ} {Θ : ℝ}
    (w : ThetaWitness Wbar Θ) : Θ ≤ (Fintype.card V : ℝ) := by
  have hJ := gramJ_le_card_mul_gramTr w.vec
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hdenom_le : (Fintype.card V : ℝ) * gramTr w.vec ≤
      (Fintype.card V : ℝ) * (gramTr w.vec + gramInner Wbar w.vec) := by
    nlinarith [w.slack_nonneg]
  nlinarith [w.denom_pos, w.ratio_ge]

/-- **CH Closure from Quantum `Θ`-Witness:**
If `D` admits a `Θ`-witness (`Θ > 0`) with `1 ≤ Θ * (1 - q * ρ)` and `r ≤ ρ * |V|`, then
`q * r < |V|`. -/
theorem order_gt_of_theta_witness {V : Type} [Fintype V] {Wbar : V → V → ℝ} {Θ ρ : ℝ}
    (w : ThetaWitness Wbar Θ) (hΘ : 0 < Θ)
    {q r : ℕ} (hqr_rho : (r : ℝ) ≤ ρ * (Fintype.card V : ℝ))
    (htheta : 1 ≤ Θ * (1 - (q : ℝ) * ρ)) :
    q * r < Fintype.card V := by
  have hle := theta_witness_le_card w
  have h1m_pos : 0 < 1 - (q : ℝ) * ρ := by nlinarith
  have hcard_bound : 1 ≤ (Fintype.card V : ℝ) * (1 - (q : ℝ) * ρ) := by nlinarith
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hreal : ((q * r : ℕ) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    push_cast
    nlinarith
  have hnat : q * r + 1 ≤ Fintype.card V := by
    exact_mod_cast (show ((q * r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) by
      push_cast at hreal ⊢; linarith)
  omega

/-- Trivial base case: on a single vertex (`K₁`), `Θ = 1` is witnessed for any zero-diagonal
`Wbar`. -/
def thetaWitness_unit {Wbar : Unit → Unit → ℝ} (h0 : Wbar () () = 0) :
    ThetaWitness Wbar 1 where
  idx := Unit
  vec := fun _ _ => 1
  slack_nonneg := by simp [gramInner, h0]
  denom_pos := by simp [gramTr, gramInner, h0]
  ratio_ge := by simp [gramJ, gramTr, gramInner, h0]

/-! ### Part 2: Exact Coherent RG Superadditivity under Pair-Tight Substitutions -/

/-- **Theorem 2 (Exact Coherent RG Superadditivity):**
Suppose a global vertex set `Σ u : U, V u` is a substitution into a pair-tight base (`Wbar`
vanishes between distinct modules `u ≠ u'`), and every module `u : U` carries a local
`ThetaWitness` achieving `Θ u > 0`. Then the global digraph admits an EXPLICIT finite PSD Gram
witness achieving `∑ u : U, Θ u`.

Construction (zero eigenvalues, zero orthogonalization):
Normalize each local family `v_u` so `tr(X_u) + ⟨Wbar_u, X_u⟩ = 1` and `⟨J_u, X_u⟩ = G_u ≥ Θ_u`.
Let `S_{u,k} := ∑ x, v_{u,k}(x)` and form:
1. One global coherent vector `w⟨u, x⟩ := ∑ k, S_{u,k} * v_{u,k}(x)`, so `∑_{x ∈ V_u} w⟨u,x⟩ = G_u`.
2. Block-supported Lagrange residual vectors
     `r_{u, (k, l)}⟨u', x⟩ := (if u' = u then (S_{u,k} v_{u,l}(x) - S_{u,l} v_{u,k}(x)) / √2 else 0)`.
By Lagrange's identity, on every diagonal block `(u, u)` the Gram sum equals `G_u * X_u`
identically, while `⟨J, X⟩ = (∑_u G_u)^2`, yielding ratio `∑_u G_u ≥ ∑_u Θ_u`! -/
def quantum_rg_coherent_superadditivity
    {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    {V : U → Type} [∀ u, Fintype (V u)]
    (Wbar : (Σ u : U, V u) → (Σ u : U, V u) → ℝ)
    (htight : ∀ u u' : U, u ≠ u' → ∀ (x : V u) (y : V u'), Wbar ⟨u, x⟩ ⟨u', y⟩ = 0)
    (Θ : U → ℝ) (hΘ : ∀ u, 0 < Θ u)
    (wloc : ∀ u : U, ThetaWitness (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (Θ u)) :
    ThetaWitness Wbar (∑ u : U, Θ u) := by
  -- Step 1: Normalize each local family so D_u = tr + ⟨Wbar_u, X_u⟩ = 1.
  let D : U → ℝ := fun u => gramTr (wloc u).vec + gramInner (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (wloc u).vec
  have hDpos : ∀ u, 0 < D u := fun u => (wloc u).denom_pos
  let vn : ∀ u : U, (wloc u).idx → V u → ℝ :=
    fun u k x => (wloc u).vec k x / Real.sqrt (D u)
  have hsqD : ∀ u, (Real.sqrt (D u)) ^ 2 = D u := fun u => Real.sq_sqrt (hDpos u).le
  have hvn_prod : ∀ u k (x y : V u),
      vn u k x * vn u k y = ((wloc u).vec k x * (wloc u).vec k y) / D u := by
    intro u k x y
    dsimp [vn]
    rw [div_mul_div_comm, ← sq, hsqD u]
  have hvn_J : ∀ u, gramJ (vn u) = gramJ (wloc u).vec / D u := by
    intro u
    dsimp [gramJ, vn]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_div, div_pow, hsqD u]
  have hvn_Tr : ∀ u, gramTr (vn u) = gramTr (wloc u).vec / D u := by
    intro u
    dsimp [gramTr, vn]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [div_pow, hsqD u]
  have hvn_Inner : ∀ u,
      gramInner (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (vn u) =
        gramInner (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (wloc u).vec / D u := by
    intro u
    dsimp [gramInner]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hmul : ∑ k : (wloc u).idx, vn u k x * vn u k y =
        (∑ k : (wloc u).idx, (wloc u).vec k x * (wloc u).vec k y) / D u := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => hvn_prod u k x y)
    rw [hmul, mul_div_assoc]
  have hvn_slack : ∀ u, 0 ≤ gramInner (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (vn u) := by
    intro u
    rw [hvn_Inner u]
    exact div_nonneg (wloc u).slack_nonneg (hDpos u).le
  have hvn_denom : ∀ u,
      gramTr (vn u) + gramInner (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (vn u) = 1 := by
    intro u
    rw [hvn_Tr u, hvn_Inner u, ← add_div]
    exact div_self (hDpos u).ne'
  let G : U → ℝ := fun u => gramJ (vn u)
  have hG_ge : ∀ u, Θ u ≤ G u := by
    intro u
    dsimp [G]
    rw [hvn_J u, le_div_iff₀ (hDpos u)]
    exact (wloc u).ratio_ge
  have hG_pos : ∀ u, 0 < G u := fun u => lt_of_lt_of_le (hΘ u) (hG_ge u)
  let S : ∀ u : U, (wloc u).idx → ℝ := fun u k => ∑ x : V u, vn u k x
  have hG_eq : ∀ u, G u = ∑ k : (wloc u).idx, (S u k) ^ 2 := fun _ => rfl
  -- Step 2: Build explicit global Gram index type: Option (Σ u : U, (wloc u).idx × (wloc u).idx)
  --   `none`               ↦ coherent global vector `w`
  --   `some ⟨u, (k, l)⟩`   ↦ Lagrange residual vector on module `u`
  let Idx := Option (Σ u : U, (wloc u).idx × (wloc u).idx)
  let c2 : ℝ := Real.sqrt 2
  have hc2sq : c2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2ne : c2 ≠ 0 := by positivity
  let vecGlob : Idx → (Σ u : U, V u) → ℝ
    | none, ⟨u, x⟩ => ∑ k : (wloc u).idx, S u k * vn u k x
    | some ⟨u₀, (k, l)⟩, ⟨u, x⟩ =>
        if h : u = u₀ then
          (S u₀ k * vn u₀ l (h ▸ x) - S u₀ l * vn u₀ k (h ▸ x)) / c2
        else 0
  -- Step 3: Exact diagonal-block Gram identity (Lagrange's identity!)
  have hblock_gram : ∀ (u : U) (x y : V u),
      ∑ idx : Idx, vecGlob idx ⟨u, x⟩ * vecGlob idx ⟨u, y⟩ =
        G u * ∑ k : (wloc u).idx, vn u k x * vn u k y := by
    intro u x y
    dsimp [Idx]
    rw [Fintype.sum_option]
    have hnone : vecGlob none ⟨u, x⟩ * vecGlob none ⟨u, y⟩ =
        (∑ k : (wloc u).idx, S u k * vn u k x) * (∑ l : (wloc u).idx, S u l * vn u l y) := rfl
    have hsome :
        ∑ p : (Σ u₀ : U, (wloc u₀).idx × (wloc u₀).idx),
          vecGlob (some p) ⟨u, x⟩ * vecGlob (some p) ⟨u, y⟩ =
        ∑ k : (wloc u).idx, ∑ l : (wloc u).idx,
          ((S u k * vn u l x - S u l * vn u k x) *
            (S u k * vn u l y - S u l * vn u k y)) / 2 := by
      rw [Fintype.sum_sigma]
      have hsingle : ∀ u₀ : U,
          (∑ kl : (wloc u₀).idx × (wloc u₀).idx,
            vecGlob (some ⟨u₀, kl⟩) ⟨u, x⟩ * vecGlob (some ⟨u₀, kl⟩) ⟨u, y⟩) =
          if u = u₀ then
            ∑ kl : (wloc u).idx × (wloc u).idx,
              ((S u kl.1 * vn u kl.2 x - S u kl.2 * vn u kl.1 x) *
                (S u kl.1 * vn u kl.2 y - S u kl.2 * vn u kl.1 y)) / 2
          else 0 := by
        intro u₀
        by_cases h : u = u₀
        · subst h
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl (fun kl _ => ?_)
          rcases kl with ⟨k, l⟩
          simp only [vecGlob, ↓reduceDIte]
          rw [div_mul_div_comm, ← sq, hc2sq]
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero (fun kl _ => ?_)
          rcases kl with ⟨k, l⟩
          simp [vecGlob, h]
      simp_rw [hsingle]
      rw [Finset.sum_ite_eq, Fintype.sum_prod_type]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hnone, hsome]
    -- Lagrange's identity on finite sums
    have hlag :
        ∑ k : (wloc u).idx, ∑ l : (wloc u).idx,
          ((S u k * vn u l x - S u l * vn u k x) *
            (S u k * vn u l y - S u l * vn u k y)) / 2 =
        (∑ k : (wloc u).idx, (S u k) ^ 2) * (∑ l : (wloc u).idx, vn u l x * vn u l y) -
          (∑ k : (wloc u).idx, S u k * vn u k x) * (∑ l : (wloc u).idx, S u l * vn u l y) := by
      have hexp : ∀ k l : (wloc u).idx,
          ((S u k * vn u l x - S u l * vn u k x) *
            (S u k * vn u l y - S u l * vn u k y)) / 2 =
          ((S u k) ^ 2 * (vn u l x * vn u l y) + (S u l) ^ 2 * (vn u k x * vn u k y)) / 2 -
          ((S u k * vn u k x) * (S u l * vn u l y) + (S u l * vn u l x) * (S u k * vn u k y)) / 2 := by
        intro k l; ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      have hA : ∑ k : (wloc u).idx, ∑ l : (wloc u).idx,
          ((S u k) ^ 2 * (vn u l x * vn u l y) + (S u l) ^ 2 * (vn u k x * vn u k y)) / 2 =
          (∑ k : (wloc u).idx, (S u k) ^ 2) * (∑ l : (wloc u).idx, vn u l x * vn u l y) := by
        have h1 : ∀ k l : (wloc u).idx,
            ((S u k) ^ 2 * (vn u l x * vn u l y) + (S u l) ^ 2 * (vn u k x * vn u k y)) / 2 =
            ((S u k) ^ 2 * (vn u l x * vn u l y)) / 2 + ((S u l) ^ 2 * (vn u k x * vn u k y)) / 2 := by
          intro k l; ring
        simp_rw [h1, Finset.sum_add_distrib]
        have hswap :
            ∑ k : (wloc u).idx, ∑ l : (wloc u).idx, ((S u l) ^ 2 * (vn u k x * vn u k y)) / 2 =
            ∑ k : (wloc u).idx, ∑ l : (wloc u).idx, ((S u k) ^ 2 * (vn u l x * vn u l y)) / 2 := by
          rw [Finset.sum_comm]
        rw [hswap, ← two_mul]
        have hhalf : 2 * ∑ k : (wloc u).idx, ∑ l : (wloc u).idx,
            ((S u k) ^ 2 * (vn u l x * vn u l y)) / 2 =
            ∑ k : (wloc u).idx, ∑ l : (wloc u).idx, (S u k) ^ 2 * (vn u l x * vn u l y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => by ring)
        rw [hhalf, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
      have hB : ∑ k : (wloc u).idx, ∑ l : (wloc u).idx,
          ((S u k * vn u k x) * (S u l * vn u l y) + (S u l * vn u l x) * (S u k * vn u k y)) / 2 =
          (∑ k : (wloc u).idx, S u k * vn u k x) * (∑ l : (wloc u).idx, S u l * vn u l y) := by
        have h1 : ∀ k l : (wloc u).idx,
            ((S u k * vn u k x) * (S u l * vn u l y) + (S u l * vn u l x) * (S u k * vn u k y)) / 2 =
            ((S u k * vn u k x) * (S u l * vn u l y)) / 2 + ((S u l * vn u l x) * (S u k * vn u k y)) / 2 := by
          intro k l; ring
        simp_rw [h1, Finset.sum_add_distrib]
        have hswap :
            ∑ k : (wloc u).idx, ∑ l : (wloc u).idx, ((S u l * vn u l x) * (S u k * vn u k y)) / 2 =
            ∑ k : (wloc u).idx, ∑ l : (wloc u).idx, ((S u k * vn u k x) * (S u l * vn u l y)) / 2 := by
          rw [Finset.sum_comm]
        rw [hswap, ← two_mul]
        have hhalf : 2 * ∑ k : (wloc u).idx, ∑ l : (wloc u).idx,
            ((S u k * vn u k x) * (S u l * vn u l y)) / 2 =
            ∑ k : (wloc u).idx, ∑ l : (wloc u).idx, (S u k * vn u k x) * (S u l * vn u l y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => by ring)
        rw [hhalf, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
      rw [hA, hB]
    rw [hlag, ← hG_eq u]
    ring
  -- Step 4: Global ⟨Wbar, X⟩ = ∑ u, G u * ⟨Wbar_u, X_u⟩ ≥ 0
  have hglob_inner :
      gramInner Wbar vecGlob =
        ∑ u : U, G u * gramInner (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) (vn u) := by
    dsimp [gramInner]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ x : V u,
        ∑ q : (Σ u' : U, V u'),
          Wbar ⟨u, x⟩ q * ∑ idx : Idx, vecGlob idx ⟨u, x⟩ * vecGlob idx q =
        ∑ y : V u,
          Wbar ⟨u, x⟩ ⟨u, y⟩ * (G u * ∑ k : (wloc u).idx, vn u k x * vn u k y) := by
      intro x
      rw [Fintype.sum_sigma]
      have hzero : ∀ u' : U,
          (∑ y : V u', Wbar ⟨u, x⟩ ⟨u', y⟩ * ∑ idx : Idx, vecGlob idx ⟨u, x⟩ * vecGlob idx ⟨u', y⟩) =
          if u = u' then
            ∑ y : V u, Wbar ⟨u, x⟩ ⟨u, y⟩ * (G u * ∑ k : (wloc u).idx, vn u k x * vn u k y)
          else 0 := by
        intro u'
        by_cases h : u = u'
        · subst h
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [hblock_gram u x y]
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          rw [htight u u' h x y, zero_mul]
      simp_rw [hzero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  -- Step 5: Global tr(X) = ∑ u, G u * tr(X_u)
  have hglob_tr : gramTr vecGlob = ∑ u : U, G u * gramTr (vn u) := by
    dsimp [gramTr]
    rw [Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hdiag : ∀ x : V u,
        ∑ idx : Idx, (vecGlob idx ⟨u, x⟩) ^ 2 = G u * ∑ k : (wloc u).idx, (vn u k x) ^ 2 := by
      intro x
      have h := hblock_gram u x x
      simp_rw [← sq] at h
      exact h
    simp_rw [hdiag]
    rw [← Finset.mul_sum, Finset.sum_comm]
  -- Step 6: Global ⟨J, X⟩ = (∑ u, G u)^2 (residual vectors sum to 0!)
  have hglob_J : gramJ vecGlob = (∑ u : U, G u) ^ 2 := by
    dsimp [gramJ, Idx]
    rw [Fintype.sum_option]
    have hnone_sum : ∑ p : (Σ u : U, V u), vecGlob none p = ∑ u : U, G u := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [vecGlob]
      rw [Finset.sum_comm, hG_eq u]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.mul_sum]
      dsimp [S]
      ring
    have hsome_zero :
        ∑ q : (Σ u₀ : U, (wloc u₀).idx × (wloc u₀).idx),
          (∑ p : (Σ u : U, V u), vecGlob (some q) p) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun q _ => ?_)
      rcases q with ⟨u₀, ⟨k, l⟩⟩
      have hsum0 : ∑ p : (Σ u : U, V u), vecGlob (some ⟨u₀, (k, l)⟩) p = 0 := by
        rw [Fintype.sum_sigma]
        have hu : ∀ u : U,
            (∑ x : V u, vecGlob (some ⟨u₀, (k, l)⟩) ⟨u, x⟩) =
            if u = u₀ then
              ∑ x : V u₀, (S u₀ k * vn u₀ l x - S u₀ l * vn u₀ k x) / c2
            else 0 := by
          intro u
          by_cases h : u = u₀
          · subst h; simp [vecGlob]
          · simp [vecGlob, h]
        simp_rw [hu]
        rw [Finset.sum_ite_eq' (Finset.univ : Finset U) u₀]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp [S]
        ring
      rw [hsum0]; ring
    rw [hnone_sum, hsome_zero, add_zero]
  -- Step 7: Assemble the global ThetaWitness
  have hsumG_pos : 0 < ∑ u : U, G u :=
    Finset.sum_pos (fun u _ => hG_pos u) Finset.univ_nonempty
  have hdenom_eq : gramTr vecGlob + gramInner Wbar vecGlob = ∑ u : U, G u := by
    rw [hglob_tr, hglob_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← mul_add, hvn_denom u, mul_one]
  refine
    { idx := Idx
      vec := vecGlob
      slack_nonneg := ?_
      denom_pos := ?_
      ratio_ge := ?_ }
  · rw [hglob_inner]
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (hG_pos u).le (hvn_slack u))
  · rw [hdenom_eq]; exact hsumG_pos
  · rw [hdenom_eq, hglob_J, sq]
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun u _ => hG_ge u)) hsumG_pos.le

/-! ### Part 3: Universal Looped Circulant Inequality for ALL `q ≥ 1` and ALL `r₀ ≥ 1` -/

/-- Cyclic reindexing helper on `ZMod m`: shifting by any constant `a` preserves full sums. -/
private lemma sum_shift_add {m : ℕ} [NeZero m] (a : ZMod m) (f : ZMod m → ℝ) :
    ∑ u : ZMod m, f (u + a) = ∑ u : ZMod m, f u :=
  Equiv.sum_comp (Equiv.addRight a) f

/-- Cyclic reindexing helper on `ZMod m`: subtracting any constant `a` preserves full sums. -/
private lemma sum_shift_sub {m : ℕ} [NeZero m] (a : ZMod m) (f : ZMod m → ℝ) :
    ∑ u : ZMod m, f (u - a) = ∑ u : ZMod m, f u :=
  Equiv.sum_comp (Equiv.subRight a) f

/-- **Core Operator Identity (`A₀ M = J - I`) on `ZMod (q * r₀ + 1)`:**
For every `f : ZMod (q * r₀ + 1) → ℝ` and every `u`:
  `∑ i ∈ Icc 1 r₀, ∑ j ∈ range q, f (u + i + j * r₀) = (∑ v, f v) - f u`. -/
private lemma circulant_operator_identity {q r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (f : ZMod (q * r₀ + 1) → ℝ) (u : ZMod (q * r₀ + 1)) :
    ∑ i ∈ Icc 1 r₀, ∑ j ∈ range q, f (u + (i : ZMod (q * r₀ + 1)) + ((j * r₀ : ℕ) : ZMod (q * r₀ + 1))) =
      (∑ v : ZMod (q * r₀ + 1), f v) - f u := by
  let m := q * r₀ + 1
  have : NeZero m := ⟨by positivity⟩
  -- Bijection `(i, j) ∈ Icc 1 r₀ ×ˢ range q ↦ i + j * r₀ ∈ Icc 1 (q * r₀)`
  have h1 :
      ∑ i ∈ Icc 1 r₀, ∑ j ∈ range q, f (u + (i : ZMod m) + ((j * r₀ : ℕ) : ZMod m)) =
        ∑ k ∈ Icc 1 (q * r₀), f (u + (k : ZMod m)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * r₀) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      rw [Finset.mem_Icc] at hi ⊢
      rw [Finset.mem_range] at hj
      constructor
      · omega
      · have : p.2 + 1 ≤ q := hj
        nlinarith
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hi₁, _⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hi₂, _⟩
      rw [Finset.mem_Icc] at hi₁ hi₂
      have hmod : (p₁.1 - 1) + p₁.2 * r₀ = (p₂.1 - 1) + p₂.2 * r₀ := by omega
      have hrem : p₁.1 - 1 = p₂.1 - 1 := by
        have h1' := congrArg (· % r₀) hmod
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show p₁.1 - 1 < r₀ by omega),
          Nat.mod_eq_of_lt (show p₂.1 - 1 < r₀ by omega)] at h1'
        exact h1'
      have hquot : p₁.2 = p₂.2 := by nlinarith
      exact Prod.ext (by omega) hquot
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨((k - 1) % r₀ + 1, (k - 1) / r₀), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        have hmodlt : (k - 1) % r₀ < r₀ := Nat.mod_lt _ (by omega)
        have hdivlt : (k - 1) / r₀ < q := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          omega
        exact ⟨⟨by omega, by omega⟩, hdivlt⟩
      · dsimp only
        have hdiv := Nat.div_add_mod (k - 1) r₀
        rw [mul_comm] at hdiv
        omega
    · intro p _
      congr 1
      push_cast
      ring
  rw [h1]
  -- Complete the sum with `k = 0` to cover all of `ZMod m`
  have hfull : ∑ k ∈ range m, f (u + (k : ZMod m)) = ∑ v : ZMod m, f v := by
    let g : Fin m → ZMod m := fun t => u + (t.val : ZMod m)
    have hginj : Function.Injective g := by
      intro a b hab
      have hcast : (a.val : ZMod m) = (b.val : ZMod m) := add_left_cancel hab
      have hmod := (ZMod.natCast_eq_natCast_iff' a.val b.val m).mp hcast
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      exact Fin.ext hmod
    have hgbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by rw [Fintype.card_fin, ZMod.card]⟩
    let e : Fin m ≃ ZMod m := Equiv.ofBijective g hgbij
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => f (u + (k : ZMod m)))]
    exact Equiv.sum_comp e f
  have hsplit : ∑ k ∈ range m, f (u + (k : ZMod m)) =
      f u + ∑ k ∈ Icc 1 (q * r₀), f (u + (k : ZMod m)) := by
    have hrange : range m = insert 0 (Icc 1 (q * r₀)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc, m]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have _ := hq
  linarith

/-- **Existence of Strictly Positive Solution to `(A₀ + D_c) x = 1` on `ZMod (q * r₀ + 1)`:**
Constructed via monotone bounded convergence (`tendsto_atTop_ciSup`) of the Neumann iteration
for `(I - D_c M) z = c`, followed by `α = (r₀ + ∑ z)⁻¹ > 0`, `y = α z`, `x = α 1 + M y > 0`. -/
private lemma exists_pos_circulant_sol {q r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (c : ZMod (q * r₀ + 1) → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∀ u, c u < 1 / (q : ℝ)) :
    ∃ x : ZMod (q * r₀ + 1) → ℝ, (∀ u, 0 < x u) ∧
      ∀ u, (∑ i ∈ Icc 1 r₀, x (u + (i : ZMod (q * r₀ + 1)))) + c u * x u = 1 := by
  let m := q * r₀ + 1
  have : NeZero m := ⟨by positivity⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr₀pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
  -- Contraction factor η = max_u (q * c u) ∈ [0, 1)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod m)) (fun u => (q : ℝ) * c u)
    Finset.univ_nonempty
  let η : ℝ := (q : ℝ) * c u₀
  have hη0 : 0 ≤ η := mul_nonneg hqpos.le (hc0 u₀)
  have hη1 : η < 1 := (lt_div_iff₀' hqpos).mp (hc1 u₀)
  have hqc_le : ∀ u : ZMod m, (q : ℝ) * c u ≤ η := fun u => hu₀ u (Finset.mem_univ u)
  -- Monotone Neumann sequence zSeq n u converging to the fixed point of z = c + D_c M z
  let step (f : ZMod m → ℝ) (u : ZMod m) : ℝ :=
    c u + c u * ∑ j ∈ range q, f (u + ((j * r₀ : ℕ) : ZMod m))
  let zSeq : ℕ → ZMod m → ℝ := fun n => Nat.rec (fun _ => 0) (fun _ f => step f) n
  have hz_nn : ∀ n u, 0 ≤ zSeq n u := by
    intro n
    induction n with
    | zero => intro u; exact le_refl 0
    | succ n ih =>
      intro u
      change 0 ≤ c u + c u * ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m))
      exact add_nonneg (hc0 u) (mul_nonneg (hc0 u) (Finset.sum_nonneg (fun j _ => ih _)))
  have hz_mono : ∀ n u, zSeq n u ≤ zSeq (n + 1) u := by
    intro n
    induction n with
    | zero => intro u; exact hz_nn 1 u
    | succ n ih =>
      intro u
      change c u + c u * ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)) ≤
        c u + c u * ∑ j ∈ range q, zSeq (n + 1) (u + ((j * r₀ : ℕ) : ZMod m))
      have hsum : ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)) ≤
          ∑ j ∈ range q, zSeq (n + 1) (u + ((j * r₀ : ℕ) : ZMod m)) :=
        Finset.sum_le_sum (fun j _ => ih _)
      nlinarith [hc0 u]
  let B : ℝ := 1 / ((q : ℝ) * (1 - η))
  have hBpos : 0 < B := by
    dsimp [B]
    exact div_pos one_pos (mul_pos hqpos (sub_pos.mpr hη1))
  have hz_bdd : ∀ n u, zSeq n u ≤ B := by
    intro n
    induction n with
    | zero => intro u; exact hBpos.le
    | succ n ih =>
      intro u
      change c u + c u * ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)) ≤ B
      have hsum : ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)) ≤ (q : ℝ) * B := by
        calc
          ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m))
              ≤ ∑ _j ∈ range q, B := Finset.sum_le_sum (fun j _ => ih _)
          _ = (q : ℝ) * B := by simp
      have hcu_le : c u ≤ 1 / (q : ℝ) := (hc1 u).le
      have hmul : c u * ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)) ≤ η * B := by
        have h1 : c u * ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)) ≤
            c u * ((q : ℝ) * B) := mul_le_mul_of_nonneg_left hsum (hc0 u)
        have h2 : c u * ((q : ℝ) * B) = ((q : ℝ) * c u) * B := by ring
        have h3 : ((q : ℝ) * c u) * B ≤ η * B := mul_le_mul_of_nonneg_right (hqc_le u) hBpos.le
        linarith
      have hBid : 1 / (q : ℝ) + η * B = B := by
        dsimp [B]
        field_simp [hqpos.ne', (sub_pos.mpr hη1).ne']
        ring
      linarith
  -- Limit z u = ⨆ n, zSeq n u satisfies z u = c u + c u * (M z) u and z u ≥ 0
  let z : ZMod m → ℝ := fun u => ⨆ n : ℕ, zSeq n u
  have hz_tend : ∀ u, Filter.Tendsto (fun n => zSeq n u) Filter.atTop (nhds (z u)) := by
    intro u
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => hz_mono n u))
      ⟨B, Set.forall_mem_range.mpr (fun n => hz_bdd n u)⟩
  have hz_ge0 : ∀ u, 0 ≤ z u := by
    intro u
    exact le_ciSup ⟨B, Set.forall_mem_range.mpr (fun n => hz_bdd n u)⟩ 0
  have hz_fix : ∀ u, z u = c u + c u * ∑ j ∈ range q, z (u + ((j * r₀ : ℕ) : ZMod m)) := by
    intro u
    have hL : Filter.Tendsto (fun n => zSeq (n + 1) u) Filter.atTop (nhds (z u)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hz_tend u)
    have hR : Filter.Tendsto
        (fun n => c u + c u * ∑ j ∈ range q, zSeq n (u + ((j * r₀ : ℕ) : ZMod m)))
        Filter.atTop
        (nhds (c u + c u * ∑ j ∈ range q, z (u + ((j * r₀ : ℕ) : ZMod m)))) := by
      exact tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun j _ => hz_tend _)))
    exact tendsto_nhds_unique hL hR
  -- Normalize: α = 1 / (r₀ + ∑ z) > 0, y = α z ≥ 0, x = α 1 + M y > 0
  let Z : ℝ := ∑ u : ZMod m, z u
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg (fun u _ => hz_ge0 u)
  have hrZ_pos : 0 < (r₀ : ℝ) + Z := by linarith
  let α : ℝ := 1 / ((r₀ : ℝ) + Z)
  have hα_pos : 0 < α := div_pos one_pos hrZ_pos
  let y : ZMod m → ℝ := fun u => α * z u
  have hy0 : ∀ u, 0 ≤ y u := fun u => mul_nonneg hα_pos.le (hz_ge0 u)
  let x : ZMod m → ℝ := fun u => α + ∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod m))
  have hxpos : ∀ u, 0 < x u := by
    intro u
    dsimp [x]
    have hnn : 0 ≤ ∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod m)) :=
      Finset.sum_nonneg (fun j _ => hy0 _)
    linarith
  have hcx : ∀ u, c u * x u = y u := by
    intro u
    dsimp [x, y]
    have h1 := congrArg (α * ·) (hz_fix u)
    simp only [mul_add, Finset.mul_sum] at h1 ⊢
    rw [h1]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun j _ => by ring)
  refine ⟨x, hxpos, fun u => ?_⟩
  rw [hcx u]
  have hAx : ∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m)) =
      (r₀ : ℝ) * α + ((∑ v : ZMod m, y v) - y u) := by
    dsimp [x]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show r₀ + 1 - 1 = r₀ by omega, nsmul_eq_mul]
    congr 1
    exact circulant_operator_identity hq hr₀ y u
  have hY_eq : ∑ v : ZMod m, y v = α * Z := by
    dsimp [y, Z]
    rw [← Finset.mul_sum]
  rw [hAx, hY_eq]
  have hnorm : (r₀ : ℝ) * α + α * Z = 1 := by
    dsimp [α]
    field_simp [hrZ_pos.ne']
  linarith

/-- AM–GM shift bound: for EVERY `y : ZMod m → ℝ`,
  `∑ u, y u * (∑ j ∈ range q, y (u + j * r₀)) ≤ q * ∑ u, (y u)^2`. -/
private lemma shift_quad_le_q_mul_sq {q r₀ : ℕ}
    (y : ZMod (q * r₀ + 1) → ℝ) :
    ∑ u : ZMod (q * r₀ + 1), y u * ∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod (q * r₀ + 1))) ≤
      (q : ℝ) * ∑ u : ZMod (q * r₀ + 1), (y u) ^ 2 := by
  let m := q * r₀ + 1
  have : NeZero m := ⟨by positivity⟩
  have hexp :
      ∑ u : ZMod m, y u * ∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod m)) =
        ∑ j ∈ range q, ∑ u : ZMod m, y u * y (u + ((j * r₀ : ℕ) : ZMod m)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hexp]
  have hterm : ∀ j : ℕ,
      ∑ u : ZMod m, y u * y (u + ((j * r₀ : ℕ) : ZMod m)) ≤ ∑ u : ZMod m, (y u) ^ 2 := by
    intro j
    let a : ZMod m := ((j * r₀ : ℕ) : ZMod m)
    have hshift : ∑ u : ZMod m, (y (u + a)) ^ 2 = ∑ u : ZMod m, (y u) ^ 2 :=
      sum_shift_add a (fun u => (y u) ^ 2)
    have hnn : 0 ≤ ∑ u : ZMod m, (y u - y (u + a)) ^ 2 :=
      Finset.sum_nonneg (fun u _ => sq_nonneg _)
    have hsq : ∑ u : ZMod m, (y u - y (u + a)) ^ 2 =
        (∑ u : ZMod m, (y u) ^ 2) + (∑ u : ZMod m, (y (u + a)) ^ 2) -
          2 * ∑ u : ZMod m, y u * y (u + a) := by
      have h1 : ∀ u : ZMod m, (y u - y (u + a)) ^ 2 =
          (y u) ^ 2 + (y (u + a)) ^ 2 - 2 * (y u * y (u + a)) := fun u => by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  calc
    ∑ j ∈ range q, ∑ u : ZMod m, y u * y (u + ((j * r₀ : ℕ) : ZMod m))
        ≤ ∑ _j ∈ range q, ∑ u : ZMod m, (y u) ^ 2 := Finset.sum_le_sum (fun j _ => hterm j)
    _ = (q : ℝ) * ∑ u : ZMod m, (y u) ^ 2 := by simp

/-- **Theorem 3 (Universal Looped Circulant Inequality, ALL `q ≥ 1` and ALL `r₀ ≥ 1`):**
For ANY `q ≥ 1`, ANY `r₀ ≥ 1`, ANY `c : ZMod (q * r₀ + 1) → ℝ` with `0 ≤ c u < 1 / q`, and
ANY probability distribution `s` on `ZMod (q * r₀ + 1)` (`∑ u, s u = 1`) satisfying
  `∀ u, t ≤ (∑ i ∈ Icc 1 r₀, s (u + i)) + c u * s u`,
we have:
  `q * t ≤ 1 - (∑ u, (1 - q * c u)⁻¹)⁻¹`. -/
theorem universal_looped_circulant_inequality {q r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (c : ZMod (q * r₀ + 1) → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∀ u, c u < 1 / (q : ℝ))
    (s : ZMod (q * r₀ + 1) → ℝ) (hs1 : ∑ u, s u = 1)
    {t : ℝ} (ht : ∀ u, t ≤ (∑ i ∈ Icc 1 r₀, s (u + (i : ZMod (q * r₀ + 1)))) + c u * s u) :
    (q : ℝ) * t ≤ 1 - (∑ u : ZMod (q * r₀ + 1), (1 - (q : ℝ) * c u)⁻¹)⁻¹ := by
  let m := q * r₀ + 1
  have : NeZero m := ⟨by positivity⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr₀pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
  have h1qc_pos : ∀ u : ZMod m, 0 < 1 - (q : ℝ) * c u := by
    intro u
    have := (lt_div_iff₀' hqpos).mp (hc1 u)
    linarith
  -- Step 1: Strictly positive primal `x` and dual `p` (via negation automorphism of `ZMod m`)
  obtain ⟨x, hxpos, hxeq⟩ := exists_pos_circulant_sol hq hr₀ c hc0 hc1
  let cRev : ZMod m → ℝ := fun u => c (-u)
  obtain ⟨xRev, hxRev_pos, hxRev_eq⟩ :=
    exists_pos_circulant_sol hq hr₀ cRev (fun u => hc0 (-u)) (fun u => hc1 (-u))
  let p : ZMod m → ℝ := fun u => xRev (-u)
  have hppos : ∀ u, 0 < p u := fun u => hxRev_pos (-u)
  have hpeq : ∀ u : ZMod m, (∑ i ∈ Icc 1 r₀, p (u - (i : ZMod m))) + c u * p u = 1 := by
    intro u
    have h := hxRev_eq (-u)
    dsimp [p, cRev] at h ⊢
    rw [neg_neg] at h
    have hsum : ∑ i ∈ Icc 1 r₀, xRev (-(u - (i : ZMod m))) =
        ∑ i ∈ Icc 1 r₀, xRev (-u + (i : ZMod m)) := by
      refine Finset.sum_congr rfl (fun i _ => by congr 1; ring)
    rw [hsum]
    exact h
  let X : ℝ := ∑ u : ZMod m, x u
  have hXpos : 0 < X := Finset.sum_pos (fun u _ => hxpos u) Finset.univ_nonempty
  -- Dual sum equals primal sum: ∑ p = X
  have hsum_p : ∑ u : ZMod m, p u = X := by
    have hL : ∑ u : ZMod m, p u =
        (∑ u : ZMod m, p u * ∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m))) +
          ∑ u : ZMod m, c u * p u * x u := by
      calc
        ∑ u : ZMod m, p u
            = ∑ u : ZMod m, p u * ((∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m))) + c u * x u) := by
              refine Finset.sum_congr rfl (fun u _ => ?_); rw [hxeq u, mul_one]
        _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun u _ => by ring)
    have hshift :
        ∑ u : ZMod m, p u * ∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m)) =
          ∑ u : ZMod m, (∑ i ∈ Icc 1 r₀, p (u - (i : ZMod m))) * x u := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ i ∈ Icc 1 r₀, ∑ u : ZMod m, p (u - (i : ZMod m)) * x u)
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have h := sum_shift_sub (i : ZMod m) (fun u : ZMod m => p u * x (u + (i : ZMod m)))
        rw [← h]
        refine Finset.sum_congr rfl (fun u _ => by rw [sub_add_cancel])
      · exact Finset.sum_comm
    rw [hL, hshift, ← Finset.sum_add_distrib]
    dsimp [X]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h := hpeq u
    calc
      (∑ i ∈ Icc 1 r₀, p (u - (i : ZMod m))) * x u + c u * p u * x u
          = ((∑ i ∈ Icc 1 r₀, p (u - (i : ZMod m))) + c u * p u) * x u := by ring
      _ = x u := by rw [h, one_mul]
  -- Weak duality: X * t ≤ 1
  have hXt : X * t ≤ 1 := by
    have hshift :
        ∑ u : ZMod m, p u * ∑ i ∈ Icc 1 r₀, s (u + (i : ZMod m)) =
          ∑ u : ZMod m, (∑ i ∈ Icc 1 r₀, p (u - (i : ZMod m))) * s u := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ i ∈ Icc 1 r₀, ∑ u : ZMod m, p (u - (i : ZMod m)) * s u)
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have h := sum_shift_sub (i : ZMod m) (fun u : ZMod m => p u * s (u + (i : ZMod m)))
        rw [← h]
        refine Finset.sum_congr rfl (fun u _ => by rw [sub_add_cancel])
      · exact Finset.sum_comm
    calc
      X * t = ∑ u : ZMod m, p u * t := by rw [← Finset.sum_mul, hsum_p]
      _ ≤ ∑ u : ZMod m, p u * ((∑ i ∈ Icc 1 r₀, s (u + (i : ZMod m))) + c u * s u) :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (ht u) (hppos u).le)
      _ = (∑ u : ZMod m, p u * ∑ i ∈ Icc 1 r₀, s (u + (i : ZMod m))) +
            ∑ u : ZMod m, c u * p u * s u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ = ∑ u : ZMod m, ((∑ i ∈ Icc 1 r₀, p (u - (i : ZMod m))) + c u * p u) * s u := by
            rw [hshift, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ = 1 := by
            rw [← hs1]
            refine Finset.sum_congr rfl (fun u _ => ?_); rw [hpeq u, one_mul]
  -- Step 2: Change of variables y u = c u * x u ≥ 0, apply M to A₀ x = 1 - y
  let y : ZMod m → ℝ := fun u => c u * x u
  let Y : ℝ := ∑ u : ZMod m, y u
  have hy0 : ∀ u, 0 ≤ y u := fun u => mul_nonneg (hc0 u) (hxpos u).le
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun u _ => hy0 u)
  have hcard : (Fintype.card (ZMod m) : ℝ) = (q : ℝ) * (r₀ : ℝ) + 1 := by
    rw [ZMod.card]; dsimp [m]; push_cast; ring
  -- Conservation law: r₀ * X + Y = m = q * r₀ + 1
  have hcons : (r₀ : ℝ) * X + Y = (q : ℝ) * (r₀ : ℝ) + 1 := by
    have hsum_eq : ∑ u : ZMod m, ((∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m))) + y u) =
        (q : ℝ) * (r₀ : ℝ) + 1 := by
      have h1 : ∀ u : ZMod m, (∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m))) + y u = 1 := hxeq
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
    have hAx_sum : ∑ u : ZMod m, ∑ i ∈ Icc 1 r₀, x (u + (i : ZMod m)) = (r₀ : ℝ) * X := by
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ Icc 1 r₀, ∑ u : ZMod m, x (u + (i : ZMod m)) = X :=
        fun i _ => sum_shift_add (i : ZMod m) x
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc,
        show r₀ + 1 - 1 = r₀ by omega, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, hAx_sum] at hsum_eq
    exact hsum_eq
  -- Operator inversion: x u = (X - q) + (M y) u
  have hx_inv : ∀ u : ZMod m,
      x u = (X - (q : ℝ)) + ∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod m)) := by
    intro u
    have hMA :
        ∑ j ∈ range q, ∑ i ∈ Icc 1 r₀, x (u + ((j * r₀ : ℕ) : ZMod m) + (i : ZMod m)) =
          X - x u := by
      rw [Finset.sum_comm]
      have hcomm : ∀ i ∈ Icc 1 r₀, ∀ j ∈ range q,
          x (u + ((j * r₀ : ℕ) : ZMod m) + (i : ZMod m)) =
            x (u + (i : ZMod m) + ((j * r₀ : ℕ) : ZMod m)) := by
        intro i _ j _; congr 1; ring
      have hrew : ∑ i ∈ Icc 1 r₀, ∑ j ∈ range q,
            x (u + ((j * r₀ : ℕ) : ZMod m) + (i : ZMod m)) =
          ∑ i ∈ Icc 1 r₀, ∑ j ∈ range q,
            x (u + (i : ZMod m) + ((j * r₀ : ℕ) : ZMod m)) :=
        Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hcomm i hi j hj))
      rw [hrew]
      exact circulant_operator_identity hq hr₀ x u
    have hM1 :
        ∑ j ∈ range q,
          ((∑ i ∈ Icc 1 r₀, x (u + ((j * r₀ : ℕ) : ZMod m) + (i : ZMod m))) +
            y (u + ((j * r₀ : ℕ) : ZMod m))) = (q : ℝ) := by
      have h1 : ∀ j ∈ range q,
          (∑ i ∈ Icc 1 r₀, x (u + ((j * r₀ : ℕ) : ZMod m) + (i : ZMod m))) +
            y (u + ((j * r₀ : ℕ) : ZMod m)) = 1 :=
        fun j _ => hxeq (u + ((j * r₀ : ℕ) : ZMod m))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, hMA] at hM1
    linarith
  -- Step 3: d u = (1 - q * c u) * x u = x u - q * y u > 0 implies Y < 1
  let d : ZMod m → ℝ := fun u => x u - (q : ℝ) * y u
  have hd_eq : ∀ u, d u = (1 - (q : ℝ) * c u) * x u := by
    intro u; dsimp [d, y]; ring
  have hd_pos : ∀ u, 0 < d u := fun u => by
    rw [hd_eq u]; exact mul_pos (h1qc_pos u) (hxpos u)
  have hY_lt1 : Y < 1 := by
    have hsum_d_pos : 0 < ∑ u : ZMod m, d u :=
      Finset.sum_pos (fun u _ => hd_pos u) Finset.univ_nonempty
    have hsum_d : ∑ u : ZMod m, d u = X - (q : ℝ) * Y := by
      dsimp [d, X, Y]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_d] at hsum_d_pos
    nlinarith [hcons]
  have hXq_pos : 0 < X - (q : ℝ) := by nlinarith [hcons, hY_lt1]
  -- Step 4: Lower bound S := ∑ u, (1 - q * c u)⁻¹ ≥ X / (X - q) via Titu + AM–GM
  let S : ℝ := ∑ u : ZMod m, (1 - (q : ℝ) * c u)⁻¹
  have hS_lower : X / (X - (q : ℝ)) ≤ S := by
    rcases eq_or_lt_of_le hY0 with hYzero | hYpos
    · have hXeq : X = (q : ℝ) + 1 / (r₀ : ℝ) := by
        have : (r₀ : ℝ) * X = (q : ℝ) * (r₀ : ℝ) + 1 := by linarith [hcons, hYzero]
        field_simp [hr₀pos.ne']
        linarith
      have hterm : ∀ u : ZMod m, 1 ≤ (1 - (q : ℝ) * c u)⁻¹ := by
        intro u
        rw [one_le_inv₀ (h1qc_pos u)]
        nlinarith [hc0 u]
      have hSge : (q : ℝ) * (r₀ : ℝ) + 1 ≤ S := by
        calc
          (q : ℝ) * (r₀ : ℝ) + 1 = ∑ _u : ZMod m, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
          _ ≤ S := Finset.sum_le_sum (fun u _ => hterm u)
      have hXfrac : X / (X - (q : ℝ)) = (q : ℝ) * (r₀ : ℝ) + 1 := by
        rw [hXeq]
        field_simp [hr₀pos.ne']
        ring
      linarith
    · let T : ℝ := ∑ u : ZMod m, y u / d u
      have hS_rewrite : S = ((q : ℝ) * (r₀ : ℝ) + 1) + (q : ℝ) * T := by
        have hterm : ∀ u : ZMod m, (1 - (q : ℝ) * c u)⁻¹ = 1 + (q : ℝ) * (y u / d u) := by
          intro u
          have hdne : x u - (q : ℝ) * y u ≠ 0 := (hd_pos u).ne'
          have h1ne : (1 - (q : ℝ) * c u) ≠ 0 := (h1qc_pos u).ne'
          have hdeq' := hd_eq u
          dsimp [d] at hdeq' ⊢
          field_simp [hdne, h1ne]
          linarith [hdeq']
        dsimp [S, T]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
          mul_one, ← Finset.mul_sum]
      -- Cauchy–Schwarz (Titu's Lemma): Y^2 ≤ T * (∑ u, y u * d u)
      have hCS : Y ^ 2 ≤ T * (∑ u : ZMod m, y u * d u) := by
        let a : ZMod m → ℝ := fun u => Real.sqrt (y u / d u)
        let b : ZMod m → ℝ := fun u => Real.sqrt (y u * d u)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m)) a b
        have hab : ∑ u : ZMod m, a u * b u = Y := by
          have h1 : ∀ u : ZMod m, a u * b u = y u := by
            intro u
            dsimp [a, b]
            rw [← Real.sqrt_mul (div_nonneg (hy0 u) (hd_pos u).le)]
            have hmul : y u / d u * (y u * d u) = (y u) ^ 2 := by
              field_simp [(hd_pos u).ne']
            rw [hmul, Real.sqrt_sq (hy0 u)]
          simp_rw [h1]
          rfl
        have ha2 : ∑ u : ZMod m, (a u) ^ 2 = T :=
          Finset.sum_congr rfl (fun u _ => Real.sq_sqrt (div_nonneg (hy0 u) (hd_pos u).le))
        have hb2 : ∑ u : ZMod m, (b u) ^ 2 = ∑ u : ZMod m, y u * d u :=
          Finset.sum_congr rfl (fun u _ => Real.sq_sqrt (mul_nonneg (hy0 u) (hd_pos u).le))
        rw [hab, ha2, hb2] at hcs
        exact hcs
      -- Key 1-line upper bound via AM–GM on the shift permutations: ∑ y u * d u ≤ (X - q) * Y
      have hdenom_le : ∑ u : ZMod m, y u * d u ≤ (X - (q : ℝ)) * Y := by
        have hexp : ∑ u : ZMod m, y u * d u =
            (X - (q : ℝ)) * Y +
              (∑ u : ZMod m, y u * ∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod m))) -
              (q : ℝ) * ∑ u : ZMod m, (y u) ^ 2 := by
          have h1 : ∀ u : ZMod m,
              y u * d u = (X - (q : ℝ)) * y u +
                y u * (∑ j ∈ range q, y (u + ((j * r₀ : ℕ) : ZMod m))) -
                (q : ℝ) * (y u) ^ 2 := by
            intro u
            dsimp [d]
            rw [hx_inv u]
            ring
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith [shift_quad_le_q_mul_sq y]
      have hTnn : 0 ≤ T := Finset.sum_nonneg (fun u _ => div_nonneg (hy0 u) (hd_pos u).le)
      have hT_lower : Y / (X - (q : ℝ)) ≤ T := by
        have h1 : Y ^ 2 ≤ T * ((X - (q : ℝ)) * Y) :=
          hCS.trans (mul_le_mul_of_nonneg_left hdenom_le hTnn)
        rw [div_le_iff₀ hXq_pos]
        nlinarith
      rw [hS_rewrite]
      have hX_ident : X / (X - (q : ℝ)) =
          ((q : ℝ) * (r₀ : ℝ) + 1) + (q : ℝ) * (Y / (X - (q : ℝ))) := by
        have hrel : (r₀ : ℝ) * (X - (q : ℝ)) = 1 - Y := by linarith [hcons]
        field_simp [hXq_pos.ne']
        nlinarith [hrel]
      rw [hX_ident]
      nlinarith
  -- Step 5: Conclude q * t ≤ q / X ≤ 1 - S⁻¹
  have ht_le : (q : ℝ) * t ≤ (q : ℝ) / X := by
    rw [le_div_iff₀ hXpos]
    nlinarith
  have hS_inv : S⁻¹ ≤ (X - (q : ℝ)) / X := by
    have h1 : (X / (X - (q : ℝ)))⁻¹ = (X - (q : ℝ)) / X := by
      field_simp [hXpos.ne', hXq_pos.ne']
    rw [← h1]
    exact inv_anti₀ (div_pos hXpos hXq_pos) hS_lower
  have hident : 1 - (X - (q : ℝ)) / X = (q : ℝ) / X := by
    field_simp [hXpos.ne']
    ring
  linarith

/-- Division-free `Θ`-form of the Universal Looped Circulant Inequality:
  `1 ≤ (∑ u : ZMod (q * r₀ + 1), (1 - q * c u)⁻¹) * (1 - q * t)`. -/
theorem universal_looped_circulant_theta {q r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (c : ZMod (q * r₀ + 1) → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∀ u, c u < 1 / (q : ℝ))
    (s : ZMod (q * r₀ + 1) → ℝ) (hs1 : ∑ u, s u = 1)
    {t : ℝ} (ht : ∀ u, t ≤ (∑ i ∈ Icc 1 r₀, s (u + (i : ZMod (q * r₀ + 1)))) + c u * s u) :
    1 ≤ (∑ u : ZMod (q * r₀ + 1), (1 - (q : ℝ) * c u)⁻¹) * (1 - (q : ℝ) * t) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1qc_pos : ∀ u : ZMod (q * r₀ + 1), 0 < 1 - (q : ℝ) * c u := by
    intro u
    have := (lt_div_iff₀' hqpos).mp (hc1 u)
    linarith
  let S : ℝ := ∑ u : ZMod (q * r₀ + 1), (1 - (q : ℝ) * c u)⁻¹
  have hSpos : 0 < S :=
    Finset.sum_pos (fun u _ => inv_pos.mpr (h1qc_pos u)) Finset.univ_nonempty
  have hineq := universal_looped_circulant_inequality hq hr₀ c hc0 hc1 s hs1 ht
  have h1 : S⁻¹ ≤ 1 - (q : ℝ) * t := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hSpos.le
  rwa [mul_inv_cancel₀ hSpos.ne'] at h2

/-! ### Part 4: End-to-End RG Induction Step on Unequal `C_{q * r₀ + 1}(1..r₀)` Substitutions -/

/-- **Theorem 4 (Quantum Circulant Substitution RG Closure, ALL `q ≥ 1` and ALL `r₀ ≥ 1`):**
Suppose a global digraph on `Σ u : ZMod (q * r₀ + 1), V u` is a pair-tight substitution into
`C_{q * r₀ + 1}(1..r₀)` (`Wbar` vanishes across distinct modules `u ≠ u'`), where each module
`H_u` has internal density `c u ∈ [0, 1 / q)` and satisfies the inductive Quantum Hypothesis
`ThetaWitness (Wbar_u) ((1 - q * c u)⁻¹)`.

Then for ANY global fractional density `ρ` supported by a module probability distribution `s`
with `∀ u, ρ ≤ (∑ i ∈ Icc 1 r₀, s (u + i)) + c u * s u`:
1. The composite digraph ITSELF carries an explicit Quantum `Θ`-witness satisfying
   `1 ≤ Θ * (1 - q * ρ)` (so the Quantum Ball-Quadratic Hypothesis propagates to arbitrary
   unequal nested towers of `C_{q * r₀ + 1}(1..r₀)` bases!).
2. Whenever `r ≤ ρ * |V|` (e.g. `δ⁺(D) ≥ r` with `s u = |V_u| / |V|`), we unconditionally get
   `q * r < |V|`. -/
theorem quantum_circulant_substitution_closure {q r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    {V : ZMod (q * r₀ + 1) → Type} [∀ u, Fintype (V u)]
    (Wbar : (Σ u : ZMod (q * r₀ + 1), V u) → (Σ u : ZMod (q * r₀ + 1), V u) → ℝ)
    (htight : ∀ u u' : ZMod (q * r₀ + 1), u ≠ u' → ∀ (x : V u) (y : V u'),
      Wbar ⟨u, x⟩ ⟨u', y⟩ = 0)
    (c : ZMod (q * r₀ + 1) → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∀ u, c u < 1 / (q : ℝ))
    (wloc : ∀ u : ZMod (q * r₀ + 1),
      ThetaWitness (fun x y => Wbar ⟨u, x⟩ ⟨u, y⟩) ((1 - (q : ℝ) * c u)⁻¹))
    (s : ZMod (q * r₀ + 1) → ℝ) (hs1 : ∑ u, s u = 1)
    {ρ : ℝ} (hρ : ∀ u, ρ ≤ (∑ i ∈ Icc 1 r₀, s (u + (i : ZMod (q * r₀ + 1)))) + c u * s u)
    {r : ℕ} (hqr_rho : (r : ℝ) ≤ ρ * (Fintype.card (Σ u : ZMod (q * r₀ + 1), V u) : ℝ)) :
    q * r < Fintype.card (Σ u : ZMod (q * r₀ + 1), V u) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hΘpos : ∀ u : ZMod (q * r₀ + 1), 0 < (1 - (q : ℝ) * c u)⁻¹ := by
    intro u
    have := (lt_div_iff₀' hqpos).mp (hc1 u)
    exact inv_pos.mpr (by linarith)
  have wglob := quantum_rg_coherent_superadditivity Wbar htight
    (fun u => (1 - (q : ℝ) * c u)⁻¹) hΘpos wloc
  have hsum_pos : 0 < ∑ u : ZMod (q * r₀ + 1), (1 - (q : ℝ) * c u)⁻¹ :=
    Finset.sum_pos (fun u _ => hΘpos u) Finset.univ_nonempty
  have htheta := universal_looped_circulant_theta hq hr₀ c hc0 hc1 s hs1 hρ
  exact order_gt_of_theta_witness wglob hsum_pos hqr_rho htheta

end
end LeanCH.Breakthroughs20261207.QuantumBallQuad

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallQuad.quantum_ball_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallQuad.quantum_ball_quadratic_bound

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallQuad.order_gt_of_quantum_ball_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallQuad.order_gt_of_quantum_ball_quad

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallQuad.quantum_rg_coherent_superadditivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallQuad.quantum_rg_coherent_superadditivity

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallQuad.universal_looped_circulant_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallQuad.universal_looped_circulant_inequality

/-- info: 'LeanCH.Breakthroughs20261207.QuantumBallQuad.quantum_circulant_substitution_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.QuantumBallQuad.quantum_circulant_substitution_closure
