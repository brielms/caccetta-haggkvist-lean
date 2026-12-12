import checkpoints.direct_capstone.DirectCH.Primitives

/-! # Fractional Domination Non-Edge Lower Bound (`DEFICIT-FDN(q)` & `FRAC-DOM-NONEDGE(q)`)

Core reductions, structural closures, KKT bridges, and unconditional 4-free closure for the
scale-invariant quadratic non-edge program and its prime-reduced unconstrained parent:

1. **`DEFICIT-FDN(q)`** (`DeficitFDN q D`):
   For every `q`-free digraph `D = (V, A)` (`q ≥ 2`) and every `x : V → ℝ` with `x ≥ 0`:
   `xᵀ E x + q(q - 2) ∑_v max(0, 1 - (Aᵀ x)_v)² ≥ q(q - 2)`.
   - **Exact modular substitution closure** (`deficitFDN_subst`): reduces minimal counterexamples
     to **prime** `q`-free digraphs (eliminating all iterated blowups like `C₄[C₄[C₄]]`).
   - **Arbitrary one-way cut closure** (`deficitFDN_oneWayCut`): reduces to **strongly connected**.
   - **Edge monotonicity** (`deficitFDN_mono`): reduces to **maximal `q`-free** (`E = N₂ = N₂ᵀ` at `q=3`).
   - **Support minimality** (`deficitFDN_support_mono`): reduces to strictly positive `x > 0`.
   - **Exact vertex-deletion cancellation** (`deficitFDN_vertex_delete_cancel`) at Euler–Lagrange
     points `E x = q(q - 2) A d`.

2. **`FRAC-DOM-NONEDGE(q)`** (`FracDomNonedge q D`):
   `∀ x ≥ 0, (∀ v, 1 ≤ (Aᵀ x)_v) → q(q - 2) ≤ xᵀ E x` (at `q = 3`: `xᵀ E x ≥ 3`, i.e., `3r²/2`
   unordered non-edges — directly extending `AdaptiveDensity.lean`'s proved `5r²/4` bound to the
   exact `CH(3)` threshold!).
   - **3-line direct bridge to full literal `CH`** (`literal_CH_of_fracDomNonedge`, `literal_CH_of_deficitFDN`)
     for ALL `q ≥ 2`, without even needing a `D[D]` blowup.
   - **Exact tangent implication** (`oneVecCH_of_fracDomNonedge`) to `ONE-VEC-CH(q)`:
     `pᵀ A p + (1/2)‖p‖² + (q - 2) min_v (Aᵀ p)_v ≤ (q - 1) / q`.
   - **3-line `SEYMOUR-IN-U*(q)` bridge** (`fracDomNonedge_of_seymourDual`): at any KKT pair
     `E x = A μ`, any `σ ∈ Δ(V)` with `E σ ≥ (q - 2) A σ` and `(Aᵀ σ)_w ≤ 1/q` on `supp(μ)` proves
     `xᵀ E x ≥ q(q - 2)`.
   - **5-line `z = x + μ` KKT theorem** (`fracDomNonedge_z_equalized_bound`): if `V* < q(q - 2)`,
     then `M - 1 > (M + V*) / q` and `x_w + (A(x + μ))_w = M - 1` on every tight vertex `w`.

3. **Unconditional 6-Line Closure of `ONE-VEC-CH(3)` on ALL 4-Free Digraphs** (`oneVecCH_q3_of_fourFree`):
   Every finite 4-free digraph (`IsQFree D 4`) and probability vector `p ∈ Δ(V)` obeys the sharpened
   bound `min_v (Aᵀ p)_v + (1/6)‖p‖² ≤ 1/6 + (1/3) pᵀ E p ≤ 1/6 + (1/2) pᵀ E p`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: Core Definitions & Basic Identities -/

/-- Ordered non-edge quadratic form `xᵀ E x = ∑_{u ≠ v, ¬ D u v, ¬ D v u} x u * x v`. -/
def nonEdgeQuad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0

/-- Weighted non-edge degree `(E x)_u = ∑_{v ≠ u, ¬ D u v, ¬ D v u} x v`. -/
def nonEdgeLoad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x v else 0

/-- Weighted in-degree `(Aᵀ x)_v = ∑_{u ∈ N⁻(v)} x u`. -/
def inLoad {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ inN D v, x u

/-- Weighted out-degree `(A x)_u = ∑_{v ∈ N⁺(u)} x v`. -/
def outLoad {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ outN D u, x v

/-- Target constant `C_q = q(q - 2)` (cast to `ℝ`: `0, 3, 8, 15, ...` for `q = 2, 3, 4, 5, ...`). -/
def fdnConst (q : ℕ) : ℝ := (q : ℝ) * ((q : ℝ) - 2)

/-- Unconstrained `C¹` deficit functional
    `F_q(D, x) = xᵀ E x + q(q - 2) ∑_v max(0, 1 - (Aᵀ x)_v)²`. -/
def deficitFDN {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) : ℝ :=
  nonEdgeQuad D x + fdnConst q * ∑ v : V, (max 0 (1 - inLoad D x v)) ^ 2

/-- **`DEFICIT-FDN(q)`** property on a digraph `D`. -/
def DeficitFDN {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → fdnConst q ≤ deficitFDN q D x

/-- **`FRAC-DOM-NONEDGE(q)`** property on a digraph `D`:
    `∀ x ≥ 0, (∀ v, 1 ≤ (Aᵀ x)_v) → q(q - 2) ≤ xᵀ E x`. -/
def FracDomNonedge {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → (∀ v, 1 ≤ inLoad D x v) → fdnConst q ≤ nonEdgeQuad D x

/-- **`ONE-VEC-CH(q)`** (`D[T_∞]`-sharp form) on a digraph `D`:
    `∀ p ∈ Δ(V), c ≤ min_v (Aᵀ p)_v → pᵀ A p + (1/2)‖p‖² + (q - 2) c ≤ (q - 1) / q`. -/
def OneVecCH {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (p : V → ℝ) (c : ℝ), (∀ v, 0 ≤ p v) → (∑ v : V, p v = 1) →
    (∀ v, c ≤ inLoad D p v) →
    (∑ u : V, p u * outLoad D p u) + (1 / 2 : ℝ) * (∑ u : V, (p u) ^ 2) +
      ((q : ℝ) - 2) * c ≤ ((q : ℝ) - 1) / (q : ℝ)

lemma fdnConst_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ fdnConst q := by
  unfold fdnConst
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith

lemma nonEdgeQuad_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ nonEdgeQuad D x := by
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact mul_nonneg (hx u) (hx v)
  · exact le_rfl

lemma nonEdgeQuad_eq_sum_nonEdgeLoad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) :
    nonEdgeQuad D x = ∑ u : V, x u * nonEdgeLoad D x u := by
  unfold nonEdgeQuad nonEdgeLoad
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

lemma sum_mul_nonEdgeLoad_symm {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) :
    (∑ u : V, y u * nonEdgeLoad D x u) = ∑ u : V, x u * nonEdgeLoad D y u := by
  have h1 : ∀ a b : V → ℝ, (∑ u : V, a u * nonEdgeLoad D b u) =
      ∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then a u * b v else 0 := by
    intro a b
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold nonEdgeLoad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [h1 y x, h1 x y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v ≠ u ∧ ¬ D v u ∧ ¬ D u v
  · have h' : u ≠ v ∧ ¬ D u v ∧ ¬ D v u := ⟨h.1.symm, h.2.2, h.2.1⟩
    simp [h, h', mul_comm]
  · have h' : ¬ (u ≠ v ∧ ¬ D u v ∧ ¬ D v u) := fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
    simp [h, h']

lemma sum_mul_inLoad_eq_outLoad {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) :
    (∑ v : V, y v * inLoad D x v) = ∑ u : V, x u * outLoad D y u := by
  have hL : (∑ v : V, y v * inLoad D x v) = ∑ v : V, ∑ u : V, if D u v then x u * y v else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold inLoad inN
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  have hR : (∑ u : V, x u * outLoad D y u) = ∑ u : V, ∑ v : V, if D u v then x u * y v else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold outLoad outN
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [hL, hR, Finset.sum_comm]

lemma nonEdgeQuad_scale {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (c : ℝ) (x : V → ℝ) :
    nonEdgeQuad D (fun v => c * x v) = c ^ 2 * nonEdgeQuad D x := by
  unfold nonEdgeQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

lemma inLoad_scale {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (c : ℝ) (x : V → ℝ) (v : V) :
    inLoad D (fun u => c * x u) v = c * inLoad D x v := by
  unfold inLoad
  rw [← Finset.mul_sum]

/-- Exact orientation partition `xᵀ J x = ‖x‖² + 2 xᵀ A x + xᵀ E x` on every 2-free digraph. -/
lemma oriented_quad_partition {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2) (x : V → ℝ) :
    (∑ u : V, x u) ^ 2 = (∑ u : V, (x u) ^ 2) + 2 * (∑ u : V, x u * outLoad D x u) +
      nonEdgeQuad D x := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf2 1 (by omega) (by omega) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf2 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  have hsq : (∑ u : V, x u) ^ 2 = ∑ u : V, ∑ v : V, x u * x v := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  have hout : (∑ u : V, x u * outLoad D x u) = ∑ u : V, ∑ v : V, if D u v then x u * x v else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold outLoad outN
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hin : (∑ u : V, x u * outLoad D x u) = ∑ u : V, ∑ v : V, if D v u then x u * x v else 0 := by
    rw [hout, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have hdiag : (∑ u : V, (x u) ^ 2) = ∑ u : V, ∑ v : V, if u = v then x u * x v else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [sq]
  rw [hsq, two_mul, hdiag]
  rw [congrArg₂ (· + ·) hout hin]
  unfold nonEdgeQuad
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv; simp [hirr u]
  · by_cases h1 : D u v
    · have h2 : ¬ D v u := hasym u v h1
      simp [huv, h1, h2]
    · by_cases h2 : D v u
      · simp [huv, h1, h2]
      · simp [huv, h1, h2]

/-! ### Part 2: Core All-`q` Reduction Chain to Full Literal `CH` -/

/-- `DEFICIT-FDN(q)` immediately implies `FRAC-DOM-NONEDGE(q)` (zero deficit when `Aᵀ x ≥ 1`). -/
theorem fracDomNonedge_of_deficitFDN {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D] (h : DeficitFDN q D) :
    FracDomNonedge q D := by
  intro x hx hdom
  have hle := h x hx
  have hzero : (∑ v : V, (max (0 : ℝ) (1 - inLoad D x v)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    have hv : 1 - inLoad D x v ≤ 0 := by linarith [hdom v]
    rw [max_eq_left hv]; ring
  unfold deficitFDN at hle
  rw [hzero, mul_zero, add_zero] at hle
  exact hle

/-- Exact tangent implication (`FRAC-DOM-NONEDGE(q)` ⇒ `ONE-VEC-CH(q)` for all `q ≥ 2`):
    `q(q - 2) - (2(q - 2) M - ((q - 2) / q) M²) = ((q - 2) / q) (M - q)² ≥ 0`. -/
theorem oneVecCH_of_fracDomNonedge {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (hfdn : FracDomNonedge q D) :
    OneVecCH q D := by
  intro p c hp hsum hc
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpart := oriented_quad_partition hf2 p
  rw [hsum, one_pow] at hpart
  have hne_nn : 0 ≤ nonEdgeQuad D p := nonEdgeQuad_nonneg D hp
  by_cases hc_pos : 0 < c
  · let x : V → ℝ := fun v => c⁻¹ * p v
    have hx_nn : ∀ v, 0 ≤ x v := fun v => mul_nonneg (inv_nonneg.mpr hc_pos.le) (hp v)
    have hx_dom : ∀ v, 1 ≤ inLoad D x v := by
      intro v
      dsimp only [x]
      rw [inLoad_scale, inv_mul_eq_div, one_le_div hc_pos]
      exact hc v
    have hq_lb := hfdn x hx_nn hx_dom
    dsimp only [x] at hq_lb
    rw [nonEdgeQuad_scale, inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc_pos)] at hq_lb
    unfold fdnConst at hq_lb
    -- Multiply by `q` and complete the square: `(q - 2) * (1 - q * c)^2 ≥ 0`!
    have hsq : 0 ≤ ((q : ℝ) - 2) * (1 - (q : ℝ) * c) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    rw [le_div_iff₀ hq_pos]
    nlinarith
  · push Not at hc_pos
    have hc_le0 : ((q : ℝ) - 2) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc_pos
    rw [le_div_iff₀ hq_pos]
    nlinarith

/-- **2-Line Sharp Finite-`n` Consequence of `DEFICIT-FDN(q)`:**
    If `DeficitFDN q D` holds on an `n`-vertex digraph (`n ≥ 2`), then every `x ≥ 0` with
    `Aᵀ x ≥ 1` satisfies `xᵀ E x ≥ q(q - 2) * n / (n - 1)` (exact on all `C_{qk+1}(1..k)` and
    all iterated blowups `C₄^∘k`, recovering exact finite-`n` `δ⁻ ≤ (n - 1) / q`). -/
theorem fracDomNonedge_sharp_of_deficitFDN {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (hn : 2 ≤ Fintype.card V) (hdef : DeficitFDN q D)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hdom : ∀ v, 1 ≤ inLoad D x v) :
    fdnConst q * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) ≤ nonEdgeQuad D x := by
  set C := fdnConst q
  set Q := nonEdgeQuad D x
  set n : ℝ := (Fintype.card V : ℝ)
  have hC_pos : 0 < C := by
    unfold C fdnConst
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hQ_nn : 0 ≤ Q := nonEdgeQuad_nonneg D hx
  have hn2 : (2 : ℝ) ≤ n := by unfold n; exact_mod_cast hn
  have hden_pos : 0 < Q + C * n := by nlinarith
  let t : ℝ := (C * n) / (Q + C * n)
  have ht_pos : 0 < t := div_pos (by nlinarith) hden_pos
  have ht_le1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have htx := hdef (fun v => t * x v) (fun v => mul_nonneg ht_pos.le (hx v))
  have hne_t : nonEdgeQuad D (fun v => t * x v) = t ^ 2 * Q := nonEdgeQuad_scale D t x
  have hdef_t : (∑ v : V, (max (0 : ℝ) (1 - inLoad D (fun u => t * x u) v)) ^ 2) ≤
      n * (1 - t) ^ 2 := by
    calc (∑ v : V, (max (0 : ℝ) (1 - inLoad D (fun u => t * x u) v)) ^ 2)
        ≤ ∑ _v : V, (1 - t) ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 : inLoad D (fun u => t * x u) v = t * inLoad D x v := inLoad_scale D t x v
          have h2 : 1 - t * inLoad D x v ≤ 1 - t := by nlinarith [hdom v]
          have h3 : max (0 : ℝ) (1 - inLoad D (fun u => t * x u) v) ≤ 1 - t :=
            max_le (by linarith) (by linarith)
          have h4 : 0 ≤ max (0 : ℝ) (1 - inLoad D (fun u => t * x u) v) := le_max_left _ _
          nlinarith
      _ = n * (1 - t) ^ 2 := by simp [n]
  have hineq : C ≤ t ^ 2 * Q + C * (n * (1 - t) ^ 2) := by
    unfold deficitFDN at htx
    have hmul := mul_le_mul_of_nonneg_left hdef_t hC_pos.le
    linarith
  have hident : t ^ 2 * Q + C * (n * (1 - t) ^ 2) = (C * n * Q) / (Q + C * n) := by
    dsimp only [t]; field_simp; ring
  rw [hident, le_div_iff₀ hden_pos] at hineq
  rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < n - 1)]
  nlinarith

/-- **3-Line Direct Bridge from `FRAC-DOM-NONEDGE(q)` to Full Strict Literal `CH` (All `q ≥ 2`):**
    On any `q`-free digraph with `δ⁺ ≥ r` (applied to `D^rev` so `δ⁻ ≥ r`), setting `x = (1/r) 1`
    gives `n² - n = 2|A| + 2ē ≥ 2nr + q(q-2)r²`, which strictly fails at `n ≤ qr`, forcing `n ≥ qr + 1`. -/
theorem literal_CH_of_fracDomNonedge
    (hfdn : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → FracDomNonedge q D) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle2
  push Not at hle2
  set q := CH.ceilDiv n r with hq_def
  have hq3 : 3 ≤ q := by
    rw [hq_def]; dsimp [CH.ceilDiv]
    exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnr : n ≤ q * r := by
    rw [hq_def]; dsimp [CH.ceilDiv]
    have h1 := Nat.div_mul_le_self (n + r - 1) r
    have h2 : n + r - 1 < (n + r - 1) / r * r + r := by
      have := Nat.lt_div_mul_add (a := n + r - 1) hr; omega
    omega
  by_contra hno
  have hfree : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hno
  have hfree_rev : IsQFree (revAdj (chAdj G n)) q := isQFree_revAdj hfree
  have hfree2_rev : IsQFree (revAdj (chAdj G n)) 2 :=
    fun k hk1 hk2 => hfree_rev k hk1 (by omega)
  have hbound := hfdn q n hq3 hn (revAdj (chAdj G n)) hfree_rev
  let x : Fin n → ℝ := fun _ => (r : ℝ)⁻¹
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hx_nn : ∀ v, 0 ≤ x v := fun _ => inv_nonneg.mpr hr_pos.le
  have hx_dom : ∀ v, 1 ≤ inLoad (revAdj (chAdj G n)) x v := by
    intro v
    have hcard_eq : (inN (revAdj (chAdj G n)) v).card = (outN (chAdj G n) v).card := rfl
    have hdeg : (r : ℝ) ≤ ((inN (revAdj (chAdj G n)) v).card : ℝ) := by
      rw [hcard_eq]; exact_mod_cast ch_minOutdeg_to_finset_card hmin v
    unfold inLoad x
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, one_le_div hr_pos]
    exact hdeg
  have hne_ge := hbound x hx_nn hx_dom
  have hpart := oriented_quad_partition hfree2_rev x
  have hsum_x : (∑ u : Fin n, x u) = (n : ℝ) / (r : ℝ) := by
    simp [x, Finset.sum_const, div_eq_mul_inv]
  have hsum_sq : (∑ u : Fin n, (x u) ^ 2) = (n : ℝ) / (r : ℝ) ^ 2 := by
    simp [x, Finset.sum_const, div_eq_mul_inv, inv_pow]
  have harc_ge : (n : ℝ) / (r : ℝ) ≤ ∑ u : Fin n, x u * outLoad (revAdj (chAdj G n)) x u := by
    rw [← sum_mul_inLoad_eq_outLoad]
    calc (n : ℝ) / (r : ℝ) = ∑ _v : Fin n, (r : ℝ)⁻¹ * 1 := by
            simp [Finset.sum_const, div_eq_mul_inv]
      _ ≤ ∑ v : Fin n, x v * inLoad (revAdj (chAdj G n)) x v :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx_dom v) (hx_nn v)
  rw [hsum_x, hsum_sq] at hpart
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnr_r : (n : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hnr
  have hq2_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  unfold fdnConst at hne_ge
  -- Clear `(r : ℝ)^2 > 0` from `hpart`, `harc_ge`, `hne_ge`
  have hmul : ((n : ℝ) / (r : ℝ)) ^ 2 ≥ (n : ℝ) / (r : ℝ) ^ 2 + 2 * ((n : ℝ) / (r : ℝ)) +
      (q : ℝ) * ((q : ℝ) - 2) := by linarith
  have hclear : (n : ℝ) ^ 2 ≥ (n : ℝ) + 2 * (n : ℝ) * (r : ℝ) + (q : ℝ) * ((q : ℝ) - 2) * (r : ℝ) ^ 2 := by
    have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
    have h1 := mul_le_mul_of_nonneg_right hmul hr2.le
    have hlhs : ((n : ℝ) / (r : ℝ)) ^ 2 * (r : ℝ) ^ 2 = (n : ℝ) ^ 2 := by field_simp
    have hrhs : ((n : ℝ) / (r : ℝ) ^ 2 + 2 * ((n : ℝ) / (r : ℝ)) +
        (q : ℝ) * ((q : ℝ) - 2)) * (r : ℝ) ^ 2 =
        (n : ℝ) + 2 * (n : ℝ) * (r : ℝ) + (q : ℝ) * ((q : ℝ) - 2) * (r : ℝ) ^ 2 := by field_simp
    linarith
  have hnr2 : ((n : ℝ) - (r : ℝ)) ^ 2 ≤ (((q : ℝ) - 1) * (r : ℝ)) ^ 2 := by
    have hnr_gt : (r : ℝ) ≤ (n : ℝ) := by
      have : r ≤ n := by omega
      exact_mod_cast this
    nlinarith
  nlinarith

/-- **Direct Bridge from `DEFICIT-FDN(q)` to Full Strict Literal `CH` (All `q ≥ 2`):** -/
theorem literal_CH_of_deficitFDN
    (hdef : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → DeficitFDN q D) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_fracDomNonedge fun q m hq hm D _ hf =>
    fracDomNonedge_of_deficitFDN (hdef q m hq hm D hf)

/-! ### Part 3: Structural Closures of `DEFICIT-FDN(q)` (Prime, Strongly Connected, Maximal, `x > 0`) -/

/-- **1-Line Edge Monotonicity:** adding arcs only decreases `deficitFDN`. -/
theorem deficitFDN_mono {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D₁ D₂ : V → V → Prop} [DecidableRel D₁] [DecidableRel D₂]
    (hle : ∀ u v, D₁ u v → D₂ u v) (h2 : DeficitFDN q D₂) :
    DeficitFDN q D₁ := by
  intro x hx
  refine le_trans (h2 x hx) ?_
  unfold deficitFDN
  have hne : nonEdgeQuad D₂ x ≤ nonEdgeQuad D₁ x := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with h_2 h_1 h_1
    · exact le_rfl
    · exfalso; exact h_1 ⟨h_2.1, fun h => h_2.2.1 (hle u v h), fun h => h_2.2.2 (hle v u h)⟩
    · exact mul_nonneg (hx u) (hx v)
    · exact le_rfl
  have hdef : (∑ v : V, (max (0 : ℝ) (1 - inLoad D₂ x v)) ^ 2) ≤
      ∑ v : V, (max (0 : ℝ) (1 - inLoad D₁ x v)) ^ 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hin : inLoad D₁ x v ≤ inLoad D₂ x v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hx u)
      intro u hu; exact mem_inN.mpr (hle u v (mem_inN.mp hu))
    have hmax : max (0 : ℝ) (1 - inLoad D₂ x v) ≤ max (0 : ℝ) (1 - inLoad D₁ x v) :=
      max_le_max_left 0 (by linarith)
    nlinarith [le_max_left (0 : ℝ) (1 - inLoad D₂ x v)]
  exact add_le_add hne (mul_le_mul_of_nonneg_left hdef (fdnConst_nonneg hq))

/-- **2-Line Arbitrary One-Way Cut Closure (`⇒` Strongly Connected Minimal Counterexample):**
    If `P : V → Prop` has no incoming arcs from `¬ P` (`∀ u v, ¬ P u → P v → ¬ D u v`), then
    `DeficitFDN q D[P]` implies `DeficitFDN q D` immediately! -/
theorem deficitFDN_oneWayCut {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (P : V → Prop) [DecidablePred P]
    (hcut : ∀ u v : V, ¬ P u → P v → ¬ D u v)
    (hP : DeficitFDN q (fun a b : {v : V // P v} => D a.1 b.1)) :
    DeficitFDN q D := by
  intro x hx
  let xP : {v : V // P v} → ℝ := fun a => x a.1
  have hxP : ∀ a, 0 ≤ xP a := fun a => hx a.1
  refine le_trans (hP xP hxP) ?_
  unfold deficitFDN
  have hne : nonEdgeQuad (fun a b : {v : V // P v} => D a.1 b.1) xP ≤ nonEdgeQuad D x := by
    unfold nonEdgeQuad
    have hinner : ∀ a : {v : V // P v},
        (∑ b : {v : V // P v}, if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then xP a * xP b else 0) ≤
        ∑ v : V, if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then x a.1 * x v else 0 := by
      intro a
      have hsub_eq : (∑ b : {v : V // P v},
            if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then xP a * xP b else 0) =
          ∑ v ∈ Finset.univ.filter P,
            if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then x a.1 * x v else 0 := by
        rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun v => by simp)
          (fun v => if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then x a.1 * x v else 0)]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [xP, ne_eq, Subtype.ext_iff]
      rw [hsub_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => ?_
      split_ifs
      · exact mul_nonneg (hx a.1) (hx v)
      · exact le_rfl
    calc (∑ a : {v : V // P v}, ∑ b : {v : V // P v},
            if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then xP a * xP b else 0)
        ≤ ∑ a : {v : V // P v}, ∑ v : V,
            if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then x a.1 * x v else 0 :=
          Finset.sum_le_sum fun a _ => hinner a
      _ = ∑ u ∈ Finset.univ.filter P, ∑ v : V,
            if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0 :=
          (Finset.sum_subtype (Finset.univ.filter P) (fun v => by simp)
            (fun u => ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0)).symm
      _ ≤ ∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
            Finset.sum_nonneg fun v _ => by split_ifs; exact mul_nonneg (hx u) (hx v); exact le_rfl
  have hdef : (∑ a : {v : V // P v}, (max (0 : ℝ) (1 - inLoad (fun c d : {v : V // P v} => D c.1 d.1) xP a)) ^ 2) ≤
      ∑ v : V, (max (0 : ℝ) (1 - inLoad D x v)) ^ 2 := by
    have hin_eq : ∀ a : {v : V // P v},
        inLoad (fun c d : {v : V // P v} => D c.1 d.1) xP a = inLoad D x a.1 := by
      intro a
      unfold inLoad inN xP
      rw [Finset.sum_filter, Finset.sum_filter]
      have hL : (∑ u : {v : V // P v}, if D u.1 a.1 then x u.1 else 0) =
          ∑ u ∈ Finset.univ.filter P, if D u a.1 then x u else 0 :=
        (Finset.sum_subtype (Finset.univ.filter P) (fun v => by simp)
          (fun u => if D u a.1 then x u else 0)).symm
      rw [hL]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have hzero : (∑ u ∈ Finset.univ.filter (fun v => ¬ P v), if D u a.1 then x u else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnp : ¬ P u := (Finset.mem_filter.mp hu).2
        simp [hcut u a.1 hnp a.2]
      rw [hzero, add_zero]
    simp_rw [hin_eq]
    rw [← Finset.sum_subtype (Finset.univ.filter P) (fun v => by simp)
      (fun v => (max (0 : ℝ) (1 - inLoad D x v)) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact add_le_add hne (mul_le_mul_of_nonneg_left hdef (fdnConst_nonneg hq))

/-- **1-Line Support Minimality:** deleting a vertex `z` with `x z = 0` only decreases `deficitFDN`. -/
theorem deficitFDN_support_mono {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    {x : V → ℝ} (z : V) (hz : x z = 0) :
    deficitFDN q (fun a b : {v : V // v ≠ z} => D a.1 b.1) (fun a => x a.1) ≤
      deficitFDN q D x := by
  have hsum_erase : ∀ (f : V → ℝ), f z = 0 → (∑ a : {v : V // v ≠ z}, f a.1) = ∑ v : V, f v := by
    intro f hfz
    rw [← Finset.sum_subtype (Finset.univ.erase z) (fun v => by simp [Finset.mem_erase]) f]
    have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ z)).symm
    rw [h1, hfz, zero_add]
  have hne : nonEdgeQuad (fun a b : {v : V // v ≠ z} => D a.1 b.1) (fun a => x a.1) =
      nonEdgeQuad D x := by
    unfold nonEdgeQuad
    have hinner : ∀ u : V, (∑ b : {v : V // v ≠ z},
          if u ≠ b.1 ∧ ¬ D u b.1 ∧ ¬ D b.1 u then x u * x b.1 else 0) =
        ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0 := by
      intro u
      exact hsum_erase (fun v => if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0)
        (by simp [hz])
    have h0 : (∑ v : V, if z ≠ v ∧ ¬ D z v ∧ ¬ D v z then x z * x v else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hz]
    calc (∑ a : {v : V // v ≠ z}, ∑ b : {v : V // v ≠ z},
            if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then x a.1 * x b.1 else 0)
        = ∑ a : {v : V // v ≠ z}, ∑ b : {v : V // v ≠ z},
            if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then x a.1 * x b.1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [ne_eq, Subtype.ext_iff]
      _ = ∑ a : {v : V // v ≠ z}, ∑ v : V,
            if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then x a.1 * x v else 0 :=
          Finset.sum_congr rfl fun a _ => hinner a.1
      _ = ∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0 :=
          hsum_erase (fun u => ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0) h0
  have hin : ∀ a : {v : V // v ≠ z},
      inLoad (fun c d : {v : V // v ≠ z} => D c.1 d.1) (fun c => x c.1) a = inLoad D x a.1 := by
    intro a
    unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter]
    exact hsum_erase (fun u => if D u a.1 then x u else 0) (by simp [hz])
  unfold deficitFDN
  rw [hne]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (fdnConst_nonneg hq))
  simp_rw [hin]
  rw [← Finset.sum_subtype (Finset.univ.erase z) (fun v => by simp [Finset.mem_erase])
    (fun v => (max (0 : ℝ) (1 - inLoad D x v)) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _

/-- **EXACT 5-Line Modular Substitution Closure (`⇒` PRIME Minimal Counterexample!):**
    If `DeficitFDN q D₀` and `DeficitFDN q H` hold on 2-free digraphs `D₀, H`, then
    `DeficitFDN q (substAdj D₀ x₀ H)` holds automatically! Every minimal counterexample to
    `DEFICIT-FDN(q)` is therefore **prime** (zero nontrivial modules, zero twins). -/
theorem deficitFDN_subst {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype U] [DecidableEq U]
    {q : ℕ} (hq : 2 ≤ q)
    {D₀ : V₀ → V₀ → Prop} [DecidableRel D₀] (hf₀ : IsQFree D₀ 2)
    (x₀ : V₀) {H : U → U → Prop} [DecidableRel H]
    (hD₀ : DeficitFDN q D₀) (hH : DeficitFDN q H) :
    DeficitFDN q (substAdj D₀ x₀ H) := by
  intro x hx
  let D := substAdj D₀ x₀ H
  let X : V₀ → ℝ := substWeight x₀ x
  let xH : U → ℝ := fun a => x (Sum.inr a)
  have hX_nn : ∀ v : V₀, 0 ≤ X v := by
    intro v; unfold X substWeight; split_ifs
    · exact Finset.sum_nonneg fun a _ => hx (Sum.inr a)
    · exact hx _
  have hxH_nn : ∀ a : U, 0 ≤ xH a := fun a => hx (Sum.inr a)
  have hirr₀ : ¬ D₀ x₀ x₀ := fun h => hf₀ 1 (by omega) (by omega) x₀ ⟨x₀, h, rfl⟩
  -- Helper: split a sum over `V₀` into `x₀` + `{v // v ≠ x₀}`
  have hsplitV₀ : ∀ (f : V₀ → ℝ), (∑ v : V₀, f v) = f x₀ + ∑ u : {v : V₀ // v ≠ x₀}, f u.1 := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.erase x₀) (fun v => by simp [Finset.mem_erase]) f]
    exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)).symm
  -- Step 1: Exact non-edge quadratic decomposition `xᵀ E_D x = Xᵀ E_{D₀} X + xHᵀ E_H xH`
  have hne_eq : nonEdgeQuad D x = nonEdgeQuad D₀ X + nonEdgeQuad H xH := by
    unfold nonEdgeQuad
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hLL : (∑ u : {v : V₀ // v ≠ x₀}, ∑ v : {v : V₀ // v ≠ x₀},
          if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧
            ¬ D (Sum.inl u) (Sum.inl v) ∧ ¬ D (Sum.inl v) (Sum.inl u)
          then x (Sum.inl u) * x (Sum.inl v) else 0) =
        ∑ u : {v : V₀ // v ≠ x₀}, ∑ v : {v : V₀ // v ≠ x₀},
          if u.1 ≠ v.1 ∧ ¬ D₀ u.1 v.1 ∧ ¬ D₀ v.1 u.1 then X u.1 * X v.1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hu : X u.1 = x (Sum.inl u) := by unfold X substWeight; simp [u.2]
      have hv : X v.1 = x (Sum.inl v) := by unfold X substWeight; simp [v.2]
      simp [D, substAdj, hu, hv, Subtype.ext_iff]
    have hLR : (∑ u : {v : V₀ // v ≠ x₀}, ∑ b : U,
          if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ∧
            ¬ D (Sum.inl u) (Sum.inr b) ∧ ¬ D (Sum.inr b) (Sum.inl u)
          then x (Sum.inl u) * x (Sum.inr b) else 0) =
        ∑ u : {v : V₀ // v ≠ x₀},
          if u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1 then X u.1 * X x₀ else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : X u.1 = x (Sum.inl u) := by unfold X substWeight; simp [u.2]
      have hx₀ : X x₀ = ∑ b : U, x (Sum.inr b) := by unfold X substWeight; simp
      by_cases hcond : ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1
      · simp [D, substAdj, u.2, hcond, hu, hx₀, Finset.mul_sum]
      · simp [D, substAdj, u.2, hcond]
    have hRL : (∑ a : U, ∑ v : {v : V₀ // v ≠ x₀},
          if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧
            ¬ D (Sum.inr a) (Sum.inl v) ∧ ¬ D (Sum.inl v) (Sum.inr a)
          then x (Sum.inr a) * x (Sum.inl v) else 0) =
        ∑ v : {v : V₀ // v ≠ x₀},
          if x₀ ≠ v.1 ∧ ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀ then X x₀ * X v.1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : X v.1 = x (Sum.inl v) := by unfold X substWeight; simp [v.2]
      have hx₀ : X x₀ = ∑ a : U, x (Sum.inr a) := by unfold X substWeight; simp
      by_cases hcond : ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀
      · simp [D, substAdj, v.2.symm, hcond, hv, hx₀, Finset.sum_mul]
      · simp [D, substAdj, v.2.symm, hcond]
    have hRR : (∑ a : U, ∑ b : U,
          if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ∧
            ¬ D (Sum.inr a) (Sum.inr b) ∧ ¬ D (Sum.inr b) (Sum.inr a)
          then x (Sum.inr a) * x (Sum.inr b) else 0) =
        ∑ a : U, ∑ b : U, if a ≠ b ∧ ¬ H a b ∧ ¬ H b a then xH a * xH b else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [D, substAdj, xH]
    have hD₀_split : (∑ u : V₀, ∑ v : V₀, if u ≠ v ∧ ¬ D₀ u v ∧ ¬ D₀ v u then X u * X v else 0) =
        (∑ v : {v : V₀ // v ≠ x₀}, if x₀ ≠ v.1 ∧ ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀ then X x₀ * X v.1 else 0) +
        (∑ u : {v : V₀ // v ≠ x₀}, if u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1 then X u.1 * X x₀ else 0) +
        (∑ u : {v : V₀ // v ≠ x₀}, ∑ v : {v : V₀ // v ≠ x₀},
          if u.1 ≠ v.1 ∧ ¬ D₀ u.1 v.1 ∧ ¬ D₀ v.1 u.1 then X u.1 * X v.1 else 0) := by
      rw [hsplitV₀]
      have hrow0 : (∑ v : V₀, if x₀ ≠ v ∧ ¬ D₀ x₀ v ∧ ¬ D₀ v x₀ then X x₀ * X v else 0) =
          ∑ v : {v : V₀ // v ≠ x₀}, if x₀ ≠ v.1 ∧ ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀ then X x₀ * X v.1 else 0 := by
        rw [hsplitV₀]; simp
      rw [hrow0]
      simp_rw [hsplitV₀ (fun v => if _ ≠ v ∧ ¬ D₀ _ v ∧ ¬ D₀ v _ then X _ * X v else 0),
        Finset.sum_add_distrib]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hLL, hLR, hRL, hRR, hD₀_split]
    ring
  -- Step 2: Exact in-load identities
  have hin_L : ∀ u : {v : V₀ // v ≠ x₀}, inLoad D x (Sum.inl u) = inLoad D₀ X u.1 := by
    intro u
    unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, hsplitV₀]
    have h1 : (∑ a : U, if D (Sum.inr a) (Sum.inl u) then x (Sum.inr a) else 0) =
        if D₀ x₀ u.1 then X x₀ else 0 := by
      have hx₀ : X x₀ = ∑ a : U, x (Sum.inr a) := by unfold X substWeight; simp
      by_cases h : D₀ x₀ u.1 <;> simp [D, substAdj, h, hx₀]
    have h2 : (∑ w : {v : V₀ // v ≠ x₀}, if D (Sum.inl w) (Sum.inl u) then x (Sum.inl w) else 0) =
        ∑ w : {v : V₀ // v ≠ x₀}, if D₀ w.1 u.1 then X w.1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : X w.1 = x (Sum.inl w) := by unfold X substWeight; simp [w.2]
      simp [D, substAdj, hw]
    rw [h1, h2, add_comm]
  have hin_R : ∀ a : U, inLoad D x (Sum.inr a) = inLoad D₀ X x₀ + inLoad H xH a := by
    intro a
    unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, hsplitV₀]
    have h0 : (if D₀ x₀ x₀ then X x₀ else 0) = 0 := by simp [hirr₀]
    have h1 : (∑ w : {v : V₀ // v ≠ x₀}, if D (Sum.inl w) (Sum.inr a) then x (Sum.inl w) else 0) =
        ∑ w : {v : V₀ // v ≠ x₀}, if D₀ w.1 x₀ then X w.1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : X w.1 = x (Sum.inl w) := by unfold X substWeight; simp [w.2]
      simp [D, substAdj, hw]
    have h2 : (∑ b : U, if D (Sum.inr b) (Sum.inr a) then x (Sum.inr b) else 0) =
        ∑ b : U, if H b a then xH b else 0 := by
      refine Finset.sum_congr rfl fun b _ => by simp [D, substAdj, xH]
    rw [h0, zero_add, h1, h2]
  -- Step 3: Rescale inside `H` by `t = max 0 (1 - inLoad D₀ X x₀)`!
  set t : ℝ := max 0 (1 - inLoad D₀ X x₀)
  have ht_nn : 0 ≤ t := le_max_left _ _
  have hH_block : fdnConst q * t ^ 2 ≤
      nonEdgeQuad H xH + fdnConst q * ∑ a : U, (max (0 : ℝ) (1 - inLoad D x (Sum.inr a))) ^ 2 := by
    by_cases ht : t = 0
    · rw [ht, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      exact add_nonneg (nonEdgeQuad_nonneg H hxH_nn)
        (mul_nonneg (fdnConst_nonneg hq) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht)
      have ht_eq : 1 - inLoad D₀ X x₀ = t := by
        have hlt : 0 < 1 - inLoad D₀ X x₀ := by
          by_contra hle; push Not at hle
          have : t = 0 := max_eq_left hle
          exact ht this
        exact (max_eq_right hlt.le).symm
      let z : U → ℝ := fun a => t⁻¹ * xH a
      have hz_nn : ∀ a : U, 0 ≤ z a := fun a => mul_nonneg (inv_nonneg.mpr ht_pos.le) (hxH_nn a)
      have hHz := hH z hz_nn
      have hmul := mul_le_mul_of_nonneg_right hHz (sq_nonneg t)
      have hne_z : nonEdgeQuad H z * t ^ 2 = nonEdgeQuad H xH := by
        dsimp only [z]
        rw [nonEdgeQuad_scale, inv_pow]
        field_simp
      have hdef_z : (∑ a : U, (max (0 : ℝ) (1 - inLoad H z a)) ^ 2) * t ^ 2 =
          ∑ a : U, (max (0 : ℝ) (1 - inLoad D x (Sum.inr a))) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_pow, max_mul_of_nonneg _ _ ht_pos.le, zero_mul]
        congr 2
        rw [hin_R a]
        dsimp only [z]
        rw [inLoad_scale]
        have htz : (1 - t⁻¹ * inLoad H xH a) * t = t - inLoad H xH a := by field_simp
        rw [htz, ← ht_eq]; ring
      unfold deficitFDN at hmul
      rw [add_mul, mul_assoc, hne_z, hdef_z] at hmul
      exact hmul
  -- Step 4: Combine with `D₀`!
  have hD₀_X := hD₀ X hX_nn
  unfold deficitFDN at hD₀_X ⊢
  change fdnConst q ≤ nonEdgeQuad D x + fdnConst q * ∑ v, (max (0 : ℝ) (1 - inLoad D x v)) ^ 2
  rw [hne_eq, Fintype.sum_sum_type]
  simp_rw [hin_L]
  rw [hsplitV₀ (fun v => (max (0 : ℝ) (1 - inLoad D₀ X v)) ^ 2)] at hD₀_X
  linarith

/-- **Exact 4-Line Vertex-Deletion Linear Cancellation at an Euler–Lagrange Point:**
    At any `x ≥ 0` on a 2-free digraph satisfying `E x = q(q - 2) A d` at vertex `w`
    (with `d_v = max(0, 1 - (Aᵀ x)_v)`), deleting vertex `w` cancels the entire linear term
    `-2 x_w (E x)_w + 2 q(q - 2) x_w (A d)_w = 0`, leaving:
    `F_q(D - w, x_{-w}) - F_q(D, x) ≤ q(q - 2) * |O_w| * x_w² - q(q - 2) * d_w²`. -/
theorem deficitFDN_vertex_delete_cancel {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (w : V)
    (hel : nonEdgeLoad D x w =
      fdnConst q * outLoad D (fun v => max (0 : ℝ) (1 - inLoad D x v)) w) :
    deficitFDN q (fun a b : {v : V // v ≠ w} => D a.1 b.1) (fun a => x a.1) - deficitFDN q D x ≤
      fdnConst q * ((outN D w).card : ℝ) * (x w) ^ 2 -
        fdnConst q * (max (0 : ℝ) (1 - inLoad D x w)) ^ 2 := by
  have hirr : ¬ D w w := fun h => hf2 1 (by omega) (by omega) w ⟨w, h, rfl⟩
  have hsplit : ∀ (f : V → ℝ), (∑ v : V, f v) = f w + ∑ a : {v : V // v ≠ w}, f a.1 := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.erase w) (fun v => by simp [Finset.mem_erase]) f]
    exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ w)).symm
  -- Non-edge drop: `x_{-w}ᵀ E_{-w} x_{-w} - xᵀ E x = -2 x_w (E x)_w`
  have hne_diff : nonEdgeQuad (fun a b : {v : V // v ≠ w} => D a.1 b.1) (fun a => x a.1) -
      nonEdgeQuad D x = -2 * x w * nonEdgeLoad D x w := by
    unfold nonEdgeQuad nonEdgeLoad
    have hD_split : (∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then x u * x v else 0) =
        (∑ v : {v : V // v ≠ w}, if w ≠ v.1 ∧ ¬ D w v.1 ∧ ¬ D v.1 w then x w * x v.1 else 0) +
        (∑ u : {v : V // v ≠ w}, if u.1 ≠ w ∧ ¬ D u.1 w ∧ ¬ D w u.1 then x u.1 * x w else 0) +
        (∑ u : {v : V // v ≠ w}, ∑ v : {v : V // v ≠ w},
          if u.1 ≠ v.1 ∧ ¬ D u.1 v.1 ∧ ¬ D v.1 u.1 then x u.1 * x v.1 else 0) := by
      rw [hsplit]
      have hrow0 : (∑ v : V, if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x w * x v else 0) =
          ∑ v : {v : V // v ≠ w}, if w ≠ v.1 ∧ ¬ D w v.1 ∧ ¬ D v.1 w then x w * x v.1 else 0 := by
        rw [hsplit]; simp
      rw [hrow0]
      simp_rw [hsplit (fun v => if _ ≠ v ∧ ¬ D _ v ∧ ¬ D v _ then x _ * x v else 0),
        Finset.sum_add_distrib]
      ring
    have hsub_eq : (∑ a : {v : V // v ≠ w}, ∑ b : {v : V // v ≠ w},
          if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then x a.1 * x b.1 else 0) =
        ∑ a : {v : V // v ≠ w}, ∑ b : {v : V // v ≠ w},
          if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then x a.1 * x b.1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [ne_eq, Subtype.ext_iff]
    have hrow_eq1 : (∑ v : {v : V // v ≠ w},
          if w ≠ v.1 ∧ ¬ D w v.1 ∧ ¬ D v.1 w then x w * x v.1 else 0) =
        x w * ∑ v : V, if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0 := by
      rw [hsplit (fun v => if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0)]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hrow_eq2 : (∑ u : {v : V // v ≠ w},
          if u.1 ≠ w ∧ ¬ D u.1 w ∧ ¬ D w u.1 then x u.1 * x w else 0) =
        x w * ∑ v : V, if w ≠ v ∧ ¬ D w v ∧ ¬ D v w then x v else 0 := by
      rw [← hrow_eq1]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u.1 ≠ w ∧ ¬ D u.1 w ∧ ¬ D w u.1
      · have h' : w ≠ u.1 ∧ ¬ D w u.1 ∧ ¬ D u.1 w := ⟨h.1.symm, h.2.2, h.2.1⟩
        simp [h, h', mul_comm]
      · have h' : ¬ (w ≠ u.1 ∧ ¬ D w u.1 ∧ ¬ D u.1 w) := fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
        simp [h, h']
    rw [hD_split, hsub_eq, hrow_eq1, hrow_eq2]
    ring
  -- In-load drop on `{v // v ≠ w}`: `inLoad D_{-w} x_{-w} a = inLoad D x a.1 - (if D w a.1 then x w else 0)`
  have hin_diff : ∀ a : {v : V // v ≠ w},
      inLoad (fun c d : {v : V // v ≠ w} => D c.1 d.1) (fun c => x c.1) a +
        (if D w a.1 then x w else 0) = inLoad D x a.1 := by
    intro a
    unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, hsplit (fun u => if D u a.1 then x u else 0)]
    ring
  -- Pointwise deficit square bound: `(d'_a)^2 - (d_a)^2 ≤ (if D w a.1 then x w^2 else 0) + 2 d_a (if D w a.1 then x w else 0)`
  have hdef_pt : ∀ a : {v : V // v ≠ w},
      (max (0 : ℝ) (1 - inLoad (fun c d : {v : V // v ≠ w} => D c.1 d.1) (fun c => x c.1) a)) ^ 2 -
      (max (0 : ℝ) (1 - inLoad D x a.1)) ^ 2 ≤
      (if D w a.1 then (x w) ^ 2 else 0) +
      2 * (max (0 : ℝ) (1 - inLoad D x a.1)) * (if D w a.1 then x w else 0) := by
    intro a
    set δ := if D w a.1 then x w else 0
    set d0 := max (0 : ℝ) (1 - inLoad D x a.1)
    set d1 := max (0 : ℝ) (1 - inLoad (fun c d : {v : V // v ≠ w} => D c.1 d.1) (fun c => x c.1) a)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; split_ifs; exact hx w; exact le_rfl
    have hd0_nn : 0 ≤ d0 := le_max_left _ _
    have hd1_eq : 1 - inLoad (fun c d : {v : V // v ≠ w} => D c.1 d.1) (fun c => x c.1) a =
        (1 - inLoad D x a.1) + δ := by linarith [hin_diff a]
    have hle1 : d0 ≤ d1 := max_le_max_left 0 (by linarith)
    have hle2 : d1 - d0 ≤ δ := by
      have : d1 ≤ d0 + δ := by
        dsimp only [d1]; rw [hd1_eq]
        exact max_le (by linarith) (by linarith [le_max_right (0 : ℝ) (1 - inLoad D x a.1)])
      linarith
    have hδsq : δ ^ 2 = if D w a.1 then (x w) ^ 2 else 0 := by dsimp only [δ]; split_ifs <;> ring
    nlinarith
  have hsum_def : (∑ a : {v : V // v ≠ w},
        (max (0 : ℝ) (1 - inLoad (fun c d : {v : V // v ≠ w} => D c.1 d.1) (fun c => x c.1) a)) ^ 2) -
      (∑ v : V, (max (0 : ℝ) (1 - inLoad D x v)) ^ 2) ≤
      ((outN D w).card : ℝ) * (x w) ^ 2 +
      2 * x w * outLoad D (fun v => max (0 : ℝ) (1 - inLoad D x v)) w -
      (max (0 : ℝ) (1 - inLoad D x w)) ^ 2 := by
    rw [hsplit (fun v => (max (0 : ℝ) (1 - inLoad D x v)) ^ 2)]
    have hsub_sum : (∑ a : {v : V // v ≠ w},
          (max (0 : ℝ) (1 - inLoad (fun c d : {v : V // v ≠ w} => D c.1 d.1) (fun c => x c.1) a)) ^ 2) -
        (∑ a : {v : V // v ≠ w}, (max (0 : ℝ) (1 - inLoad D x a.1)) ^ 2) ≤
        (∑ a : {v : V // v ≠ w}, if D w a.1 then (x w) ^ 2 else 0) +
        (∑ a : {v : V // v ≠ w}, 2 * (max (0 : ℝ) (1 - inLoad D x a.1)) * (if D w a.1 then x w else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => hdef_pt a
    have hcard_eq : (∑ a : {v : V // v ≠ w}, if D w a.1 then (x w) ^ 2 else 0) =
        ((outN D w).card : ℝ) * (x w) ^ 2 := by
      have h1 := hsplit (fun v => if D w v then (x w) ^ 2 else 0)
      simp only [hirr, ↓reduceIte, zero_add] at h1
      rw [← h1]
      unfold outN
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hout_eq : (∑ a : {v : V // v ≠ w},
          2 * (max (0 : ℝ) (1 - inLoad D x a.1)) * (if D w a.1 then x w else 0)) =
        2 * x w * outLoad D (fun v => max (0 : ℝ) (1 - inLoad D x v)) w := by
      have h1 := hsplit (fun v => 2 * (max (0 : ℝ) (1 - inLoad D x v)) * (if D w v then x w else 0))
      simp only [hirr, ↓reduceIte, mul_zero, zero_add] at h1
      rw [← h1]
      unfold outLoad outN
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    linarith
  unfold deficitFDN
  have hC := fdnConst_nonneg hq
  have hmul := mul_le_mul_of_nonneg_left hsum_def hC
  rw [hel] at hne_diff
  linarith

/-! ### Part 4: KKT & Seymour Dual Bridges for `FRAC-DOM-NONEDGE(q)` (All `q ≥ 3`) -/

/-- **3-Line `SEYMOUR-IN-U*(q)` Bridge (All `q ≥ 3`):**
    At any KKT pair `(x, μ)` with `Aᵀ x ≥ 1` and `E x = A μ`, if there exists `σ ∈ Δ(V)` with
    `E σ ≥ (q - 2) A σ` on `V` and `(Aᵀ σ)_w ≤ 1 / q` on `supp(μ)`, then `xᵀ E x ≥ q(q - 2)`. -/
theorem fracDomNonedge_of_seymourDual {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D]
    {x μ σ : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hdom : ∀ v, 1 ≤ inLoad D x v)
    (hμ : ∀ v, 0 ≤ μ v) (hkkt : ∀ v, nonEdgeLoad D x v = outLoad D μ v)
    (htight : ∀ v, 0 < μ v → inLoad D x v = 1)
    (hσ : ∀ v, 0 ≤ σ v) (hσ_sum : ∑ v : V, σ v = 1)
    (hsey : ∀ v, ((q : ℝ) - 2) * outLoad D σ v ≤ nonEdgeLoad D σ v)
    (hch : ∀ w, 0 < μ w → inLoad D σ w ≤ 1 / (q : ℝ)) :
    fdnConst q ≤ nonEdgeQuad D x := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  -- Step 1: `xᵀ E x = ∑ μ_w`
  have hV : nonEdgeQuad D x = ∑ w : V, μ w := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    simp_rw [hkkt]
    rw [← sum_mul_inLoad_eq_outLoad]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases eq_or_lt_of_le (hμ w) with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [htight w hpos, mul_one]
  -- Step 2: `q - 2 ≤ (q - 2) σᵀ Aᵀ x ≤ xᵀ E σ = σᵀ E x = σᵀ A μ = μᵀ Aᵀ σ ≤ (1/q) ∑ μ`
  have h1 : (q : ℝ) - 2 ≤ ((q : ℝ) - 2) * ∑ v : V, σ v * inLoad D x v := by
    calc (q : ℝ) - 2 = ((q : ℝ) - 2) * ∑ v : V, σ v * 1 := by
            simp [hσ_sum]
      _ ≤ ((q : ℝ) - 2) * ∑ v : V, σ v * inLoad D x v :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hdom v) (hσ v))
              (by linarith)
  have h2 : ((q : ℝ) - 2) * ∑ v : V, σ v * inLoad D x v ≤ ∑ v : V, x v * nonEdgeLoad D σ v := by
    rw [sum_mul_inLoad_eq_outLoad, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have := mul_le_mul_of_nonneg_left (hsey u) (hx u)
    linarith
  have h3 : (∑ v : V, x v * nonEdgeLoad D σ v) = ∑ w : V, μ w * inLoad D σ w := by
    rw [← sum_mul_nonEdgeLoad_symm]
    simp_rw [hkkt]
    rw [sum_mul_inLoad_eq_outLoad]
  have h4 : (∑ w : V, μ w * inLoad D σ w) ≤ (1 / (q : ℝ)) * ∑ w : V, μ w := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rcases eq_or_lt_of_le (hμ w) with h0 | hpos
    · rw [← h0]; simp
    · have := mul_le_mul_of_nonneg_left (hch w hpos) (hμ w)
      linarith
  have hcomb : (q : ℝ) - 2 ≤ (1 / (q : ℝ)) * nonEdgeQuad D x := by
    rw [hV]; linarith
  unfold fdnConst
  have := mul_le_mul_of_nonneg_left hcomb hq_pos.le
  field_simp at this ⊢
  linarith

/-- **5-Line `z = x + μ` KKT Theorem (All `q ≥ 3`):**
    At any KKT pair `(x, μ)` on a 2-free digraph with `x ≥ 0`, `Aᵀ x ≥ 1`, `E x = A μ`,
    `V* = xᵀ E x = ∑ μ < q(q - 2)`, and `M = ∑ x`:
    1. `x_v + (A(x + μ))_v + (Aᵀ x)_v = M` for every `v ∈ V` (so `x_w + (A(x + μ))_w = M - 1`
       on every tight vertex `w`);
    2. Whenever `0 < ‖x‖²` (i.e. `x ≠ 0`), `M - 1 > (M + V*) / q`. -/
theorem fracDomNonedge_z_equalized_bound {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {x μ : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hne0 : ∃ v, 0 < x v) (hdom : ∀ v, 1 ≤ inLoad D x v)
    (hkkt : ∀ v, nonEdgeLoad D x v = outLoad D μ v)
    (hlow : nonEdgeQuad D x < fdnConst q) :
    (∀ v : V, x v + outLoad D (fun u => x u + μ u) v + inLoad D x v = ∑ u : V, x u) ∧
    (∑ u : V, x u + nonEdgeQuad D x) / (q : ℝ) < (∑ u : V, x u) - 1 := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf2 1 (by omega) (by omega) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf2 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  have hrow : ∀ v : V, x v + outLoad D (fun u => x u + μ u) v + inLoad D x v = ∑ u : V, x u := by
    intro v
    have hsplit : outLoad D (fun u => x u + μ u) v = outLoad D x v + outLoad D μ v := by
      unfold outLoad; rw [Finset.sum_add_distrib]
    rw [hsplit, ← hkkt v]
    have hpart_v : x v + outLoad D x v + nonEdgeLoad D x v + inLoad D x v = ∑ u : V, x u := by
      have hx_v : x v = ∑ u : V, if v = u then x u else 0 := by simp
      unfold outLoad outN nonEdgeLoad inLoad inN
      rw [Finset.sum_filter, Finset.sum_filter, hx_v]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hvu : v = u
      · subst hvu; simp [hirr v]
      · by_cases h1 : D v u
        · have h2 : ¬ D u v := hasym v u h1
          simp [hvu, h1, h2]
        · by_cases h2 : D u v
          · simp [hvu, h1, h2]
          · simp [hvu, h1, h2]
    linarith
  refine ⟨hrow, ?_⟩
  set M := ∑ u : V, x u
  set Vstar := nonEdgeQuad D x
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq_pos : 0 < ∑ u : V, (x u) ^ 2 := by
    obtain ⟨v0, hv0⟩ := hne0
    calc 0 < (x v0) ^ 2 := sq_pos_of_pos hv0
      _ ≤ ∑ u : V, (x u) ^ 2 :=
        Finset.single_le_sum (fun u _ => sq_nonneg (x u)) (Finset.mem_univ v0)
  have hpart := oriented_quad_partition hf2 x
  have harc : M ≤ ∑ u : V, x u * outLoad D x u := by
    rw [← sum_mul_inLoad_eq_outLoad]
    calc M = ∑ u : V, x u * 1 := by simp [M]
      _ ≤ ∑ u : V, x u * inLoad D x u :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hdom u) (hx u)
  have hM_quad : Vstar + 2 * M < M ^ 2 := by linarith
  have hM_ge1 : 1 < M := by
    have hV_nn : 0 ≤ Vstar := nonEdgeQuad_nonneg D hx
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun u _ => hx u
    nlinarith
  -- From `(M - 1)^2 > 1 + Vstar` and `1 + Vstar < (q - 1)^2`, we get
  -- `((q - 1)(M - 1))^2 > (q - 1)^2 (1 + Vstar) > (1 + Vstar)^2`, hence `(q - 1)(M - 1) > 1 + Vstar`!
  unfold fdnConst at hlow
  have h1V_pos : 0 < 1 + Vstar := by linarith [nonEdgeQuad_nonneg D hx]
  have h1V_lt : 1 + Vstar < ((q : ℝ) - 1) ^ 2 := by nlinarith
  have hsq_strict : (1 + Vstar) ^ 2 < (((q : ℝ) - 1) * (M - 1)) ^ 2 := by
    have hstep1 : (1 + Vstar) ^ 2 < ((q : ℝ) - 1) ^ 2 * (1 + Vstar) := by nlinarith
    have hstep2 : ((q : ℝ) - 1) ^ 2 * (1 + Vstar) < ((q : ℝ) - 1) ^ 2 * (M - 1) ^ 2 :=
      mul_lt_mul_of_pos_left (by nlinarith) (by nlinarith)
    nlinarith
  have hlin : 1 + Vstar < ((q : ℝ) - 1) * (M - 1) := by nlinarith
  rw [div_lt_iff₀ hq_pos]
  linarith

/-! ### Part 5: Unconditional 6-Line Proof of `ONE-VEC-CH(3)` on ALL 4-Free Digraphs -/

/-- Strict second in-neighborhood relation `N₂ᵀ(v, z)`: `v ≠ z`, `¬ D z v`, `∃ u, D z u ∧ D u v`. -/
private def strictTwoIn {V : Type*} (D : V → V → Prop) (v z : V) : Prop :=
  v ≠ z ∧ ¬ D z v ∧ ∃ u : V, D z u ∧ D u v

/-- Self-contained 5-line weighted `CH(3)` lemma on any 4-free digraph (`IsQFree H 4`):
    every probability distribution `q` admits a vertex `u` with `(A_H q)_u ≤ 1/3`. -/
lemma weighted_CH3_of_fourFree {V : Type*} [Fintype V] [DecidableEq V]
    {H : V → V → Prop} [DecidableRel H] (hf4 : IsQFree H 4)
    {q : V → ℝ} (hq_nn : ∀ v, 0 ≤ q v) (hq_sum : ∑ v : V, q v = 1) :
    ∃ u : V, outLoad H q u ≤ 1 / 3 := by
  classical
  have hirr : ∀ u, ¬ H u u := fun u h => hf4 1 (by omega) (by omega) u ⟨u, h, rfl⟩
  have hasym : ∀ u v, H u v → ¬ H v u := fun u v h1 h2 =>
    hf4 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  have hno3 : ∀ a b c, H a b → H b c → ¬ H c a := fun a b c h1 h2 h3 =>
    hf4 3 (by omega) (by omega) a ⟨b, h1, ⟨c, h2, ⟨a, h3, rfl⟩⟩⟩
  have hno4 : ∀ a b c d, H a b → H b c → H c d → ¬ H d a := fun a b c d h1 h2 h3 h4 =>
    hf4 4 (by omega) (by omega) a ⟨b, h1, ⟨c, h2, ⟨d, h3, ⟨a, h4, rfl⟩⟩⟩⟩
  let N2 : V → V → Prop := fun a b => a ≠ b ∧ ¬ H a b ∧ ∃ w : V, H a w ∧ H w b
  -- Step 1: On a 4-free digraph, `{H a b, H b a, N2 a b, N2 b a}` are pairwise disjoint!
  have hsum_le : 2 * (∑ a : V, q a * (outLoad H q a + ∑ b : V, if N2 a b then q b else 0)) ≤
      (∑ a : V, q a) ^ 2 := by
    have hsq : (∑ a : V, q a) ^ 2 = ∑ a : V, ∑ b : V, q a * q b := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have h1 : (∑ a : V, q a * (outLoad H q a + ∑ b : V, if N2 a b then q b else 0)) =
        ∑ a : V, ∑ b : V, ((if H a b then q a * q b else 0) + (if N2 a b then q a * q b else 0)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold outLoad outN
      rw [Finset.sum_filter, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have h2 : (∑ a : V, ∑ b : V, ((if H a b then q a * q b else 0) + (if N2 a b then q a * q b else 0))) =
        ∑ a : V, ∑ b : V, ((if H b a then q a * q b else 0) + (if N2 b a then q a * q b else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        split_ifs <;> ring
    rw [two_mul, h1]
    conv_lhs => arg 2; rw [h2]
    rw [hsq]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hqq : 0 ≤ q a * q b := mul_nonneg (hq_nn a) (hq_nn b)
    by_cases h1ab : H a b
    · have h2ba : ¬ H b a := hasym a b h1ab
      have h3ab : ¬ N2 a b := fun h => h.2.1 h1ab
      have h4ba : ¬ N2 b a := fun ⟨_, _, w, hbw, hwa⟩ => hno3 a b w h1ab hbw hwa
      simp [h1ab, h2ba, h3ab, h4ba]
    · by_cases h2ba : H b a
      · have h3ab : ¬ N2 a b := fun ⟨_, _, w, haw, hwb⟩ => hno3 b a w h2ba haw hwb
        have h4ba : ¬ N2 b a := fun h => h.2.1 h2ba
        simp [h1ab, h2ba, h3ab, h4ba]
      · by_cases h3ab : N2 a b
        · have h4ba : ¬ N2 b a := by
            rintro ⟨_, _, w2, hbw2, hw2a⟩
            obtain ⟨_, _, w1, haw1, hw1b⟩ := h3ab
            exact hno4 a w1 b w2 haw1 hw1b hbw2 hw2a
          simp [h1ab, h2ba, h3ab, h4ba]
        · by_cases h4ba : N2 b a
          · simp [h1ab, h2ba, h3ab, h4ba]
          · simp [h1ab, h2ba, h3ab, h4ba, hqq]
  rw [hq_sum, one_pow] at hsum_le
  -- Step 2: Pick `x` with `q x > 0` and `outLoad H q x + N2_load x ≤ 1/2`
  have hex_x : ∃ x : V, outLoad H q x + (∑ b : V, if N2 x b then q b else 0) ≤ 1 / 2 := by
    by_contra hall
    push Not at hall
    have hgt : (1 / 2 : ℝ) < ∑ a : V, q a * (outLoad H q a + ∑ b : V, if N2 a b then q b else 0) := by
      have hpos_v : ∃ v0 : V, 0 < q v0 := by
        by_contra h0; push Not at h0
        have : ∑ v : V, q v ≤ 0 := Finset.sum_nonpos fun v _ => h0 v
        linarith
      obtain ⟨v0, hv0⟩ := hpos_v
      calc (1 / 2 : ℝ) = ∑ a : V, q a * (1 / 2) := by rw [← Finset.sum_mul, hq_sum, one_mul]
        _ < ∑ a : V, q a * (outLoad H q a + ∑ b : V, if N2 a b then q b else 0) :=
          Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hall a).le (hq_nn a))
            ⟨v0, Finset.mem_univ v0, mul_lt_mul_of_pos_left (hall v0) hv0⟩
    linarith
  obtain ⟨x, hx_le⟩ := hex_x
  by_cases hx3 : outLoad H q x ≤ 1 / 3
  · exact ⟨x, hx3⟩
  push Not at hx3
  -- Step 3: Inside `O(x)` (oriented!), average internal out-degree is `< (1/2) outLoad H q x`
  have hox_pos : 0 < outLoad H q x := by linarith
  have havg_int : 2 * (∑ y ∈ outN H x, q y * ∑ z ∈ outN H x, if H y z then q z else 0) ≤
      (outLoad H q x) ^ 2 := by
    have hsq : (outLoad H q x) ^ 2 = ∑ y ∈ outN H x, ∑ z ∈ outN H x, q y * q z := by
      unfold outLoad; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    have hL : (∑ y ∈ outN H x, q y * ∑ z ∈ outN H x, if H y z then q z else 0) =
        ∑ y ∈ outN H x, ∑ z ∈ outN H x, if H y z then q y * q z else 0 := by
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    have hR : (∑ y ∈ outN H x, ∑ z ∈ outN H x, if H y z then q y * q z else 0) =
        ∑ y ∈ outN H x, ∑ z ∈ outN H x, if H z y then q y * q z else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [two_mul, hL]
    conv_lhs => arg 2; rw [hR]
    rw [hsq]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    have hqq : 0 ≤ q y * q z := mul_nonneg (hq_nn y) (hq_nn z)
    by_cases h1 : H y z
    · simp [h1, hasym y z h1]
    · by_cases h2 : H z y <;> simp [h1, h2, hqq]
  have hex_y : ∃ y ∈ outN H x,
      (∑ z ∈ outN H x, if H y z then q z else 0) ≤ (1 / 2) * outLoad H q x := by
    by_contra hall
    push Not at hall
    have hpos_y : ∃ y0 ∈ outN H x, 0 < q y0 := by
      by_contra h0; push Not at h0
      have : outLoad H q x ≤ 0 := Finset.sum_nonpos fun y hy => h0 y hy
      linarith
    obtain ⟨y0, hy0, hqy0⟩ := hpos_y
    have hgt : (outLoad H q x) ^ 2 / 2 <
        ∑ y ∈ outN H x, q y * ∑ z ∈ outN H x, if H y z then q z else 0 := by
      have hhalf : (outLoad H q x) ^ 2 / 2 =
          ∑ y ∈ outN H x, q y * ((1 / 2) * outLoad H q x) := by
        unfold outLoad; rw [← Finset.sum_mul]; ring
      calc (outLoad H q x) ^ 2 / 2
          = ∑ y ∈ outN H x, q y * ((1 / 2) * outLoad H q x) := hhalf
        _ < ∑ y ∈ outN H x, q y * ∑ z ∈ outN H x, if H y z then q z else 0 :=
          Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (hall y hy).le (hq_nn y))
            ⟨y0, hy0, mul_lt_mul_of_pos_left (hall y0 hy0) hqy0⟩
    linarith
  obtain ⟨y, hy_mem, hy_int⟩ := hex_y
  have hxy : H x y := mem_outN.mp hy_mem
  -- Step 4: Every `z ∈ O(y)` lies in `O(x) ∪ N2(x)` (by 3-freeness!), giving `outLoad H q y ≤ 1/3`!
  have hy_total : outLoad H q y ≤
      (∑ z ∈ outN H x, if H y z then q z else 0) + ∑ b : V, if N2 x b then q b else 0 := by
    have h1 : (∑ z ∈ outN H x, if H y z then q z else 0) =
        ∑ z : V, if H x z ∧ H y z then q z else 0 := by
      unfold outN; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp_all
    rw [h1]
    unfold outLoad outN
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hyz : H y z
    · by_cases hxz : H x z
      · have hnn : 0 ≤ (if N2 x z then q z else 0) := by split_ifs; exact hq_nn z; exact le_rfl
        simp [hyz, hxz, hnn]
      · have hne : x ≠ z := fun h => by subst h; exact hasym x y hxy hyz
        have hn2 : N2 x z := ⟨hne, hxz, y, hxy, hyz⟩
        simp [hyz, hxz, hn2]
    · have hnn : 0 ≤ (if N2 x z then q z else 0) := by split_ifs; exact hq_nn z; exact le_rfl
      simp [hyz, hnn]
  exact ⟨y, by linarith⟩

/-- **COMPLETE 6-LINE PROOF OF SHARPENED `ONE-VEC-CH(3)` ON ALL 4-FREE DIGRAPHS:**
    For every finite 4-free digraph (`IsQFree D 4`) and every probability vector `p ∈ Δ(V)` with
    `c ≤ min_v (Aᵀ p)_v`:
    `c + (1/6) ‖p‖² ≤ 1/6 + (1/3) pᵀ E p` (hence `OneVecCH 3 D`!). -/
theorem fourFree_oneVecCH_q3_sharp {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf4 : IsQFree D 4)
    {p : V → ℝ} {c : ℝ} (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v : V, p v = 1)
    (hc : ∀ v, c ≤ inLoad D p v) :
    c + (1 / 6 : ℝ) * (∑ v : V, (p v) ^ 2) ≤ (1 / 6 : ℝ) + (1 / 3 : ℝ) * nonEdgeQuad D p := by
  classical
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf4 k hk1 (by omega)
  have hf3 : IsQFree D 3 := fun k hk1 hk3 => hf4 k hk1 (by omega)
  have hirr : ∀ u, ¬ D u u := fun u h => hf4 1 (by omega) (by omega) u ⟨u, h, rfl⟩
  have hasym : ∀ u v, D u v → ¬ D v u := fun u v h1 h2 =>
    hf4 2 (by omega) (by omega) u ⟨v, h1, ⟨u, h2, rfl⟩⟩
  have hno3 : ∀ a b c, D a b → D b c → ¬ D c a := fun a b c h1 h2 h3 =>
    hf4 3 (by omega) (by omega) a ⟨b, h1, ⟨c, h2, ⟨a, h3, rfl⟩⟩⟩
  have hno4 : ∀ a b c d, D a b → D b c → D c d → ¬ D d a := fun a b c d h1 h2 h3 h4 =>
    hf4 4 (by omega) (by omega) a ⟨b, h1, ⟨c, h2, ⟨d, h3, ⟨a, h4, rfl⟩⟩⟩⟩
  by_cases hc_pos : 0 < c
  · -- Step 1: For every `v`, `D[I_v]^rev` is 4-free with positive mass `d_v ≥ c > 0`,
    -- so `weighted_CH3_of_fourFree` yields `u ∈ I_v` with `p(I_u ∩ I_v) ≤ (1/3) d_v`,
    -- forcing `p(N^{--}(v)) ≥ c - (1/3) d_v`.
    have hrow : ∀ v : V, c - (1 / 3 : ℝ) * inLoad D p v ≤
        ∑ z : V, if strictTwoIn D v z then p z else 0 := by
      intro v
      set dv := inLoad D p v
      have hdv_pos : 0 < dv := lt_of_lt_of_le hc_pos (hc v)
      let Iv := {u : V // u ∈ inN D v}
      let H : Iv → Iv → Prop := fun a b => D b.1 a.1
      have hH4 : IsQFree H 4 := isQFree_subtype (isQFree_revAdj hf4) (fun u => u ∈ inN D v)
      let q : Iv → ℝ := fun a => dv⁻¹ * p a.1
      have hq_nn : ∀ a : Iv, 0 ≤ q a := fun a => mul_nonneg (inv_nonneg.mpr hdv_pos.le) (hp a.1)
      have hq_sum : ∑ a : Iv, q a = 1 := by
        dsimp only [q]
        rw [← Finset.mul_sum]
        have hsub_sum : (∑ a : Iv, p a.1) = dv := by
          unfold dv inLoad
          exact (Finset.sum_subtype (inN D v) (fun _ => Iff.rfl) p).symm
        rw [hsub_sum, inv_mul_cancel₀ hdv_pos.ne']
      obtain ⟨u, hu⟩ := weighted_CH3_of_fourFree hH4 hq_nn hq_sum
      have huv : D u.1 v := mem_inN.mp u.2
      have hu_int : (∑ z : V, if D z u.1 ∧ D z v then p z else 0) ≤ (1 / 3 : ℝ) * dv := by
        have hEq : outLoad H q u = dv⁻¹ * ∑ z : V, if D z u.1 ∧ D z v then p z else 0 := by
          unfold outLoad outN H q
          rw [Finset.sum_filter]
          have hpull : (∑ a : Iv, if D a.1 u.1 then dv⁻¹ * p a.1 else 0) =
              dv⁻¹ * ∑ a : Iv, if D a.1 u.1 then p a.1 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          rw [hpull]
          congr 1
          rw [← Finset.sum_subtype (inN D v) (fun _ => Iff.rfl) (fun z => if D z u.1 then p z else 0)]
          unfold inN; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => by
            by_cases h1 : D z u.1 <;> by_cases h2 : D z v <;> simp [h1, h2]
        rw [hEq, inv_mul_eq_div, div_le_iff₀ hdv_pos] at hu
        linarith
      have hsub : inLoad D p u.1 ≤
          (∑ z : V, if D z u.1 ∧ D z v then p z else 0) +
          ∑ z : V, if strictTwoIn D v z then p z else 0 := by
        unfold inLoad inN
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hzu : D z u.1
        · by_cases hzv : D z v
          · have hnn : 0 ≤ (if strictTwoIn D v z then p z else 0) := by
              split_ifs; exact hp z; exact le_rfl
            simp [hzu, hzv, hnn]
          · have hne : v ≠ z := fun h => by subst h; exact hasym u.1 v huv hzu
            have hst : strictTwoIn D v z := ⟨hne, hzv, u.1, hzu, huv⟩
            simp [hzu, hzv, hst]
        · have hnn : 0 ≤ (if strictTwoIn D v z then p z else 0) := by
            split_ifs; exact hp z; exact le_rfl
          simp [hzu, hnn]
      linarith [hc u.1]
    -- Step 2: Sum against `p_v ≥ 0`
    have hsum_N2 : c - (1 / 3 : ℝ) * (∑ v : V, p v * outLoad D p v) ≤
        ∑ v : V, p v * ∑ z : V, if strictTwoIn D v z then p z else 0 := by
      have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hrow v) (hp v)
      have hL : (∑ v : V, p v * (c - (1 / 3 : ℝ) * inLoad D p v)) =
          c - (1 / 3 : ℝ) * ∑ v : V, p v * outLoad D p v := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        have h2 : (∑ v : V, p v * ((1 / 3 : ℝ) * inLoad D p v)) =
            (1 / 3 : ℝ) * ∑ v : V, p v * inLoad D p v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [h2, sum_mul_inLoad_eq_outLoad]
      linarith
    -- Step 3: By 4-freeness, `strictTwoIn D v z` and `strictTwoIn D z v` are disjoint subsets of `E`!
    have h2N2_le_E : 2 * (∑ v : V, p v * ∑ z : V, if strictTwoIn D v z then p z else 0) ≤
        nonEdgeQuad D p := by
      have hL : (∑ v : V, p v * ∑ z : V, if strictTwoIn D v z then p z else 0) =
          ∑ v : V, ∑ z : V, if strictTwoIn D v z then p v * p z else 0 := by
        refine Finset.sum_congr rfl fun v _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have hR : (∑ v : V, ∑ z : V, if strictTwoIn D v z then p v * p z else 0) =
          ∑ v : V, ∑ z : V, if strictTwoIn D z v then p v * p z else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by
          split_ifs <;> ring
      rw [two_mul, hL]
      conv_lhs => arg 2; rw [hR]
      unfold nonEdgeQuad
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
      have hpp : 0 ≤ p v * p z := mul_nonneg (hp v) (hp z)
      by_cases h1 : strictTwoIn D v z
      · have ⟨hne, hnzv, u1, hzu1, hu1v⟩ := h1
        have hnvz : ¬ D v z := fun hvz => hno3 v z u1 hvz hzu1 hu1v
        have h2 : ¬ strictTwoIn D z v := by
          rintro ⟨_, _, u2, hvu2, hu2z⟩
          exact hno4 v u2 z u1 hvu2 hu2z hzu1 hu1v
        simp [hne, hnvz, hnzv, h1, h2]
      · by_cases h2 : strictTwoIn D z v
        · have ⟨hne, hnvz, u2, hvu2, hu2z⟩ := h2
          have hnzv : ¬ D z v := fun hzv => hno3 z v u2 hzv hvu2 hu2z
          simp [hne.symm, hnvz, hnzv, h1, h2]
        · by_cases hne : v ≠ z ∧ ¬ D v z ∧ ¬ D z v
          · simp [hne, h1, h2, hpp]
          · simp [hne, h1, h2]
    -- Step 4: Substitute `2 pᵀ A p = 1 - ‖p‖² - pᵀ E p`!
    have hpart := oriented_quad_partition hf2 p
    rw [hsum, one_pow] at hpart
    linarith
  · -- `c ≤ 0`: `∑ p_v² ≤ (∑ p_v)² = 1` gives `(1/6)‖p‖² ≤ 1/6 ≤ 1/6 + (1/3) pᵀ E p`!
    push Not at hc_pos
    have hsq_le : (∑ v : V, (p v) ^ 2) ≤ 1 := by
      have hpart := oriented_quad_partition hf2 p
      rw [hsum, one_pow] at hpart
      have harc : 0 ≤ ∑ u : V, p u * outLoad D p u :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hp u) (Finset.sum_nonneg fun v _ => hp v)
      have hne := nonEdgeQuad_nonneg D hp
      linarith
    have hne := nonEdgeQuad_nonneg D hp
    linarith

/-- **Unconditional `ONE-VEC-CH(3)` on Every Finite 4-Free Digraph (`IsQFree D 4`):** -/
theorem oneVecCH_q3_of_fourFree {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf4 : IsQFree D 4) :
    OneVecCH 3 D := by
  intro p c hp hsum hc
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf4 k hk1 (by omega)
  have hsharp := fourFree_oneVecCH_q3_sharp hf4 hp hsum hc
  have hpart := oriented_quad_partition hf2 p
  rw [hsum, one_pow] at hpart
  have hne := nonEdgeQuad_nonneg D hp
  have hsq_nn : 0 ≤ ∑ v : V, (p v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  norm_num at hsharp ⊢
  linarith

end

end LeanCH.DirectCapstone
