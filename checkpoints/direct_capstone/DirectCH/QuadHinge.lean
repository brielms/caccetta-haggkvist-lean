import checkpoints.direct_capstone.DirectCH.FracDomNonedge

/-! # `QUAD-HINGE(q)` — Unified All-`q` Master Functional

For any `q`-free digraph `D = (V, A)` (`q ≥ 2`), nonnegative weights `w : V → ℝ`, and threshold
`τ ≥ 0`, define the `C¹`-smooth piecewise-quadratic hinge term
`quadHingeTerm τ o w = 2 ∫₀^{w} max(0, τ - o - t) dt = max_{0 ≤ z ≤ w} (2 z (τ - o) - z²)`.

**`QuadHinge q D`** asserts (homogeneous of degree 2 in `(w, τ)`, zero division by `q(q - 2)`):
`fdnConst q * τ² ≤ nonEdgeQuad D w + fdnConst q * ∑ v, quadHingeTerm τ (inLoad D w v) (w v)`
for all `w ≥ 0` and all `0 ≤ τ ≤ ∑ v, w v`.

This single all-`q` inequality simultaneously unifies and strengthens:
1. **`FRAC-DOM-NONEDGE(q)`** (at `τ = 1` when `inLoad D x ≥ 1`) ⇒ **`ONE-VEC-CH(q)`** ⇒ **Full Literal `CH(q)`** in 2 lines.
2. **`HINGE-CH(q)`** (at `τ = (∑ w) / q`): `(q - 1)² E[(W - q i)_+] ≥ E[(q i - W)_+]`.
3. **Pure Finite Cut Duality** (zero `T_∞` blowups): `∃ z ∈ [0, w]` of prescribed mass `∑ z = τ`
   with `2 * C_q * zᵀ Aᵀ (w - z) ≤ C_q * zᵀ E z + wᵀ E w`.
4. **Exact All-`q` Structural Closures:**
   - **Modular substitution (`H → T_∞`)** (`quadHinge_subst`) ⇒ minimal counterexample is **prime**.
   - **Arbitrary one-way cut** (`quadHinge_oneWayCut`) ⇒ **strongly connected**.
   - **Edge monotonicity** (`quadHinge_mono`) ⇒ **maximal `q`-free**.
   - **Support monotonicity** (`quadHinge_support_mono`) ⇒ **strictly positive `w > 0`**.
   - **All-`q` acyclic closure** (`quadHinge_of_acyclic`) and **$q = 2$ closure** (`quadHinge_q2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 1: `quadHingeTerm` & Exact Variational / Additive Identities -/

/-- Exact `C¹` piecewise-quadratic hinge integral
    `2 ∫₀^w max(0, τ - o - t) dt = max_{0 ≤ z ≤ w} (2 z (τ - o) - z²)`. -/
def quadHingeTerm (τ o w : ℝ) : ℝ :=
  if τ ≤ o then 0
  else if τ ≤ o + w then (τ - o) ^ 2
  else 2 * w * (τ - o) - w ^ 2

/-- **`QUAD-HINGE(q)`** property on a digraph `D` (degree-2 homogeneous, all `q ≥ 2`):
    `q(q - 2) * τ² ≤ wᵀ E w + q(q - 2) * ∑ v, quadHingeTerm τ (inLoad D w v) (w v)`
    for all `w ≥ 0` and all `0 ≤ τ ≤ ∑ v, w v`. -/
def QuadHinge {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (w : V → ℝ) (τ : ℝ), (∀ v, 0 ≤ w v) → 0 ≤ τ → τ ≤ ∑ v : V, w v →
    fdnConst q * τ ^ 2 ≤
      nonEdgeQuad D w + fdnConst q * ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)

lemma quadHingeTerm_nonneg {τ o w : ℝ} (hw : 0 ≤ w) : 0 ≤ quadHingeTerm τ o w := by
  unfold quadHingeTerm
  split_ifs with h1 h2
  · exact le_rfl
  · exact sq_nonneg _
  · push Not at h1 h2
    nlinarith

lemma quadHingeTerm_zero_w (τ o : ℝ) : quadHingeTerm τ o 0 = 0 := by
  unfold quadHingeTerm
  split_ifs with h1 h2
  · rfl
  · have : τ = o := by linarith
    simp [this]
  · ring

lemma quadHingeTerm_shift (τ a o w : ℝ) :
    quadHingeTerm τ (a + o) w = quadHingeTerm (τ - a) o w := by
  have h1 : (τ ≤ a + o) ↔ (τ - a ≤ o) := by constructor <;> intro h <;> linarith
  have h2 : (τ ≤ a + o + w) ↔ (τ - a ≤ o + w) := by constructor <;> intro h <;> linarith
  unfold quadHingeTerm
  simp only [h1, h2]
  split_ifs
  · rfl
  · ring
  · ring

/-- Variational upper bound: `2 z (τ - o) - z² ≤ quadHingeTerm τ o w` for all `0 ≤ z ≤ w`. -/
lemma cut_le_quadHingeTerm {τ o w z : ℝ} (hz0 : 0 ≤ z) (hzw : z ≤ w) :
    2 * z * (τ - o) - z ^ 2 ≤ quadHingeTerm τ o w := by
  unfold quadHingeTerm
  split_ifs with h1 h2
  · nlinarith
  · nlinarith [sq_nonneg ((τ - o) - z)]
  · push Not at h1 h2
    nlinarith

/-- Explicit variational attainment: `z* = min w (max 0 (τ - o))` attains `quadHingeTerm τ o w`. -/
lemma quadHingeTerm_eq_min_max {τ o w : ℝ} (hw : 0 ≤ w) :
    2 * min w (max 0 (τ - o)) * (τ - o) - (min w (max 0 (τ - o))) ^ 2 =
      quadHingeTerm τ o w := by
  unfold quadHingeTerm
  split_ifs with h1 h2
  · have hmax : max (0 : ℝ) (τ - o) = 0 := max_eq_left (by linarith)
    rw [hmax, min_eq_right hw]; ring
  · push Not at h1
    have hmax : max (0 : ℝ) (τ - o) = τ - o := max_eq_right (by linarith)
    rw [hmax, min_eq_right (by linarith)]; ring
  · push Not at h1 h2
    have hmax : max (0 : ℝ) (τ - o) = τ - o := max_eq_right (by linarith)
    rw [hmax, min_eq_left (by linarith)]

/-- Variational attainment: `z* = min w (max 0 (τ - o))` lies in `[0, w]` and attains
    `quadHingeTerm τ o w` exactly. -/
lemma exists_cut_eq_quadHingeTerm {τ o w : ℝ} (hw : 0 ≤ w) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ w ∧ 2 * z * (τ - o) - z ^ 2 = quadHingeTerm τ o w :=
  ⟨min w (max 0 (τ - o)), le_min hw (le_max_left _ _), min_le_left _ _,
    quadHingeTerm_eq_min_max hw⟩

/-- Antitonicity in the load `o`: larger load `o₁ ≤ o₂` gives smaller `quadHingeTerm`. -/
lemma quadHingeTerm_anti_o {τ o₁ o₂ w : ℝ} (hw : 0 ≤ w) (ho : o₁ ≤ o₂) :
    quadHingeTerm τ o₂ w ≤ quadHingeTerm τ o₁ w := by
  obtain ⟨z, hz0, hzw, hzeq⟩ := exists_cut_eq_quadHingeTerm (τ := τ) (o := o₂) hw
  calc quadHingeTerm τ o₂ w
      = 2 * z * (τ - o₂) - z ^ 2 := hzeq.symm
    _ ≤ 2 * z * (τ - o₁) - z ^ 2 := by nlinarith
    _ ≤ quadHingeTerm τ o₁ w := cut_le_quadHingeTerm hz0 hzw

/-- Exact additivity of `quadHingeTerm τ 0` along intervals:
    `quadHingeTerm τ 0 a + quadHingeTerm (τ - a) 0 b = quadHingeTerm τ 0 (a + b)` for `a, b ≥ 0`. -/
lemma quadHingeTerm_zero_add {τ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    quadHingeTerm τ 0 a + quadHingeTerm (τ - a) 0 b = quadHingeTerm τ 0 (a + b) := by
  unfold quadHingeTerm
  by_cases h1 : τ ≤ 0
  · have h2 : τ - a ≤ 0 := by linarith
    simp [h1, h2]
  · by_cases h2 : τ ≤ a
    · have h3 : τ - a ≤ 0 := by linarith
      have h4 : τ ≤ a + b := by linarith
      simp [h1, h2, h3, h4]
    · by_cases h3 : τ ≤ a + b
      · have h4 : ¬ τ - a ≤ 0 := by linarith
        have h5 : τ - a ≤ b := by linarith
        simp only [zero_add, sub_zero, h1, h2, h3, h4, h5, ↓reduceIte]
        ring
      · have h4 : ¬ τ - a ≤ 0 := by linarith
        have h5 : ¬ τ - a ≤ b := by linarith
        simp only [zero_add, sub_zero, h1, h2, h3, h4, h5, ↓reduceIte]
        ring

/-- When `o + w ≤ σ`, `quadHingeTerm σ o w` equals its affine tail `2 w (σ - o) - w²`. -/
lemma quadHingeTerm_eq_tail {σ o w : ℝ} (hw : 0 ≤ w) (h : o + w ≤ σ) :
    quadHingeTerm σ o w = 2 * w * (σ - o) - w ^ 2 := by
  unfold quadHingeTerm
  split_ifs with h1 h2
  · have h0 : w = 0 := by linarith
    subst h0; ring
  · have heq : σ - o = w := by linarith
    rw [heq]; ring
  · rfl

/-- Exact scaling of `quadHingeTerm` by `c ≥ 0`. -/
lemma quadHingeTerm_scale {c τ o w : ℝ} (hc : 0 ≤ c) :
    quadHingeTerm (c * τ) (c * o) (c * w) = c ^ 2 * quadHingeTerm τ o w := by
  by_cases hc0 : c = 0
  · subst hc0; simp [quadHingeTerm]
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hle1 : (c * τ ≤ c * o) ↔ (τ ≤ o) := mul_le_mul_iff_right₀ hcpos
  have hle2 : (c * τ ≤ c * o + c * w) ↔ (τ ≤ o + w) := by
    rw [← mul_add, mul_le_mul_iff_right₀ hcpos]
  unfold quadHingeTerm
  simp only [hle1, hle2]
  split_ifs <;> ring

/-! ### Part 2: Direct Bridges to `FRAC-DOM-NONEDGE(q)`, `HINGE-CH(q)`, & Full Literal `CH` -/

/-- Unconditional `QUAD-HINGE(2)` (`fdnConst 2 = 0`). -/
theorem quadHinge_q2 {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : QuadHinge 2 D := by
  intro w τ hw _ _
  have h0 : fdnConst 2 = 0 := by unfold fdnConst; norm_num
  rw [h0, zero_mul, zero_mul, add_zero]
  exact nonEdgeQuad_nonneg D hw

/-- **2-Line Direct Bridge `QUAD-HINGE(q)` ⇒ `FRAC-DOM-NONEDGE(q)` (All `q ≥ 2`):**
    On any nonempty digraph and `x ≥ 0` with `inLoad D x v ≥ 1` everywhere, setting `τ = 1`
    kills every hinge term identically! -/
theorem fracDomNonedge_of_quadHinge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    (hQH : QuadHinge q D) :
    FracDomNonedge q D := by
  intro x hx hdom
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum_ge1 : 1 ≤ ∑ v : V, x v := by
    calc (1 : ℝ) ≤ inLoad D x v₀ := hdom v₀
      _ ≤ ∑ v : V, x v := by
          unfold inLoad inN
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => hx _)
  have h := hQH x 1 hx (by norm_num) hsum_ge1
  have hzero : (∑ v : V, quadHingeTerm 1 (inLoad D x v) (x v)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    unfold quadHingeTerm
    simp [hdom v]
  rw [one_pow, mul_one, hzero, mul_zero, add_zero] at h
  exact h

/-- **1-Line Direct Bridge `QUAD-HINGE(q)` ⇒ Full Strict Literal `CH` (All `q ≥ 2`):** -/
theorem literal_CH_of_quadHinge
    (hQH : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → QuadHinge q D) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_fracDomNonedge fun q m hq hm D _ hf =>
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    fracDomNonedge_of_quadHinge (hQH q m hq hm D hf)

/-- **`QUAD-HINGE(q)` at `τ = W / q` ⇒ `HINGE-CH(q)` (All `q ≥ 2`):**
    `(q - 2) * W² / q ≤ wᵀ E w + q(q - 2) * ∑ v, quadHingeTerm (W / q) (inLoad D w v) (w v)`.
    Using `2 * ∑ w_v * i_v + ∑ w_v² + wᵀ E w = W²`, this is exact `(q - 1)² E[(W - q i)_+] ≥ E[(q i - W)_+]`. -/
theorem hingeCH_of_quadHinge {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (hQH : QuadHinge q D) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ((q : ℝ) - 2) / (q : ℝ) * (∑ v : V, w v) ^ 2 ≤
      nonEdgeQuad D w +
        fdnConst q * ∑ v : V, quadHingeTerm ((∑ u : V, w u) / (q : ℝ)) (inLoad D w v) (w v) := by
  set W := ∑ v : V, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hw v
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have htau_nn : 0 ≤ W / (q : ℝ) := div_nonneg hW_nn hq_pos.le
  have htau_le : W / (q : ℝ) ≤ W := by
    rw [div_le_iff₀ hq_pos]; nlinarith
  have h := hQH w (W / (q : ℝ)) hw htau_nn htau_le
  have hident : fdnConst q * (W / (q : ℝ)) ^ 2 = ((q : ℝ) - 2) / (q : ℝ) * W ^ 2 := by
    unfold fdnConst; field_simp
  linarith

/-! ### Part 3: Pure Finite Cut Duality (Zero `T_∞` Blowups!) -/

/-- **Pure Finite Cut Criterion (`quadHinge_of_cut`, All `q ≥ 2`):**
    If for every `w ≥ 0` and every target mass `τ ∈ [0, ∑ w]`, there exists a sub-weight
    `0 ≤ z ≤ w` of total mass `∑ z = τ` such that
    `2 * C_q * zᵀ Aᵀ (w - z) ≤ C_q * zᵀ E z + wᵀ E w`,
    then `QuadHinge q D` holds! -/
theorem quadHinge_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (hcut : ∀ (w : V → ℝ) (τ : ℝ), (∀ v, 0 ≤ w v) → 0 ≤ τ → τ ≤ ∑ v : V, w v →
      ∃ z : V → ℝ, (∀ v, 0 ≤ z v) ∧ (∀ v, z v ≤ w v) ∧ (∑ v : V, z v = τ) ∧
        2 * fdnConst q * (∑ v : V, z v * inLoad D (fun u => w u - z u) v) ≤
          fdnConst q * nonEdgeQuad D z + nonEdgeQuad D w) :
    QuadHinge q D := by
  intro w τ hw htau0 htauW
  obtain ⟨z, hz0, hzw, hzsum, hcut_ineq⟩ := hcut w τ hw htau0 htauW
  have hC_nn : 0 ≤ fdnConst q := fdnConst_nonneg hq
  -- Sum `cut_le_quadHingeTerm` over all `v`
  have hsum_le : (∑ v : V, (2 * z v * (τ - inLoad D w v) - (z v) ^ 2)) ≤
      ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) :=
    Finset.sum_le_sum fun v _ => cut_le_quadHingeTerm (hz0 v) (hzw v)
  -- Split `inLoad D w v = inLoad D z v + inLoad D (w - z) v`
  have hin_split : ∀ v : V, inLoad D w v = inLoad D z v + inLoad D (fun u => w u - z u) v := by
    intro v; unfold inLoad
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  -- Evaluate the LHS via `oriented_quad_partition hf2 z`
  have hpart := oriented_quad_partition hf2 z
  rw [hzsum] at hpart
  have hio := sum_mul_inLoad_eq_outLoad D z
  have hlhs_eq : (∑ v : V, (2 * z v * (τ - inLoad D w v) - (z v) ^ 2)) =
      τ ^ 2 + nonEdgeQuad D z - 2 * (∑ v : V, z v * inLoad D (fun u => w u - z u) v) := by
    have h1 : (∑ v : V, (2 * z v * (τ - inLoad D w v) - (z v) ^ 2)) =
        2 * τ * (∑ v : V, z v) - 2 * (∑ v : V, z v * inLoad D z v) -
        2 * (∑ v : V, z v * inLoad D (fun u => w u - z u) v) - ∑ v : V, (z v) ^ 2 := by
      simp_rw [hin_split]
      have hexp : ∀ v : V, 2 * z v * (τ - (inLoad D z v + inLoad D (fun u => w u - z u) v)) - (z v) ^ 2 =
          (2 * τ * z v - 2 * (z v * inLoad D z v)) - 2 * (z v * inLoad D (fun u => w u - z u) v) - (z v) ^ 2 := by
        intro v; ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hzsum, hio]
    linarith
  rw [hlhs_eq] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hC_nn
  linarith

/-! ### Part 4: Exact All-`q` Structural Closures (Prime, Strongly Connected, Maximal, Acyclic) -/

/-- Key block-replacement inequality on ANY 2-free digraph `H` satisfying `QuadHinge q H`:
    for **every** `σ : ℝ` (all three regimes `σ ≤ 0`, `0 < σ ≤ W`, `W < σ`),
    `C_q * quadHingeTerm σ 0 W ≤ nonEdgeQuad H w + C_q * ∑ a, quadHingeTerm σ (inLoad H w a) (w a)`. -/
theorem quadHinge_block_bound {U : Type*} [Fintype U] [DecidableEq U]
    {q : ℕ} (hq : 2 ≤ q) {H : U → U → Prop} [DecidableRel H] (hfH : IsQFree H 2)
    (hH : QuadHinge q H) {w : U → ℝ} (hw : ∀ a, 0 ≤ w a) (σ : ℝ) :
    fdnConst q * quadHingeTerm σ 0 (∑ a : U, w a) ≤
      nonEdgeQuad H w + fdnConst q * ∑ a : U, quadHingeTerm σ (inLoad H w a) (w a) := by
  set W := ∑ a : U, w a
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ => hw a
  have hC_nn : 0 ≤ fdnConst q := fdnConst_nonneg hq
  have hne_nn : 0 ≤ nonEdgeQuad H w := nonEdgeQuad_nonneg H hw
  by_cases h1 : σ ≤ 0
  · have hz : quadHingeTerm σ 0 W = 0 := by unfold quadHingeTerm; simp [h1]
    rw [hz, mul_zero]
    exact add_nonneg hne_nn (mul_nonneg hC_nn (Finset.sum_nonneg fun a _ => quadHingeTerm_nonneg (hw a)))
  · push Not at h1
    by_cases h2 : σ ≤ W
    · have hsq : quadHingeTerm σ 0 W = σ ^ 2 := by
        unfold quadHingeTerm
        have hnot : ¬ σ ≤ 0 := by linarith
        have hle : σ ≤ W := by linarith
        simp [hnot, hle]
      rw [hsq]
      exact hH w σ hw h1.le h2
    · push Not at h2
      -- Large-`σ` regime (`σ > W`): every vertex is in the affine tail!
      have hirr : ∀ a : U, ¬ H a a := fun a h => hfH 1 (by omega) (by omega) a ⟨a, h, rfl⟩
      have htail_each : ∀ a : U,
          quadHingeTerm σ (inLoad H w a) (w a) = 2 * w a * (σ - inLoad H w a) - (w a) ^ 2 := by
        intro a
        have hleW : inLoad H w a + w a ≤ W := by
          have hmem : a ∉ inN H a := by simp [mem_inN, hirr a]
          have hsub : insert a (inN H a) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)
          rw [Finset.sum_insert hmem] at hsum
          unfold inLoad; linarith
        exact quadHingeTerm_eq_tail (hw a) (by linarith)
      have hsum_eq : (∑ a : U, quadHingeTerm σ (inLoad H w a) (w a)) =
          quadHingeTerm σ 0 W + nonEdgeQuad H w := by
        simp_rw [htail_each]
        have hpart := oriented_quad_partition hfH w
        have hio := sum_mul_inLoad_eq_outLoad H w w
        have hL : (∑ a : U, (2 * w a * (σ - inLoad H w a) - (w a) ^ 2)) =
            2 * σ * W - 2 * (∑ a : U, w a * inLoad H w a) - ∑ a : U, (w a) ^ 2 := by
          have hexp : ∀ a : U, 2 * w a * (σ - inLoad H w a) - (w a) ^ 2 =
              (2 * σ * w a - 2 * (w a * inLoad H w a)) - (w a) ^ 2 := by intro a; ring
          simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        have hT : quadHingeTerm σ 0 W = 2 * W * σ - W ^ 2 := by
          unfold quadHingeTerm
          have hnot1 : ¬ σ ≤ 0 := by linarith
          have hnot2 : ¬ σ ≤ 0 + W := by linarith
          simp only [hnot1, hnot2, ↓reduceIte, sub_zero]
        rw [hL, hT, hio]
        linarith
      rw [hsum_eq]
      nlinarith

/-- **1-Line Edge Monotonicity:** adding arcs only decreases the RHS of `QuadHinge`. -/
theorem quadHinge_mono {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D₁ D₂ : V → V → Prop} [DecidableRel D₁] [DecidableRel D₂]
    (hle : ∀ u v, D₁ u v → D₂ u v) (h2 : QuadHinge q D₂) :
    QuadHinge q D₁ := by
  intro w τ hw htau0 htauW
  refine le_trans (h2 w τ hw htau0 htauW) ?_
  have hne : nonEdgeQuad D₂ w ≤ nonEdgeQuad D₁ w := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with ha hb hb
    · exact le_rfl
    · exfalso; exact hb ⟨ha.1, fun h => ha.2.1 (hle u v h), fun h => ha.2.2 (hle v u h)⟩
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  have hhinge : (∑ v : V, quadHingeTerm τ (inLoad D₂ w v) (w v)) ≤
      ∑ v : V, quadHingeTerm τ (inLoad D₁ w v) (w v) := by
    refine Finset.sum_le_sum fun v _ => quadHingeTerm_anti_o (hw v) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hw u)
    intro u hu; exact mem_inN.mpr (hle u v (mem_inN.mp hu))
  exact add_le_add hne (mul_le_mul_of_nonneg_left hhinge (fdnConst_nonneg hq))

/-- **Support Monotonicity:** deleting a zero-weight vertex `w z = 0` preserves the `QuadHinge` inequality. -/
theorem quadHinge_support_mono {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    (z : V) (hsub : QuadHinge q (fun a b : {v : V // v ≠ z} => D a.1 b.1))
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hz : w z = 0) {τ : ℝ}
    (htau0 : 0 ≤ τ) (htauW : τ ≤ ∑ v : V, w v) :
    fdnConst q * τ ^ 2 ≤
      nonEdgeQuad D w + fdnConst q * ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) := by
  have hsum_erase : ∀ (f : V → ℝ), f z = 0 → (∑ a : {v : V // v ≠ z}, f a.1) = ∑ v : V, f v := by
    intro f hfz
    rw [← Finset.sum_subtype (Finset.univ.erase z) (fun v => by simp [Finset.mem_erase]) f]
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ z), hfz, zero_add]
  have hW_eq : (∑ a : {v : V // v ≠ z}, w a.1) = ∑ v : V, w v := hsum_erase w hz
  have hbase := hsub (fun a => w a.1) τ (fun a => hw a.1) htau0 (by linarith)
  have hne : nonEdgeQuad (fun a b : {v : V // v ≠ z} => D a.1 b.1) (fun a => w a.1) = nonEdgeQuad D w := by
    unfold nonEdgeQuad
    have hinner : ∀ u : V, (∑ b : {v : V // v ≠ z},
          if u ≠ b.1 ∧ ¬ D u b.1 ∧ ¬ D b.1 u then w u * w b.1 else 0) =
        ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then w u * w v else 0 := by
      intro u
      exact hsum_erase (fun v => if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then w u * w v else 0)
        (by simp [hz])
    have h1 : (∑ a : {v : V // v ≠ z}, ∑ b : {v : V // v ≠ z},
          if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then w a.1 * w b.1 else 0) =
        ∑ a : {v : V // v ≠ z}, ∑ v : V,
          if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then w a.1 * w v else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hinner a.1]
      refine Finset.sum_congr rfl fun b _ => by simp [Subtype.ext_iff]
    rw [h1]
    exact hsum_erase (fun u => ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then w u * w v else 0)
      (by simp [hz])
  have hin : ∀ a : {v : V // v ≠ z},
      inLoad (fun c d : {v : V // v ≠ z} => D c.1 d.1) (fun c => w c.1) a = inLoad D w a.1 := by
    intro a; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter]
    exact hsum_erase (fun u => if D u a.1 then w u else 0) (by simp [hz])
  have hhinge : (∑ a : {v : V // v ≠ z},
        quadHingeTerm τ (inLoad (fun c d : {v : V // v ≠ z} => D c.1 d.1) (fun c => w c.1) a) (w a.1)) =
      ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) := by
    simp_rw [hin]
    exact hsum_erase (fun v => quadHingeTerm τ (inLoad D w v) (w v))
      (by rw [hz, quadHingeTerm_zero_w])
  rw [hne, hhinge] at hbase
  exact hbase

/-- **EXACT All-`q` Modular Substitution Closure (`quadHinge_subst` ⇒ PRIME Minimal Counterexample!):**
    If `QuadHinge q D₀` and `QuadHinge q H` hold on 2-free digraphs `D₀, H`, then
    `QuadHinge q (substAdj D₀ x₀ H)` holds automatically! -/
theorem quadHinge_subst {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype U] [DecidableEq U]
    {q : ℕ} (hq : 2 ≤ q)
    {D₀ : V₀ → V₀ → Prop} [DecidableRel D₀] (hf₀ : IsQFree D₀ 2)
    (x₀ : V₀) {H : U → U → Prop} [DecidableRel H] (hfH : IsQFree H 2)
    (hD₀ : QuadHinge q D₀) (hH : QuadHinge q H) :
    QuadHinge q (substAdj D₀ x₀ H) := by
  intro w τ hw htau0 htauW
  let D := substAdj D₀ x₀ H
  let W₀ : V₀ → ℝ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  have hW₀_nn : ∀ v : V₀, 0 ≤ W₀ v := by
    intro v; unfold W₀ substWeight; split_ifs
    · exact Finset.sum_nonneg fun a _ => hw (Sum.inr a)
    · exact hw _
  have hwH_nn : ∀ a : U, 0 ≤ wH a := fun a => hw (Sum.inr a)
  have hirr₀ : ¬ D₀ x₀ x₀ := fun h => hf₀ 1 (by omega) (by omega) x₀ ⟨x₀, h, rfl⟩
  have hsplitV₀ : ∀ (f : V₀ → ℝ), (∑ v : V₀, f v) = f x₀ + ∑ u : {v : V₀ // v ≠ x₀}, f u.1 := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.erase x₀) (fun v => by simp [Finset.mem_erase]) f]
    exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)).symm
  -- Total weight is preserved
  have hsum_eq : (∑ v : V₀, W₀ v) = ∑ z : {v : V₀ // v ≠ x₀} ⊕ U, w z := by
    rw [hsplitV₀, Fintype.sum_sum_type, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by unfold W₀ substWeight; simp [u.2]
    · unfold W₀ substWeight; simp
  -- Exact non-edge quadratic decomposition `wᵀ E_D w = W₀ᵀ E_{D₀} W₀ + wHᵀ E_H wH`
  have hne_eq : nonEdgeQuad D w = nonEdgeQuad D₀ W₀ + nonEdgeQuad H wH := by
    unfold nonEdgeQuad
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hLL : (∑ u : {v : V₀ // v ≠ x₀}, ∑ v : {v : V₀ // v ≠ x₀},
          if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧
            ¬ D (Sum.inl u) (Sum.inl v) ∧ ¬ D (Sum.inl v) (Sum.inl u)
          then w (Sum.inl u) * w (Sum.inl v) else 0) =
        ∑ u : {v : V₀ // v ≠ x₀}, ∑ v : {v : V₀ // v ≠ x₀},
          if u.1 ≠ v.1 ∧ ¬ D₀ u.1 v.1 ∧ ¬ D₀ v.1 u.1 then W₀ u.1 * W₀ v.1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hu : W₀ u.1 = w (Sum.inl u) := by unfold W₀ substWeight; simp [u.2]
      have hv : W₀ v.1 = w (Sum.inl v) := by unfold W₀ substWeight; simp [v.2]
      simp [D, substAdj, hu, hv, Subtype.ext_iff]
    have hLR : (∑ u : {v : V₀ // v ≠ x₀}, ∑ b : U,
          if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ∧
            ¬ D (Sum.inl u) (Sum.inr b) ∧ ¬ D (Sum.inr b) (Sum.inl u)
          then w (Sum.inl u) * w (Sum.inr b) else 0) =
        ∑ u : {v : V₀ // v ≠ x₀},
          if u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1 then W₀ u.1 * W₀ x₀ else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : W₀ u.1 = w (Sum.inl u) := by unfold W₀ substWeight; simp [u.2]
      have hx₀ : W₀ x₀ = ∑ b : U, w (Sum.inr b) := by unfold W₀ substWeight; simp
      by_cases hcond : ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1
      · simp [D, substAdj, u.2, hcond, hu, hx₀, Finset.mul_sum]
      · simp [D, substAdj, u.2, hcond]
    have hRL : (∑ a : U, ∑ v : {v : V₀ // v ≠ x₀},
          if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧
            ¬ D (Sum.inr a) (Sum.inl v) ∧ ¬ D (Sum.inl v) (Sum.inr a)
          then w (Sum.inr a) * w (Sum.inl v) else 0) =
        ∑ v : {v : V₀ // v ≠ x₀},
          if x₀ ≠ v.1 ∧ ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀ then W₀ x₀ * W₀ v.1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : W₀ v.1 = w (Sum.inl v) := by unfold W₀ substWeight; simp [v.2]
      have hx₀ : W₀ x₀ = ∑ a : U, w (Sum.inr a) := by unfold W₀ substWeight; simp
      by_cases hcond : ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀
      · simp [D, substAdj, v.2.symm, hcond, hv, hx₀, Finset.sum_mul]
      · simp [D, substAdj, v.2.symm, hcond]
    have hRR : (∑ a : U, ∑ b : U,
          if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ∧
            ¬ D (Sum.inr a) (Sum.inr b) ∧ ¬ D (Sum.inr b) (Sum.inr a)
          then w (Sum.inr a) * w (Sum.inr b) else 0) =
        ∑ a : U, ∑ b : U, if a ≠ b ∧ ¬ H a b ∧ ¬ H b a then wH a * wH b else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [D, substAdj, wH]
    have hD₀_split : (∑ u : V₀, ∑ v : V₀, if u ≠ v ∧ ¬ D₀ u v ∧ ¬ D₀ v u then W₀ u * W₀ v else 0) =
        (∑ v : {v : V₀ // v ≠ x₀}, if x₀ ≠ v.1 ∧ ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀ then W₀ x₀ * W₀ v.1 else 0) +
        (∑ u : {v : V₀ // v ≠ x₀}, if u.1 ≠ x₀ ∧ ¬ D₀ u.1 x₀ ∧ ¬ D₀ x₀ u.1 then W₀ u.1 * W₀ x₀ else 0) +
        (∑ u : {v : V₀ // v ≠ x₀}, ∑ v : {v : V₀ // v ≠ x₀},
          if u.1 ≠ v.1 ∧ ¬ D₀ u.1 v.1 ∧ ¬ D₀ v.1 u.1 then W₀ u.1 * W₀ v.1 else 0) := by
      rw [hsplitV₀]
      have hrow0 : (∑ v : V₀, if x₀ ≠ v ∧ ¬ D₀ x₀ v ∧ ¬ D₀ v x₀ then W₀ x₀ * W₀ v else 0) =
          ∑ v : {v : V₀ // v ≠ x₀}, if x₀ ≠ v.1 ∧ ¬ D₀ x₀ v.1 ∧ ¬ D₀ v.1 x₀ then W₀ x₀ * W₀ v.1 else 0 := by
        rw [hsplitV₀]; simp
      rw [hrow0]
      simp_rw [hsplitV₀ (fun v => if _ ≠ v ∧ ¬ D₀ _ v ∧ ¬ D₀ v _ then W₀ _ * W₀ v else 0),
        Finset.sum_add_distrib]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hLL, hLR, hRL, hRR, hD₀_split]
    ring
  -- Exact in-load identities
  have hin_L : ∀ u : {v : V₀ // v ≠ x₀}, inLoad D w (Sum.inl u) = inLoad D₀ W₀ u.1 := by
    intro u; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, hsplitV₀]
    have h1 : (∑ a : U, if D (Sum.inr a) (Sum.inl u) then w (Sum.inr a) else 0) =
        if D₀ x₀ u.1 then W₀ x₀ else 0 := by
      have hx₀ : W₀ x₀ = ∑ a : U, w (Sum.inr a) := by unfold W₀ substWeight; simp
      by_cases h : D₀ x₀ u.1 <;> simp [D, substAdj, h, hx₀]
    have h2 : (∑ z : {v : V₀ // v ≠ x₀}, if D (Sum.inl z) (Sum.inl u) then w (Sum.inl z) else 0) =
        ∑ z : {v : V₀ // v ≠ x₀}, if D₀ z.1 u.1 then W₀ z.1 else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : W₀ z.1 = w (Sum.inl z) := by unfold W₀ substWeight; simp [z.2]
      simp [D, substAdj, hz]
    rw [h1, h2, add_comm]
  have hin_R : ∀ a : U, inLoad D w (Sum.inr a) = inLoad D₀ W₀ x₀ + inLoad H wH a := by
    intro a; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, hsplitV₀]
    have h0 : (if D₀ x₀ x₀ then W₀ x₀ else 0) = 0 := by simp [hirr₀]
    have h1 : (∑ z : {v : V₀ // v ≠ x₀}, if D (Sum.inl z) (Sum.inr a) then w (Sum.inl z) else 0) =
        ∑ z : {v : V₀ // v ≠ x₀}, if D₀ z.1 x₀ then W₀ z.1 else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : W₀ z.1 = w (Sum.inl z) := by unfold W₀ substWeight; simp [z.2]
      simp [D, substAdj, hz]
    have h2 : (∑ b : U, if D (Sum.inr b) (Sum.inr a) then w (Sum.inr b) else 0) =
        ∑ b : U, if H b a then wH b else 0 := by
      refine Finset.sum_congr rfl fun b _ => by simp [D, substAdj, wH]
    rw [h0, zero_add, h1, h2]
  -- Apply `quadHinge_block_bound` on `H` at `σ = τ - inLoad D₀ W₀ x₀`, and `hD₀` on `D₀`!
  have hbase := hD₀ W₀ τ hW₀_nn htau0 (by linarith [hsum_eq])
  have hblock := quadHinge_block_bound hq hfH hH hwH_nn (τ - inLoad D₀ W₀ x₀)
  have hWx₀ : (∑ a : U, wH a) = W₀ x₀ := by unfold W₀ substWeight wH; simp
  rw [hWx₀] at hblock
  have hshift_x₀ : quadHingeTerm (τ - inLoad D₀ W₀ x₀) 0 (W₀ x₀) =
      quadHingeTerm τ (inLoad D₀ W₀ x₀) (W₀ x₀) := by
    have := quadHingeTerm_shift τ (inLoad D₀ W₀ x₀) 0 (W₀ x₀)
    simpa only [add_zero] using this.symm
  rw [hshift_x₀] at hblock
  have hsum_hinge_D : (∑ z : {v : V₀ // v ≠ x₀} ⊕ U, quadHingeTerm τ (inLoad D w z) (w z)) =
      (∑ u : {v : V₀ // v ≠ x₀}, quadHingeTerm τ (inLoad D₀ W₀ u.1) (W₀ u.1)) +
      (∑ a : U, quadHingeTerm (τ - inLoad D₀ W₀ x₀) (inLoad H wH a) (wH a)) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hu : W₀ u.1 = w (Sum.inl u) := by unfold W₀ substWeight; simp [u.2]
      rw [hin_L u, hu]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hin_R a, quadHingeTerm_shift]
  have hsum_hinge_D₀ : (∑ v : V₀, quadHingeTerm τ (inLoad D₀ W₀ v) (W₀ v)) =
      quadHingeTerm τ (inLoad D₀ W₀ x₀) (W₀ x₀) +
      ∑ u : {v : V₀ // v ≠ x₀}, quadHingeTerm τ (inLoad D₀ W₀ u.1) (W₀ u.1) :=
    hsplitV₀ _
  rw [hne_eq, hsum_hinge_D]
  rw [hsum_hinge_D₀] at hbase
  linarith

/-- **EXACT All-`q` Arbitrary One-Way Cut Closure (`quadHinge_oneWayCut` ⇒ Strongly Connected!):**
    If `P : V → Prop` has no incoming arcs from `¬ P` (`∀ u v, ¬ P u → P v → ¬ D u v`), and
    `QuadHinge q` holds on BOTH `D[P]` and `D[¬ P]`, then `QuadHinge q D` holds automatically! -/
theorem quadHinge_oneWayCut {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (P : V → Prop) [DecidablePred P]
    (hcut : ∀ u v : V, ¬ P u → P v → ¬ D u v)
    (hP : QuadHinge q (fun a b : {v : V // P v} => D a.1 b.1))
    (hNP : QuadHinge q (fun a b : {v : V // ¬ P v} => D a.1 b.1)) :
    QuadHinge q D := by
  intro w τ hw htau0 htauW
  let wP : {v : V // P v} → ℝ := fun a => w a.1
  let wNP : {v : V // ¬ P v} → ℝ := fun a => w a.1
  have hwP : ∀ a, 0 ≤ wP a := fun a => hw a.1
  have hwNP : ∀ a, 0 ≤ wNP a := fun a => hw a.1
  set WP := ∑ a : {v : V // P v}, wP a
  set WNP := ∑ a : {v : V // ¬ P v}, wNP a
  have hWP_nn : 0 ≤ WP := Finset.sum_nonneg fun a _ => hwP a
  have hWNP_nn : 0 ≤ WNP := Finset.sum_nonneg fun a _ => hwNP a
  have hsplit : ∀ f : V → ℝ,
      (∑ v : V, f v) = (∑ a : {v : V // P v}, f a.1) + ∑ a : {v : V // ¬ P v}, f a.1 := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.filter P) (fun v => by simp) f,
        ← Finset.sum_subtype (Finset.univ.filter (fun v => ¬ P v)) (fun v => by simp) f,
        Finset.sum_filter_add_sum_filter_not]
  have hW_split : (∑ v : V, w v) = WP + WNP := hsplit w
  -- Non-edge superadditivity: `nonEdgeQuad D[P] wP + nonEdgeQuad D[¬P] wNP ≤ nonEdgeQuad D w`
  have hne_le : nonEdgeQuad (fun a b : {v : V // P v} => D a.1 b.1) wP +
      nonEdgeQuad (fun a b : {v : V // ¬ P v} => D a.1 b.1) wNP ≤ nonEdgeQuad D w := by
    unfold nonEdgeQuad
    rw [hsplit (fun u => ∑ v : V, if u ≠ v ∧ ¬ D u v ∧ ¬ D v u then w u * w v else 0)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun a _ => ?_
      rw [hsplit (fun v => if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then w a.1 * w v else 0)]
      have h1 : (∑ b : {v : V // P v}, if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then wP a * wP b else 0) =
          ∑ b : {v : V // P v}, if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then w a.1 * w b.1 else 0 :=
        Finset.sum_congr rfl fun b _ => by simp [wP, Subtype.ext_iff]
      rw [h1]
      have h2 : 0 ≤ ∑ b : {v : V // ¬ P v}, if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then w a.1 * w b.1 else 0 :=
        Finset.sum_nonneg fun b _ => by split_ifs; exact mul_nonneg (hw a.1) (hw b.1); exact le_rfl
      linarith
    · refine Finset.sum_le_sum fun a _ => ?_
      rw [hsplit (fun v => if a.1 ≠ v ∧ ¬ D a.1 v ∧ ¬ D v a.1 then w a.1 * w v else 0)]
      have h1 : (∑ b : {v : V // ¬ P v}, if a ≠ b ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then wNP a * wNP b else 0) =
          ∑ b : {v : V // ¬ P v}, if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then w a.1 * w b.1 else 0 :=
        Finset.sum_congr rfl fun b _ => by simp [wNP, Subtype.ext_iff]
      rw [h1]
      have h2 : 0 ≤ ∑ b : {v : V // P v}, if a.1 ≠ b.1 ∧ ¬ D a.1 b.1 ∧ ¬ D b.1 a.1 then w a.1 * w b.1 else 0 :=
        Finset.sum_nonneg fun b _ => by split_ifs; exact mul_nonneg (hw a.1) (hw b.1); exact le_rfl
      linarith
  -- In-load relations on `P` (exact equality) and `¬ P` (upper bound by `WP + inLoad D[¬P]`)
  have hin_P : ∀ a : {v : V // P v},
      inLoad D w a.1 = inLoad (fun c d : {v : V // P v} => D c.1 d.1) wP a := by
    intro a; unfold inLoad inN wP
    rw [Finset.sum_filter, Finset.sum_filter, hsplit]
    have h0 : (∑ b : {v : V // ¬ P v}, if D b.1 a.1 then w b.1 else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [hcut b.1 a.1 b.2 a.2]
    rw [h0, add_zero]
  have hin_NP : ∀ a : {v : V // ¬ P v},
      inLoad D w a.1 ≤ WP + inLoad (fun c d : {v : V // ¬ P v} => D c.1 d.1) wNP a := by
    intro a; unfold inLoad inN wNP
    rw [Finset.sum_filter, Finset.sum_filter, hsplit]
    have h1 : (∑ b : {v : V // P v}, if D b.1 a.1 then w b.1 else 0) ≤ WP := by
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw b.1
    linarith
  -- Apply `quadHinge_block_bound` to `D[P]` at `τ` and `D[¬ P]` at `τ - WP`
  have hfP : IsQFree (fun a b : {v : V // P v} => D a.1 b.1) 2 := isQFree_subtype hf2 P
  have hfNP : IsQFree (fun a b : {v : V // ¬ P v} => D a.1 b.1) 2 := isQFree_subtype hf2 (fun v => ¬ P v)
  have hbP := quadHinge_block_bound hq hfP hP hwP τ
  have hbNP := quadHinge_block_bound hq hfNP hNP hwNP (τ - WP)
  -- Compare hinge sums using `hin_P` and `hin_NP` + antitonicity
  have hhinge_le :
      (∑ a : {v : V // P v}, quadHingeTerm τ (inLoad (fun c d : {v : V // P v} => D c.1 d.1) wP a) (wP a)) +
      (∑ a : {v : V // ¬ P v}, quadHingeTerm (τ - WP) (inLoad (fun c d : {v : V // ¬ P v} => D c.1 d.1) wNP a) (wNP a)) ≤
      ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) := by
    rw [hsplit (fun v => quadHingeTerm τ (inLoad D w v) (w v))]
    refine add_le_add ?_ ?_
    · refine le_of_eq (Finset.sum_congr rfl fun a _ => by rw [hin_P a])
    · refine Finset.sum_le_sum fun a _ => ?_
      rw [← quadHingeTerm_shift τ WP _ (wNP a)]
      exact quadHingeTerm_anti_o (hwNP a) (hin_NP a)
  -- Combine via exact interval additivity `quadHingeTerm τ 0 WP + quadHingeTerm (τ - WP) 0 WNP = τ²`!
  have hadd := quadHingeTerm_zero_add (τ := τ) hWP_nn hWNP_nn
  have htau_sq : quadHingeTerm τ 0 (WP + WNP) = τ ^ 2 := by
    unfold quadHingeTerm
    by_cases h0 : τ = 0
    · subst h0; simp
    · have htpos : 0 < τ := lt_of_le_of_ne htau0 (Ne.symm h0)
      have hnot : ¬ τ ≤ 0 := by linarith
      have hle : τ ≤ WP + WNP := by linarith
      simp [hnot, hle]
  rw [htau_sq] at hadd
  have hC_nn : 0 ≤ fdnConst q := fdnConst_nonneg hq
  have hmul_hinge := mul_le_mul_of_nonneg_left hhinge_le hC_nn
  have hmul_add : fdnConst q * τ ^ 2 =
      fdnConst q * quadHingeTerm τ 0 WP + fdnConst q * quadHingeTerm (τ - WP) 0 WNP := by
    rw [← mul_add, hadd]
  have hbP' : fdnConst q * quadHingeTerm τ 0 WP ≤
      nonEdgeQuad (fun a b : {v : V // P v} => D a.1 b.1) wP +
        fdnConst q * ∑ a : {v : V // P v},
          quadHingeTerm τ (inLoad (fun c d : {v : V // P v} => D c.1 d.1) wP a) (wP a) := hbP
  have hbNP' : fdnConst q * quadHingeTerm (τ - WP) 0 WNP ≤
      nonEdgeQuad (fun a b : {v : V // ¬ P v} => D a.1 b.1) wNP +
        fdnConst q * ∑ a : {v : V // ¬ P v},
          quadHingeTerm (τ - WP) (inLoad (fun c d : {v : V // ¬ P v} => D c.1 d.1) wNP a) (wNP a) := hbNP
  linarith

/-- Singleton digraph satisfies `QuadHinge q` for every `q ≥ 2`. -/
lemma quadHinge_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2) :
    QuadHinge q D := by
  intro w τ hw htau0 htauW
  have hirr : ∀ v : V, ¬ D v v := fun v h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have huniv : (Finset.univ : Finset V) = {v₀} := by
      ext v; simp [Subsingleton.elim v v₀]
    have hW : (∑ v : V, w v) = w v₀ := by rw [huniv, Finset.sum_singleton]
    have hin : inLoad D w v₀ = 0 := by
      unfold inLoad inN
      refine Finset.sum_eq_zero fun u hu => ?_
      have heq : u = v₀ := Subsingleton.elim u v₀
      subst heq; exact absurd (mem_inN.mp hu) (hirr u)
    have hsum : (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) = τ ^ 2 := by
      rw [huniv, Finset.sum_singleton, hin]
      unfold quadHingeTerm
      by_cases h0 : τ = 0
      · subst h0; simp
      · have htpos : 0 < τ := lt_of_le_of_ne htau0 (Ne.symm h0)
        have hnot : ¬ τ ≤ 0 := by linarith
        have hle : τ ≤ w v₀ := by linarith
        simp [hnot, hle]
    rw [hsum]
    have hne_nn := nonEdgeQuad_nonneg D hw
    linarith
  · have hW : (∑ v : V, w v) = 0 := Finset.sum_eq_zero fun v _ => (hne ⟨v⟩).elim
    have h0 : τ = 0 := by linarith
    subst h0
    have hne_nn := nonEdgeQuad_nonneg D hw
    have hC_nn := fdnConst_nonneg hq
    have hhinge_nn : 0 ≤ ∑ v : V, quadHingeTerm 0 (inLoad D w v) (w v) :=
      Finset.sum_nonneg fun v _ => quadHingeTerm_nonneg (hw v)
    nlinarith

/-- **EXACT All-`q` Acyclic Closure (`quadHinge_of_acyclic`):**
    Every finite DAG (digraph admitting a topological order `ord : V → ℕ`) satisfies
    `QuadHinge q D` for EVERY `q ≥ 2`! -/
theorem quadHinge_of_acyclic {q : ℕ} (hq : 2 ≤ q) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {D : V → V → Prop} [DecidableRel D] (ord : V → ℕ),
        (∀ u v, D u v → ord u < ord v) → QuadHinge q D := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard D _ ord _
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hf2 : IsQFree D 2 := by
      intro k _ _ v _
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    exact @quadHinge_of_subsingleton V _ _ hsub q hq D _ hf2
  | succ m ih =>
    intro V _ _ hcard D _ ord hord
    have hf2 : IsQFree D 2 := by
      intro k hk1 hk2 v hcyc
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · rcases hcyc with ⟨c, hvc, hcv⟩
        subst hcv
        exact lt_irrefl (ord c) (hord c c hvc)
      · rcases hcyc with ⟨c, hvc, d, hcd, hdv⟩
        subst hdv
        exact lt_irrefl (ord d) (lt_trans (hord d c hvc) (hord c d hcd))
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
    obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ ord hne
    have hno_in : ∀ u : V, ¬ D u v₀ := fun u h =>
      not_lt_of_ge (hv₀_min u (Finset.mem_univ u)) (hord u v₀ h)
    refine quadHinge_oneWayCut hq hf2 (fun v => v = v₀) ?_ ?_ ?_
    · intro u v _ hv; subst hv; exact hno_in u
    · have hsub : Subsingleton {v : V // v = v₀} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
      exact @quadHinge_of_subsingleton {v : V // v = v₀} (Subtype.fintype fun v => v = v₀)
        _ hsub q hq _ _ (isQFree_subtype hf2 _)
    · have hcard_sub : Fintype.card {v : V // ¬ v = v₀} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      exact ih hcard_sub (fun a => ord a.1) (fun a b h => hord a.1 b.1 h)

/-! ### Part 5: Exact Symmetric KKT Pair, `(q - 1)²` Conservation Law, `BI-SEYMOUR` Master Identity,
    and End-to-End Zero-Calculus Bridge `LEVEL-BI-SEYMOUR(q)` ⇒ `QUAD-HINGE(q)` ⇒ Literal `CH` -/

/-- Critical lower cut `z_v(w, τ) = min (w v) (max 0 (τ - inLoad D w v))`. -/
def qhCut {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) : ℝ :=
  min (w v) (max 0 (τ - inLoad D w v))

/-- Complementary upper weight `u_v(w, τ) = w v - z_v(w, τ)`. -/
def qhComp {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) : ℝ :=
  w v - qhCut D w τ v

/-- Lower slack `b_v(w, τ) = max 0 (τ - inLoad D w v - w v)`. -/
def qhSlackB {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) : ℝ :=
  max 0 (τ - inLoad D w v - w v)

/-- Upper slack `c_v(w, τ) = max 0 (inLoad D w v - τ)`. -/
def qhSlackC {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) : ℝ :=
  max 0 (inLoad D w v - τ)

/-- **`LEVEL-BI-SEYMOUR(q)`** (1-vertex weighted Seymour property for the `inLoad` level-set split):
    for every `w ≥ 0` and `τ ∈ [0, ∑ w]`, some vertex `v` satisfies
    `(q - 1) (E z - (q - 2) A z)_v + (E u - (q - 2) Aᵀ u)_v + (q - 2) ((q - 1) b_v + c_v) ≥ 0`.
    (Note: the stronger `no_bc` version without `(q - 2)((q - 1) b_v + c_v)` immediately implies this!) -/
def LevelBiSeymour {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (w : V → ℝ) (τ : ℝ), (∀ v, 0 ≤ w v) → 0 ≤ τ → τ ≤ ∑ v : V, w v →
    ∃ v : V,
      0 ≤ ((q : ℝ) - 1) * (nonEdgeLoad D (qhCut D w τ) v - ((q : ℝ) - 2) * outLoad D (qhCut D w τ) v) +
          (nonEdgeLoad D (qhComp D w τ) v - ((q : ℝ) - 2) * inLoad D (qhComp D w τ) v) +
          ((q : ℝ) - 2) * (((q : ℝ) - 1) * qhSlackB D w τ v + qhSlackC D w τ v)

/-- Strong (zero-slack `no_bc`) **`LEVEL-BI-SEYMOUR(q)`**:
    `∃ v, (q - 1) (E z - (q - 2) A z)_v + (E u - (q - 2) Aᵀ u)_v ≥ 0`. -/
def LevelBiSeymourStrict {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (w : V → ℝ) (τ : ℝ), (∀ v, 0 ≤ w v) → 0 ≤ τ → τ ≤ ∑ v : V, w v →
    ∃ v : V,
      0 ≤ ((q : ℝ) - 1) * (nonEdgeLoad D (qhCut D w τ) v - ((q : ℝ) - 2) * outLoad D (qhCut D w τ) v) +
          (nonEdgeLoad D (qhComp D w τ) v - ((q : ℝ) - 2) * inLoad D (qhComp D w τ) v)

lemma levelBiSeymour_of_strict {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (h : LevelBiSeymourStrict q D) : LevelBiSeymour q D := by
  intro w τ hw h0 hW
  obtain ⟨v, hv⟩ := h w τ hw h0 hW
  refine ⟨v, ?_⟩
  have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  have hb : 0 ≤ qhSlackB D w τ v := le_max_left _ _
  have hc : 0 ≤ qhSlackC D w τ v := le_max_left _ _
  have hbc : 0 ≤ ((q : ℝ) - 2) * (((q : ℝ) - 1) * qhSlackB D w τ v + qhSlackC D w τ v) :=
    mul_nonneg hq2 (add_nonneg (mul_nonneg hq1 hb) hc)
  linarith

/-- **`BI-SEYMOUR-PACK(q)`** graph certificate: a single probability vector `r ∈ Δ_V` satisfying
    BOTH `E r ≥ (q - 2) A r` AND `E r ≥ (q - 2) Aᵀ r` (closes `dan27`, `dan27_rev`, `mixed13`,
    and all tight circulants `C_{qr+1}(1..r)` in 5 lines!). -/
def BiSeymourPack {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ r : V → ℝ, (∀ v, 0 ≤ r v) ∧ (∑ v : V, r v = 1) ∧
    (∀ v, ((q : ℝ) - 2) * outLoad D r v ≤ nonEdgeLoad D r v) ∧
    (∀ v, ((q : ℝ) - 2) * inLoad D r v ≤ nonEdgeLoad D r v)

lemma qhCut_nonneg {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (τ : ℝ) (v : V) :
    0 ≤ qhCut D w τ v :=
  le_min (hw v) (le_max_left _ _)

lemma qhCut_le {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) :
    qhCut D w τ v ≤ w v :=
  min_le_left _ _

lemma qhComp_nonneg {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) :
    0 ≤ qhComp D w τ v :=
  sub_nonneg.mpr (qhCut_le D w τ v)

lemma qhCut_add_qhComp {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) (v : V) :
    qhCut D w τ v + qhComp D w τ v = w v := by
  unfold qhComp; ring

/-- Exact complementarity identity (all `w ≥ 0`, all `τ : ℝ`):
    `inLoad D w v + qhCut D w τ v + qhSlackB D w τ v - τ = qhSlackC D w τ v`. -/
lemma qh_complementarity_eq {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (τ : ℝ) (v : V) :
    inLoad D w v + qhCut D w τ v + qhSlackB D w τ v - τ = qhSlackC D w τ v := by
  unfold qhCut qhSlackB qhSlackC
  set o := inLoad D w v
  have hwv := hw v
  by_cases h1 : τ ≤ o
  · rw [max_eq_left (by linarith : τ - o ≤ 0), min_eq_right hwv,
        max_eq_left (by linarith : τ - o - w v ≤ 0), max_eq_right (by linarith : 0 ≤ o - τ)]
    ring
  · by_cases h2 : τ ≤ o + w v
    · rw [max_eq_right (by linarith : 0 ≤ τ - o), min_eq_right (by linarith : τ - o ≤ w v),
          max_eq_left (by linarith : τ - o - w v ≤ 0), max_eq_left (by linarith : o - τ ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ τ - o), min_eq_left (by linarith : w v ≤ τ - o),
          max_eq_right (by linarith : 0 ≤ τ - o - w v), max_eq_left (by linarith : o - τ ≤ 0)]
      ring

/-- Exact universal hinge value identity (even off-KKT!):
    `quadHingeTerm τ (inLoad D w v) (w v) = (qhCut D w τ v)² + 2 * qhCut D w τ v * qhSlackB D w τ v`. -/
lemma quadHingeTerm_eq_cut_sq_add_slack {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (τ : ℝ) (v : V) :
    quadHingeTerm τ (inLoad D w v) (w v) =
      (qhCut D w τ v) ^ 2 + 2 * qhCut D w τ v * qhSlackB D w τ v := by
  unfold quadHingeTerm qhCut qhSlackB
  set o := inLoad D w v
  have hwv := hw v
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith : τ - o ≤ 0), min_eq_right hwv]; ring
  · push Not at h1
    rw [max_eq_right (by linarith : 0 ≤ τ - o), min_eq_right (by linarith : τ - o ≤ w v),
        max_eq_left (by linarith : τ - o - w v ≤ 0)]
    ring
  · push Not at h1 h2
    rw [max_eq_right (by linarith : 0 ≤ τ - o), min_eq_left (by linarith : w v ≤ τ - o),
        max_eq_right (by linarith : 0 ≤ τ - o - w v)]
    ring

/-- 2-free oriented load partition at every vertex `v`:
    `z v + outLoad D z v + inLoad D z v + nonEdgeLoad D z v = ∑ u, z u`. -/
lemma oriented_vertex_partition {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2) (z : V → ℝ) (v : V) :
    z v + outLoad D z v + inLoad D z v + nonEdgeLoad D z v = ∑ u : V, z u := by
  have hirr : ¬ D v v := fun h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hasym : ∀ u, D v u → ¬ D u v := fun u h1 h2 =>
    hf2 2 (by omega) (by omega) v ⟨u, h1, ⟨v, h2, rfl⟩⟩
  have hzv : z v = ∑ u : V, if v = u then z u else 0 := by simp
  have hout : outLoad D z v = ∑ u : V, if D v u then z u else 0 := by
    unfold outLoad outN; rw [Finset.sum_filter]
  have hin : inLoad D z v = ∑ u : V, if D u v then z u else 0 := by
    unfold inLoad inN; rw [Finset.sum_filter]
  unfold nonEdgeLoad
  rw [hzv, hout, hin]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hvu : v = u
  · subst hvu; simp [hirr]
  · by_cases h1 : D v u
    · have h2 : ¬ D u v := hasym u h1
      simp [hvu, h1, h2]
    · by_cases h2 : D u v
      · simp [hvu, h1, h2]
      · simp [hvu, h1, h2]

/-- Exact **KKT (II)** & **5-Line Pointwise `BI-SEYMOUR` Master Inequality** (pure algebra, zero calculus!):
    at any `(w, τ)` with `∑ z = τ` where KKT (I) holds as `nonEdgeLoad D w v + C * b_v - C * outLoad D z v ≤ C * V`:
    `(q - 1)(E z - (q - 2) A z)_v + (E u - (q - 2) Aᵀ u)_v + (q - 2)((q - 1) b_v + c_v) ≤ fdnConst q * V`. -/
theorem quadHinge_biSeymour_master_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {τ V_val : ℝ}
    (hsum_z : (∑ u : V, qhCut D w τ u) = τ)
    (v : V)
    (hkkt1 : nonEdgeLoad D w v + fdnConst q * qhSlackB D w τ v -
      fdnConst q * outLoad D (qhCut D w τ) v ≤ fdnConst q * V_val) :
    ((q : ℝ) - 1) * (nonEdgeLoad D (qhCut D w τ) v - ((q : ℝ) - 2) * outLoad D (qhCut D w τ) v) +
      (nonEdgeLoad D (qhComp D w τ) v - ((q : ℝ) - 2) * inLoad D (qhComp D w τ) v) +
      ((q : ℝ) - 2) * (((q : ℝ) - 1) * qhSlackB D w τ v + qhSlackC D w τ v) ≤
      fdnConst q * V_val := by
  set z := qhCut D w τ
  set u := qhComp D w τ
  have hpart_z := oriented_vertex_partition hf2 z v
  rw [hsum_z] at hpart_z
  have hcomp := qh_complementarity_eq D hw τ v
  have hne_split : nonEdgeLoad D w v = nonEdgeLoad D z v + nonEdgeLoad D u v := by
    unfold nonEdgeLoad
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hzx : z x + u x = w x := qhCut_add_qhComp D w τ x
    split_ifs <;> linarith
  have hin_split : inLoad D w v = inLoad D z v + inLoad D u v := by
    unfold inLoad
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => (qhCut_add_qhComp D w τ x).symm
  -- Exact identity: `inLoad D u v = outLoad D z v + nonEdgeLoad D z v - qhSlackB D w τ v + qhSlackC D w τ v`
  have hu_eq : inLoad D u v =
      outLoad D z v + nonEdgeLoad D z v - qhSlackB D w τ v + qhSlackC D w τ v := by
    linarith
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  -- Multiply by `q > 0` and verify exact identity `q * LHS ≤ q * (fdnConst q * V_val)`!
  have hstep : (q : ℝ) * (((q : ℝ) - 1) * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) +
      (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v) +
      ((q : ℝ) - 2) * (((q : ℝ) - 1) * qhSlackB D w τ v + qhSlackC D w τ v)) =
      (q : ℝ) * (nonEdgeLoad D w v + fdnConst q * qhSlackB D w τ v - fdnConst q * outLoad D z v) := by
    rw [hu_eq, hne_split]; unfold fdnConst; ring
  have hmul : (q : ℝ) * (nonEdgeLoad D w v + fdnConst q * qhSlackB D w τ v - fdnConst q * outLoad D z v) ≤
      (q : ℝ) * (fdnConst q * V_val) := mul_le_mul_of_nonneg_left hkkt1 hq_pos.le
  nlinarith

/-- **EXACT `(q - 1)²` Non-Edge Conservation Law (Zero Blowup, All `q ≥ 3`):**
    at any stationary pair `(w, τ)` with `∑ z = τ`, value identity
    `C * V = wᵀ E w + C * ∑ h(τ; i_v, w_v) - C * τ²`, and KKT (I) equality on `supp(z)`,
    `uᵀ E u = (q - 1)² * zᵀ E z + q(q - 2)(1 - 2 τ) * V` identically! -/
theorem quadHinge_nonEdge_conservation {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {τ V_val : ℝ}
    (hsum_z : (∑ v : V, qhCut D w τ v) = τ)
    (hval : fdnConst q * V_val = nonEdgeQuad D w +
      fdnConst q * (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) - fdnConst q * τ ^ 2)
    (hkkt1_z : ∀ v : V, qhCut D w τ v * (nonEdgeLoad D w v + fdnConst q * qhSlackB D w τ v -
      fdnConst q * outLoad D (qhCut D w τ) v) = qhCut D w τ v * (fdnConst q * V_val)) :
    nonEdgeQuad D (qhComp D w τ) =
      ((q : ℝ) - 1) ^ 2 * nonEdgeQuad D (qhCut D w τ) +
        fdnConst q * (1 - 2 * τ) * V_val := by
  set z := qhCut D w τ
  set u := qhComp D w τ
  set C := fdnConst q
  -- Expand `∑ v, quadHingeTerm = ∑ z_v² + 2 ∑ z_v b_v`
  have hhinge_sum : (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) =
      (∑ v : V, (z v) ^ 2) + 2 * ∑ v : V, z v * qhSlackB D w τ v := by
    have hpt : ∀ v, quadHingeTerm τ (inLoad D w v) (w v) =
        (z v) ^ 2 + 2 * (z v * qhSlackB D w τ v) := fun v => by
      rw [quadHingeTerm_eq_cut_sq_add_slack D hw τ v]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Sum KKT (I) dotted with `z`
  have hdot : (∑ v : V, z v * nonEdgeLoad D w v) + C * (∑ v : V, z v * qhSlackB D w τ v) -
      C * (∑ v : V, z v * outLoad D z v) = τ * (C * V_val) := by
    have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hkkt1_z v
    have hL : (∑ v : V, z v * (nonEdgeLoad D w v + C * qhSlackB D w τ v - C * outLoad D z v)) =
        (∑ v : V, z v * nonEdgeLoad D w v) + C * (∑ v : V, z v * qhSlackB D w τ v) -
        C * (∑ v : V, z v * outLoad D z v) := by
      have hexp : ∀ v, z v * (nonEdgeLoad D w v + C * qhSlackB D w τ v - C * outLoad D z v) =
          (z v * nonEdgeLoad D w v + C * (z v * qhSlackB D w τ v)) - C * (z v * outLoad D z v) := by
        intro v; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hR : (∑ v : V, z v * (C * V_val)) = τ * (C * V_val) := by
      rw [← Finset.sum_mul, hsum_z]
    linarith
  -- Bilinear expansions of `wᵀ E w` and `zᵀ E w`
  have hzw : (∑ v : V, z v * nonEdgeLoad D w v) =
      nonEdgeQuad D z + ∑ v : V, z v * nonEdgeLoad D u v := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hne : nonEdgeLoad D w v = nonEdgeLoad D z v + nonEdgeLoad D u v := by
      unfold nonEdgeLoad; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        have hzx := qhCut_add_qhComp D w τ x; split_ifs <;> linarith
    rw [hne]; ring
  have hww : nonEdgeQuad D w =
      nonEdgeQuad D z + 2 * (∑ v : V, z v * nonEdgeLoad D u v) + nonEdgeQuad D u := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad, nonEdgeQuad_eq_sum_nonEdgeLoad, nonEdgeQuad_eq_sum_nonEdgeLoad]
    have hsym := sum_mul_nonEdgeLoad_symm D u z
    have hsplit : (∑ v : V, w v * nonEdgeLoad D w v) =
        (∑ v : V, z v * nonEdgeLoad D z v) + (∑ v : V, z v * nonEdgeLoad D u v) +
        (∑ v : V, u v * nonEdgeLoad D z v) + (∑ v : V, u v * nonEdgeLoad D u v) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hzv := qhCut_add_qhComp D w τ v
      have hne : nonEdgeLoad D w v = nonEdgeLoad D z v + nonEdgeLoad D u v := by
        unfold nonEdgeLoad; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          have hzx := qhCut_add_qhComp D w τ x; split_ifs <;> linarith
      rw [← hzv, hne]; ring
    linarith
  have hpart_z := oriented_quad_partition hf2 z
  rw [hsum_z] at hpart_z
  have hC1 : (1 : ℝ) + C = ((q : ℝ) - 1) ^ 2 := by unfold C fdnConst; ring
  have hsub : nonEdgeQuad D w - 2 * (∑ v : V, z v * nonEdgeLoad D w v) =
      nonEdgeQuad D u - nonEdgeQuad D z := by linarith
  have hcz : C * (∑ v : V, (z v) ^ 2) + 2 * (C * (∑ v : V, z v * outLoad D z v)) - C * τ ^ 2 =
      -(C * nonEdgeQuad D z) := by
    have h0 : (∑ v : V, (z v) ^ 2) + 2 * (∑ v : V, z v * outLoad D z v) - τ ^ 2 =
        -nonEdgeQuad D z := by linarith [hpart_z]
    have hmul := congrArg (fun t => C * t) h0
    linarith [hmul]
  have hcv : C * V_val - 2 * (τ * (C * V_val)) = C * (1 - 2 * τ) * V_val := by ring
  have hval2 : C * V_val = nonEdgeQuad D w + C * (∑ v : V, (z v) ^ 2) +
      2 * (C * (∑ v : V, z v * qhSlackB D w τ v)) - C * τ ^ 2 := by
    rw [hval, hhinge_sum]; ring
  have h1c : (1 + C) * nonEdgeQuad D z = nonEdgeQuad D z + C * nonEdgeQuad D z := by ring
  rw [hC1] at h1c
  linarith

/-! ### Part 6: Zero-Calculus First-Order Perturbation & End-to-End Closure Bridges -/

/-- Exact 3-line zero-calculus upper bound when decreasing `o` by `δ ≥ 0`:
    `quadHingeTerm τ (o - δ) w ≤ quadHingeTerm τ o w + 2 * z* * δ + 2 * δ²`. -/
lemma quadHingeTerm_sub_o_le {τ o w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) :
    quadHingeTerm τ (o - δ) w ≤
      quadHingeTerm τ o w + 2 * min w (max 0 (τ - o)) * δ + 2 * δ ^ 2 := by
  set z0 := min w (max 0 (τ - o))
  set z1 := min w (max 0 (τ - (o - δ)))
  have hz1_0 : 0 ≤ z1 := le_min hw (le_max_left _ _)
  have hz1_w : z1 ≤ w := min_le_left _ _
  have hz1_eq : 2 * z1 * (τ - (o - δ)) - z1 ^ 2 = quadHingeTerm τ (o - δ) w :=
    quadHingeTerm_eq_min_max hw
  have hcut := cut_le_quadHingeTerm (τ := τ) (o := o) hz1_0 hz1_w
  have hlip : z1 ≤ z0 + δ := by
    unfold z1 z0
    have hmax : max (0 : ℝ) (τ - (o - δ)) ≤ max 0 (τ - o) + δ := by
      refine max_le (by linarith [le_max_left (0 : ℝ) (τ - o)]) ?_
      linarith [le_max_right (0 : ℝ) (τ - o)]
    by_cases h1 : w ≤ max 0 (τ - o)
    · rw [min_eq_left h1]; linarith [min_le_left w (max 0 (τ - (o - δ)))]
    · rw [min_eq_right (le_of_not_ge h1)]
      exact le_trans (min_le_right _ _) hmax
  nlinarith

/-- Exact 3-line zero-calculus upper bound when decreasing `w` by `0 ≤ ε ≤ w`:
    `quadHingeTerm τ o (w - ε) ≤ quadHingeTerm τ o w - 2 * max 0 (τ - o - w) * ε`. -/
lemma quadHingeTerm_sub_w_le {τ o w ε : ℝ} (hε0 : 0 ≤ ε) (hεw : ε ≤ w) :
    quadHingeTerm τ o (w - ε) ≤ quadHingeTerm τ o w - 2 * max 0 (τ - o - w) * ε := by
  by_cases h : τ ≤ o + w
  · rw [max_eq_left (by linarith : τ - o - w ≤ 0), mul_zero, zero_mul, sub_zero]
    obtain ⟨z, hz0, hzw, hzeq⟩ := exists_cut_eq_quadHingeTerm (τ := τ) (o := o) (by linarith : 0 ≤ w - ε)
    rw [← hzeq]
    exact cut_le_quadHingeTerm hz0 (by linarith)
  · push Not at h
    rw [max_eq_right (by linarith : 0 ≤ τ - o - w)]
    have h1 : quadHingeTerm τ o w = 2 * w * (τ - o) - w ^ 2 :=
      quadHingeTerm_eq_tail (by linarith) h.le
    have h2 : quadHingeTerm τ o (w - ε) = 2 * (w - ε) * (τ - o) - (w - ε) ^ 2 :=
      quadHingeTerm_eq_tail (by linarith) (by linarith)
    rw [h1, h2]
    nlinarith [sq_nonneg ε]

/-- Exact 3-line zero-calculus upper bound when shifting `τ` by `+ε` (`ε ≥ 0`). -/
lemma quadHingeTerm_add_tau_le {τ o w ε : ℝ} (hw : 0 ≤ w) (hε : 0 ≤ ε) :
    quadHingeTerm (τ + ε) o w ≤
      quadHingeTerm τ o w + 2 * min w (max 0 (τ - o)) * ε + 2 * ε ^ 2 := by
  have h1 : quadHingeTerm (τ + ε) o w = quadHingeTerm τ (o - ε) w := by
    have := quadHingeTerm_shift (τ + ε) ε (o - ε) w
    have hadd : ε + (o - ε) = o := by ring
    have hsub : τ + ε - ε = τ := by ring
    rw [hadd, hsub] at this; exact this
  rw [h1]
  exact quadHingeTerm_sub_o_le hw hε

/-- Exact 3-line zero-calculus upper bound when shifting `τ` by `-ε` (`ε ≥ 0`). -/
lemma quadHingeTerm_sub_tau_le {τ o w ε : ℝ} (hw : 0 ≤ w) (hε : 0 ≤ ε) :
    quadHingeTerm (τ - ε) o w ≤
      quadHingeTerm τ o w - 2 * min w (max 0 (τ - o)) * ε + 2 * ε ^ 2 := by
  set z0 := min w (max 0 (τ - o))
  set z1 := min w (max 0 (τ - ε - o))
  have hz1_0 : 0 ≤ z1 := le_min hw (le_max_left _ _)
  have hz1_w : z1 ≤ w := min_le_left _ _
  have hz1_eq : 2 * z1 * (τ - ε - o) - z1 ^ 2 = quadHingeTerm (τ - ε) o w :=
    quadHingeTerm_eq_min_max hw
  have hcut := cut_le_quadHingeTerm (τ := τ) (o := o) hz1_0 hz1_w
  have hlip : z0 ≤ z1 + ε := by
    unfold z0 z1
    have hmax : max (0 : ℝ) (τ - o) ≤ max 0 (τ - ε - o) + ε := by
      refine max_le (by linarith [le_max_left (0 : ℝ) (τ - ε - o)]) ?_
      linarith [le_max_right (0 : ℝ) (τ - ε - o)]
    by_cases h1 : w ≤ max 0 (τ - ε - o)
    · rw [min_eq_left h1]; linarith [min_le_left w (max 0 (τ - o))]
    · rw [min_eq_right (le_of_not_ge h1)]
      exact le_trans (min_le_right _ _) hmax
  nlinarith

/-- The scaled `QUAD-HINGE(q)` objective `F_q(D, w, τ) = wᵀ E w + C_q ∑ h - C_q τ²`. -/
def quadHingeObj {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (τ : ℝ) : ℝ :=
  nonEdgeQuad D w + fdnConst q * (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) - fdnConst q * τ ^ 2

lemma quadHingeObj_scale {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] {c : ℝ} (hc : 0 ≤ c) (w : V → ℝ) (τ : ℝ) :
    quadHingeObj q D (fun v => c * w v) (c * τ) = c ^ 2 * quadHingeObj q D w τ := by
  unfold quadHingeObj
  rw [nonEdgeQuad_scale]
  have hsum : (∑ v : V, quadHingeTerm (c * τ) (inLoad D (fun u => c * w u) v) (c * w v)) =
      c ^ 2 * ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inLoad_scale, quadHingeTerm_scale hc]
  rw [hsum]; ring

/-- **Zero-Calculus KKT Theorem for `QUAD-HINGE(q)`:**
    At any global minimizer `(w*, τ*)` of `quadHingeObj q D` over `Δ_V × [0, 1]` with strictly
    negative value `C_q * V* < 0` (`q ≥ 3`):
    1. `0 < τ* < 1` and `∑ v, qhCut D w* τ* v = τ*`,
    2. For every vertex `v` with `0 < w* v`, KKT (I) holds:
       `nonEdgeLoad D w* v + C_q * b_v - C_q * outLoad D z* v ≤ C_q * V*`. -/
theorem quadHinge_min_kkt {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 3 ≤ q) {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : V, w v = 1)
    {τ : ℝ} (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1)
    (hmin : ∀ (w' : V → ℝ) (τ' : ℝ), (∀ v, 0 ≤ w' v) → (∑ v : V, w' v = 1) →
      0 ≤ τ' → τ' ≤ 1 → quadHingeObj q D w τ ≤ quadHingeObj q D w' τ')
    (hneg : quadHingeObj q D w τ < 0) :
    (∑ v : V, qhCut D w τ v) = τ ∧
    ∀ v : V, 0 < w v →
      nonEdgeLoad D w v + fdnConst q * qhSlackB D w τ v -
        fdnConst q * outLoad D (qhCut D w τ) v ≤ quadHingeObj q D w τ := by
  set C := fdnConst q
  have hC_pos : 0 < C := by
    unfold C fdnConst
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hirr : ∀ v : V, ¬ D v v := fun v h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  -- Step 1: `0 < τ < 1` (since `τ = 0` and `τ = 1` both give `quadHingeObj ≥ 0`!)
  have ht_pos : 0 < τ := by
    by_contra hle; push Not at hle
    have h0 : τ = 0 := le_antisymm hle ht0
    subst h0
    have hobj_nn : 0 ≤ quadHingeObj q D w 0 := by
      unfold quadHingeObj
      have h1 := nonEdgeQuad_nonneg D hw
      have h2 : 0 ≤ ∑ v : V, quadHingeTerm 0 (inLoad D w v) (w v) :=
        Finset.sum_nonneg fun v _ => quadHingeTerm_nonneg (hw v)
      nlinarith
    linarith
  have ht_lt1 : τ < 1 := by
    by_contra hge; push Not at hge
    have h1 : τ = 1 := le_antisymm ht1 hge
    subst h1
    have htail : ∀ v : V, quadHingeTerm 1 (inLoad D w v) (w v) =
        2 * w v * (1 - inLoad D w v) - (w v) ^ 2 := by
      intro v
      have hleW : inLoad D w v + w v ≤ 1 := by
        have hmem : v ∉ inN D v := by simp [mem_inN, hirr v]
        have hsub : insert v (inN D v) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hw u)
        rw [Finset.sum_insert hmem, hw_sum] at hsum
        unfold inLoad; linarith
      exact quadHingeTerm_eq_tail (hw v) hleW
    have hpart := oriented_quad_partition hf2 w
    rw [hw_sum, one_pow] at hpart
    have hio := sum_mul_inLoad_eq_outLoad D w w
    have hsum_h : (∑ v : V, quadHingeTerm 1 (inLoad D w v) (w v)) = 1 + nonEdgeQuad D w := by
      simp_rw [htail]
      have hexp : ∀ v, 2 * w v * (1 - inLoad D w v) - (w v) ^ 2 =
          (2 * w v - 2 * (w v * inLoad D w v)) - (w v) ^ 2 := fun v => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
      linarith
    have hobj_nn : 0 ≤ quadHingeObj q D w 1 := by
      unfold quadHingeObj; rw [hsum_h]; nlinarith [nonEdgeQuad_nonneg D hw]
    linarith
  -- Step 2: `∑ v, qhCut D w τ v = τ` via `τ ± ε` perturbations!
  have hsum_z : (∑ v : V, qhCut D w τ v) = τ := by
    set S := ∑ v : V, qhCut D w τ v
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hge : τ ≤ S := by
      by_contra hlt; push Not at hlt
      set δ := τ - S
      have hδ_pos : 0 < δ := by linarith
      let ε := min ((1 - τ) / 2) (δ / (2 * (Fintype.card V : ℝ) + 1))
      have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ_pos (by linarith))
      have hε_t1 : τ + ε ≤ 1 := by linarith [min_le_left ((1 - τ) / 2) (δ / (2 * (Fintype.card V : ℝ) + 1))]
      have hε_bound : ε ≤ δ / (2 * (Fintype.card V : ℝ) + 1) := min_le_right _ _
      have hlb := hmin w (τ + ε) hw hw_sum (by linarith) hε_t1
      have hub : quadHingeObj q D w (τ + ε) ≤
          quadHingeObj q D w τ + C * (2 * (S - τ) * ε + (2 * (Fintype.card V : ℝ) - 1) * ε ^ 2) := by
        unfold quadHingeObj
        have hsum_le : (∑ v : V, quadHingeTerm (τ + ε) (inLoad D w v) (w v)) ≤
            (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) + 2 * S * ε + 2 * (Fintype.card V : ℝ) * ε ^ 2 := by
          have h1 : (∑ v : V, quadHingeTerm (τ + ε) (inLoad D w v) (w v)) ≤
              ∑ v : V, (quadHingeTerm τ (inLoad D w v) (w v) + 2 * qhCut D w τ v * ε + 2 * ε ^ 2) :=
            Finset.sum_le_sum fun v _ => quadHingeTerm_add_tau_le (hw v) hε_pos.le
          have h2 : (∑ v : V, (quadHingeTerm τ (inLoad D w v) (w v) + 2 * qhCut D w τ v * ε + 2 * ε ^ 2)) =
              (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) + 2 * S * ε + 2 * (Fintype.card V : ℝ) * ε ^ 2 := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have h3 : (∑ v : V, 2 * qhCut D w τ v * ε) = 2 * S * ε := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [h3]; ring
          linarith
        nlinarith
      have hbad : 2 * (S - τ) * ε + (2 * (Fintype.card V : ℝ) - 1) * ε ^ 2 < 0 := by
        have h1 : ε * (2 * (Fintype.card V : ℝ) + 1) ≤ δ :=
          (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (Fintype.card V : ℝ) + 1)).mp hε_bound
        nlinarith
      nlinarith
    have hle : S ≤ τ := by
      by_contra hgt; push Not at hgt
      set δ := S - τ
      have hδ_pos : 0 < δ := by linarith
      let ε := min (τ / 2) (δ / (2 * (Fintype.card V : ℝ) + 1))
      have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ_pos (by linarith))
      have hε_t0 : 0 ≤ τ - ε := by linarith [min_le_left (τ / 2) (δ / (2 * (Fintype.card V : ℝ) + 1))]
      have hε_bound : ε ≤ δ / (2 * (Fintype.card V : ℝ) + 1) := min_le_right _ _
      have hlb := hmin w (τ - ε) hw hw_sum hε_t0 (by linarith)
      have hub : quadHingeObj q D w (τ - ε) ≤
          quadHingeObj q D w τ + C * (2 * (τ - S) * ε + (2 * (Fintype.card V : ℝ) - 1) * ε ^ 2) := by
        unfold quadHingeObj
        have hsum_le : (∑ v : V, quadHingeTerm (τ - ε) (inLoad D w v) (w v)) ≤
            (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) - 2 * S * ε + 2 * (Fintype.card V : ℝ) * ε ^ 2 := by
          have h1 : (∑ v : V, quadHingeTerm (τ - ε) (inLoad D w v) (w v)) ≤
              ∑ v : V, (quadHingeTerm τ (inLoad D w v) (w v) - 2 * qhCut D w τ v * ε + 2 * ε ^ 2) :=
            Finset.sum_le_sum fun v _ => quadHingeTerm_sub_tau_le (hw v) hε_pos.le
          have h2 : (∑ v : V, (quadHingeTerm τ (inLoad D w v) (w v) - 2 * qhCut D w τ v * ε + 2 * ε ^ 2)) =
              (∑ v : V, quadHingeTerm τ (inLoad D w v) (w v)) - 2 * S * ε + 2 * (Fintype.card V : ℝ) * ε ^ 2 := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have h3 : (∑ v : V, 2 * qhCut D w τ v * ε) = 2 * S * ε := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [h3]; ring
          linarith
        nlinarith
      have hbad : 2 * (τ - S) * ε + (2 * (Fintype.card V : ℝ) - 1) * ε ^ 2 < 0 := by
        have h1 : ε * (2 * (Fintype.card V : ℝ) + 1) ≤ δ :=
          (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (Fintype.card V : ℝ) + 1)).mp hε_bound
        nlinarith
      nlinarith
    exact le_antisymm hle hge
  refine ⟨hsum_z, ?_⟩
  -- Step 3: KKT (I) at every `v` with `w v > 0` via `w_ε = w - ε e_v`!
  intro v hwv_pos
  by_contra hgt; push Not at hgt
  set gap := (nonEdgeLoad D w v + C * qhSlackB D w τ v - C * outLoad D (qhCut D w τ) v) - quadHingeObj q D w τ
  have hgap_pos : 0 < gap := by linarith
  set K : ℝ := 2 * C * (Fintype.card V : ℝ) + (-quadHingeObj q D w τ) + 1
  have hK_pos : 0 < K := by
    have hcard : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  let ε := min (min (w v / 2) ((1 - τ) / 2)) (gap / K)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (div_pos hgap_pos hK_pos)
  have hε_w : ε ≤ w v := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
  have hε_t : τ ≤ 1 - ε := by
    have h1 : ε ≤ (1 - τ) / 2 := le_trans (min_le_left _ _) (min_le_right (w v / 2) ((1 - τ) / 2))
    linarith
  have hε_lt1 : 0 < 1 - ε := by linarith
  have hε_gap : ε * K ≤ gap := (le_div_iff₀ hK_pos).mp (min_le_right _ _)
  let w' : V → ℝ := fun x => if x = v then w v - ε else w x
  have hw'_nn : ∀ x, 0 ≤ w' x := fun x => by
    dsimp only [w']; split_ifs with h
    · linarith
    · exact hw x
  have hw'_sum : (∑ x : V, w' x) = 1 - ε := by
    have h1 : (∑ x : V, w' x) = (∑ x : V, w x) - ∑ x : V, if x = v then ε else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        dsimp only [w']; split_ifs with h
        · subst h; ring
        · ring
    simp only [hw_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  -- Rescale `(w', τ)` by `c = (1 - ε)⁻¹` into `Δ_V × [0, 1]` to get `(1 - ε)² * obj(w, τ) ≤ obj(w', τ)`!
  have hlb : (1 - ε) ^ 2 * quadHingeObj q D w τ ≤ quadHingeObj q D w' τ := by
    let c := (1 - ε)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hε_lt1
    have hc_sum : (∑ x : V, c * w' x) = 1 := by
      rw [← Finset.mul_sum, hw'_sum]; exact inv_mul_cancel₀ hε_lt1.ne'
    have hc_t1 : c * τ ≤ 1 := by
      dsimp only [c]; rw [inv_mul_eq_div, div_le_one hε_lt1]; exact hε_t
    have hm := hmin (fun x => c * w' x) (c * τ) (fun x => mul_nonneg hc_pos.le (hw'_nn x))
      hc_sum (mul_nonneg hc_pos.le ht0) hc_t1
    rw [quadHingeObj_scale q D hc_pos.le] at hm
    have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg (1 - ε))
    have hcancel : (1 - ε) ^ 2 * (c ^ 2 * quadHingeObj q D w' τ) = quadHingeObj q D w' τ := by
      dsimp only [c]; field_simp
    linarith
  -- Compute exact `nonEdgeQuad D w' = nonEdgeQuad D w - 2 ε * nonEdgeLoad D w v`
  have hne_eq : nonEdgeQuad D w' = nonEdgeQuad D w - 2 * ε * nonEdgeLoad D w v := by
    unfold nonEdgeQuad nonEdgeLoad
    have hdiff : ∀ x y : V,
        (if x ≠ y ∧ ¬ D x y ∧ ¬ D y x then w' x * w' y else 0) =
        (if x ≠ y ∧ ¬ D x y ∧ ¬ D y x then w x * w y else 0) -
        (if x = v ∧ v ≠ y ∧ ¬ D v y ∧ ¬ D y v then ε * w y else 0) -
        (if y = v ∧ v ≠ x ∧ ¬ D v x ∧ ¬ D x v then ε * w x else 0) := by
      intro x y
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · subst hxv hyv; simp
      · subst hxv; dsimp only [w']; simp only [↓reduceIte, hyv]
        by_cases hc : ¬ D x y ∧ ¬ D y x
        · simp [Ne.symm hyv, hc]; ring
        · simp [Ne.symm hyv, hc]
      · subst hyv; dsimp only [w']; simp only [↓reduceIte, hxv]
        have hne : x ≠ y := hxv
        have hne' : y ≠ x := Ne.symm hxv
        by_cases hc : ¬ D x y ∧ ¬ D y x
        · simp [hne, hne', hc]; ring
        · have hc' : ¬ (¬ D y x ∧ ¬ D x y) := fun h => hc ⟨h.2, h.1⟩
          simp [hne, hne', hc, hc']
      · dsimp only [w']; simp [hxv, hyv]
    simp_rw [hdiff, Finset.sum_sub_distrib]
    have h1 : (∑ x : V, ∑ y : V, if x = v ∧ v ≠ y ∧ ¬ D v y ∧ ¬ D y v then ε * w y else 0) =
        ε * ∑ y : V, if v ≠ y ∧ ¬ D v y ∧ ¬ D y v then w y else 0 := by
      rw [Finset.mul_sum]
      have hcollapse : ∀ x : V,
          (∑ y : V, if x = v ∧ v ≠ y ∧ ¬ D v y ∧ ¬ D y v then ε * w y else 0) =
          if x = v then ∑ y : V, if v ≠ y ∧ ¬ D v y ∧ ¬ D y v then ε * w y else 0 else 0 := by
        intro x; by_cases hxv : x = v <;> simp [hxv]
      simp_rw [hcollapse]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have h2 : (∑ x : V, ∑ y : V, if y = v ∧ v ≠ x ∧ ¬ D v x ∧ ¬ D x v then ε * w x else 0) =
        ε * ∑ x : V, if v ≠ x ∧ ¬ D v x ∧ ¬ D x v then w x else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hcollapse : ∀ y : V,
          (∑ x : V, if y = v ∧ v ≠ x ∧ ¬ D v x ∧ ¬ D x v then ε * w x else 0) =
          if y = v then ∑ x : V, if v ≠ x ∧ ¬ D v x ∧ ¬ D x v then ε * w x else 0 else 0 := by
        intro y; by_cases hyv : y = v <;> simp [hyv]
      simp_rw [hcollapse]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [h1, h2]; ring
  -- Bound `∑ x, quadHingeTerm τ (inLoad D w' x) (w' x)` from above using our 2 zero-calculus lemmas!
  have hhinge_ub : (∑ x : V, quadHingeTerm τ (inLoad D w' x) (w' x)) ≤
      (∑ x : V, quadHingeTerm τ (inLoad D w x) (w x)) - 2 * ε * qhSlackB D w τ v +
      2 * ε * outLoad D (qhCut D w τ) v + 2 * (Fintype.card V : ℝ) * ε ^ 2 := by
    have hin_w' : ∀ x : V, inLoad D w' x = inLoad D w x - (if D v x then ε else 0) := by
      intro x; unfold inLoad inN
      rw [Finset.sum_filter, Finset.sum_filter]
      have h1 : (∑ u : V, if D u x then w' u else 0) =
          (∑ u : V, if D u x then w u else 0) - ∑ u : V, if u = v ∧ D v x then ε else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          dsimp only [w']
          by_cases huv : u = v
          · subst huv; by_cases hdx : D u x <;> simp [hdx]
          · by_cases hdx : D u x <;> simp [huv, hdx]
      have h2 : (∑ u : V, if u = v ∧ D v x then ε else 0) = if D v x then ε else 0 := by
        by_cases hdx : D v x <;> simp [hdx]
      linarith
    have hpt : ∀ x : V, quadHingeTerm τ (inLoad D w' x) (w' x) ≤
        quadHingeTerm τ (inLoad D w x) (w x) -
        (if x = v then 2 * qhSlackB D w τ v * ε else 0) +
        (if D v x then 2 * qhCut D w τ x * ε else 0) + 2 * ε ^ 2 := by
      intro x
      rw [hin_w' x]
      by_cases hxv : x = v
      · subst hxv
        have hnv : ¬ D x x := hirr x
        simp only [hnv, ↓reduceIte, sub_zero]
        dsimp only [w']; simp only [↓reduceIte]
        have h1 := quadHingeTerm_sub_w_le (τ := τ) (o := inLoad D w x) hε_pos.le hε_w
        unfold qhSlackB; nlinarith [sq_nonneg ε]
      · dsimp only [w']; simp only [hxv, ↓reduceIte, sub_zero]
        by_cases hdvx : D v x
        · simp only [hdvx, ↓reduceIte]
          exact quadHingeTerm_sub_o_le (hw x) hε_pos.le
        · simp only [hdvx, ↓reduceIte, sub_zero, add_zero]
          nlinarith [sq_nonneg ε]
    have hsum1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hsum2 : (∑ x : V, (quadHingeTerm τ (inLoad D w x) (w x) -
          (if x = v then 2 * qhSlackB D w τ v * ε else 0) +
          (if D v x then 2 * qhCut D w τ x * ε else 0) + 2 * ε ^ 2)) =
        (∑ x : V, quadHingeTerm τ (inLoad D w x) (w x)) - 2 * ε * qhSlackB D w τ v +
        2 * ε * outLoad D (qhCut D w τ) v + 2 * (Fintype.card V : ℝ) * ε ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hout : (∑ x : V, if D v x then 2 * qhCut D w τ x * ε else 0) =
          2 * ε * outLoad D (qhCut D w τ) v := by
        unfold outLoad outN; rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hout]; ring
    linarith
  -- Combine `hlb`, `hne_eq`, `hhinge_ub`: linear term `-2 ε * gap` beats quadratic `+ K ε²`!
  have hcomb : (1 - ε) ^ 2 * quadHingeObj q D w τ ≤
      quadHingeObj q D w τ - 2 * ε * (nonEdgeLoad D w v + C * qhSlackB D w τ v -
        C * outLoad D (qhCut D w τ) v) + 2 * C * (Fintype.card V : ℝ) * ε ^ 2 := by
    unfold quadHingeObj at *
    have hm := mul_le_mul_of_nonneg_left hhinge_ub hC_pos.le
    linarith
  -- Rewrite `(1 - ε)² * obj = obj - 2 ε * obj + ε² * obj`, giving `2 ε * gap ≤ (2 C |V| - obj) ε² < K ε²`!
  nlinarith

/-- Continuity of `quadHingeObj q D` on the nonnegative orthant `{w ≥ 0} × ℝ` (using the exact
    `min`/`max` variational expression `2 z (τ - o) - z²`, which is manifestly continuous!). -/
lemma continuousOn_quadHingeObj {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] :
    ContinuousOn (fun p : (V → ℝ) × ℝ => quadHingeObj q D p.1 p.2)
      {p : (V → ℝ) × ℝ | (∀ v, 0 ≤ p.1 v)} := by
  have heq : Set.EqOn (fun p : (V → ℝ) × ℝ => quadHingeObj q D p.1 p.2)
      (fun p : (V → ℝ) × ℝ =>
        nonEdgeQuad D p.1 +
        fdnConst q * (∑ v : V,
          let z := min (p.1 v) (max 0 (p.2 - inLoad D p.1 v))
          2 * z * (p.2 - inLoad D p.1 v) - z ^ 2) -
        fdnConst q * p.2 ^ 2)
      {p : (V → ℝ) × ℝ | (∀ v, 0 ≤ p.1 v)} := by
    intro p hp
    unfold quadHingeObj
    refine congrArg (fun s => nonEdgeQuad D p.1 + fdnConst q * s - fdnConst q * p.2 ^ 2) ?_
    exact Finset.sum_congr rfl fun v _ => (quadHingeTerm_eq_min_max (hp v)).symm
  refine ContinuousOn.congr ?_ heq
  have hcont_in : ∀ v : V, Continuous (fun p : (V → ℝ) × ℝ => inLoad D p.1 v) := fun v => by
    unfold inLoad
    exact continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_fst
  have hcont_ne : Continuous (fun p : (V → ℝ) × ℝ => nonEdgeQuad D p.1) := by
    unfold nonEdgeQuad
    refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
    split_ifs
    · exact ((continuous_apply u).comp continuous_fst).mul ((continuous_apply v).comp continuous_fst)
    · exact continuous_const
  refine ((hcont_ne.add (continuous_const.mul (continuous_finsetSum _ fun v _ => ?_))).sub
    (continuous_const.mul (continuous_snd.pow 2))).continuousOn
  have hz : Continuous (fun p : (V → ℝ) × ℝ => min (p.1 v) (max 0 (p.2 - inLoad D p.1 v))) :=
    ((continuous_apply v).comp continuous_fst).min
      (continuous_const.max (continuous_snd.sub (hcont_in v)))
  exact ((continuous_const.mul hz).mul (continuous_snd.sub (hcont_in v))).sub (hz.pow 2)

/-- Transfer `LevelBiSeymour q` across a graph isomorphism `e : U ≃ W` (avoids `DecidableRel` defeq). -/
lemma levelBiSeymour_of_equiv {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {q : ℕ} {DU : U → U → Prop} [DecidableRel DU] {DW : W → W → Prop} [DecidableRel DW]
    (e : U ≃ W) (hrel : ∀ a b : U, DU a b ↔ DW (e a) (e b))
    (hW : LevelBiSeymour q DW) :
    LevelBiSeymour q DU := by
  intro w τ hw h0 hsum
  have hsumW : (∑ y : W, w (e.symm y)) = ∑ x : U, w x :=
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  obtain ⟨y, hy⟩ := hW (fun y => w (e.symm y)) τ (fun y => hw _) h0 (by linarith)
  refine ⟨e.symm y, ?_⟩
  have hrel' : ∀ a b : W, DW a b ↔ DU (e.symm a) (e.symm b) := fun a b => by
    have := hrel (e.symm a) (e.symm b)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  have htr_in : ∀ (f : U → ℝ) (y' : W),
      inLoad DW (fun b => f (e.symm b)) y' = inLoad DU f (e.symm y') := by
    intro f y'; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e.symm _ _ fun b => ?_
    simp [hrel']
  have htr_out : ∀ (f : U → ℝ) (y' : W),
      outLoad DW (fun b => f (e.symm b)) y' = outLoad DU f (e.symm y') := by
    intro f y'; unfold outLoad outN
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e.symm _ _ fun b => ?_
    simp [hrel']
  have htr_ne : ∀ (f : U → ℝ) (y' : W),
      nonEdgeLoad DW (fun b => f (e.symm b)) y' = nonEdgeLoad DU f (e.symm y') := by
    intro f y'; unfold nonEdgeLoad
    refine Fintype.sum_equiv e.symm _ _ fun b => ?_
    by_cases h1 : y' = b
    · subst h1; simp
    · have h2 : e.symm y' ≠ e.symm b := fun h => h1 (e.symm.injective h)
      simp [h1, h2, hrel']
  have htr_cut : qhCut DW (fun b => w (e.symm b)) τ = fun b => qhCut DU w τ (e.symm b) := by
    funext b; unfold qhCut; rw [htr_in]
  have htr_comp : qhComp DW (fun b => w (e.symm b)) τ = fun b => qhComp DU w τ (e.symm b) := by
    funext b; unfold qhComp; rw [htr_cut]
  have htr_b : qhSlackB DW (fun b => w (e.symm b)) τ y = qhSlackB DU w τ (e.symm y) := by
    unfold qhSlackB; rw [htr_in]
  have htr_c : qhSlackC DW (fun b => w (e.symm b)) τ y = qhSlackC DU w τ (e.symm y) := by
    unfold qhSlackC; rw [htr_in]
  rw [htr_cut, htr_comp, htr_ne, htr_out, htr_ne, htr_in, htr_b, htr_c] at hy
  exact hy

/-- **END-TO-END CLOSURE THEOREM (`quadHinge_of_levelBiSeymour`, All `q ≥ 3`):**
    If `LevelBiSeymour q` holds on every nonempty induced subgraph of a 2-free digraph `D`,
    then `QuadHinge q D` holds unconditionally! (Zero blowup, zero calculus!) -/
theorem quadHinge_of_levelBiSeymour {q : ℕ} (hq : 3 ≤ q) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {D : V → V → Prop} [DecidableRel D], IsQFree D 2 →
        (∀ S : Finset V, S.Nonempty →
          LevelBiSeymour q (fun a b : {v : V // v ∈ S} => D a.1 b.1)) →
        QuadHinge q D := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard D _ hf2 _
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact @quadHinge_of_subsingleton V _ _ hsub q (by omega) D _ hf2
  | succ m ih =>
    intro V _ _ hcard D _ hf2 hLBS
    let K : Set ((V → ℝ) × ℝ) :=
      {p | (∀ v, 0 ≤ p.1 v) ∧ (∑ v : V, p.1 v = 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
    have hK_compact : IsCompact K := by
      have hbox : IsCompact ((Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
      have hsub : K ⊆ (Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
        intro p hp
        refine ⟨fun v _ => ⟨hp.1 v, ?_⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
        have h1 : p.1 v ≤ ∑ u : V, p.1 u :=
          Finset.single_le_sum (fun u _ => hp.1 u) (Finset.mem_univ v)
        linarith [hp.2.1]
      have hclosed : IsClosed K := by
        have h1 : IsClosed {p : (V → ℝ) × ℝ | ∀ v, 0 ≤ p.1 v} := by
          have : {p : (V → ℝ) × ℝ | ∀ v, 0 ≤ p.1 v} = ⋂ v : V, {p : (V → ℝ) × ℝ | 0 ≤ p.1 v} := by
            ext p; simp
          rw [this]
          exact isClosed_iInter fun v => isClosed_le continuous_const ((continuous_apply v).comp continuous_fst)
        have h2 : IsClosed {p : (V → ℝ) × ℝ | ∑ v : V, p.1 v = 1} :=
          isClosed_eq (continuous_finsetSum _ fun v _ => (continuous_apply v).comp continuous_fst) continuous_const
        have h3 : IsClosed {p : (V → ℝ) × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
        have h4 : IsClosed {p : (V → ℝ) × ℝ | p.2 ≤ 1} := isClosed_le continuous_snd continuous_const
        exact h1.inter (h2.inter (h3.inter h4))
      exact hbox.of_isClosed_subset hclosed hsub
    have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne_V
    have hK_nonempty : K.Nonempty := by
      refine ⟨(fun v => if v = v₀ then 1 else 0, 0), ?_, ?_, le_rfl, by norm_num⟩
      · intro v; dsimp only; split_ifs <;> norm_num
      · simp
    have hcont : ContinuousOn (fun p : (V → ℝ) × ℝ => quadHingeObj q D p.1 p.2) K :=
      (continuousOn_quadHingeObj q D).mono fun p hp => hp.1
    obtain ⟨⟨wstar, τstar⟩, hpstar, hmin_on⟩ := hK_compact.exists_isMinOn hK_nonempty hcont
    have hmin_nn : 0 ≤ quadHingeObj q D wstar τstar := by
      by_contra hlt; push Not at hlt
      by_cases hex0 : ∃ z : V, wstar z = 0
      · obtain ⟨z, hz⟩ := hex0
        have hcard_sub : Fintype.card {v : V // v ≠ z} = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        have hsub_qh : QuadHinge q (fun a b : {v : V // v ≠ z} => D a.1 b.1) := by
          refine ih hcard_sub (isQFree_subtype hf2 _) fun S hSne => ?_
          let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
          have hS'ne : S'.Nonempty := hSne.map
          let e : {a : {v : V // v ≠ z} // a ∈ S} ≃ {v : V // v ∈ S'} :=
            { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y =>
                have hmem : ∃ a ∈ S, a.1 = y.1 := Finset.mem_map.mp y.2
                ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := hmem; rw [← ha]; exact a.2⟩,
                 by obtain ⟨a, haS, ha⟩ := hmem; convert haS using 1; exact Subtype.ext ha.symm⟩
              left_inv := fun x => Subtype.ext (Subtype.ext rfl)
              right_inv := fun y => Subtype.ext rfl }
          exact levelBiSeymour_of_equiv e (fun _ _ => Iff.rfl) (hLBS S' hS'ne)
        have hsup := quadHinge_support_mono z hsub_qh hpstar.1 hz hpstar.2.2.1 (by linarith [hpstar.2.1, hpstar.2.2.2])
        unfold quadHingeObj at hlt; linarith
      · push Not at hex0
        have hpos : ∀ v : V, 0 < wstar v := fun v => lt_of_le_of_ne (hpstar.1 v) (Ne.symm (hex0 v))
        have hmin_pair : ∀ (w' : V → ℝ) (τ' : ℝ), (∀ v, 0 ≤ w' v) → (∑ v : V, w' v = 1) →
            0 ≤ τ' → τ' ≤ 1 → quadHingeObj q D wstar τstar ≤ quadHingeObj q D w' τ' := by
          intro w' τ' hw' hs' ht0' ht1'
          have hmem' : (w', τ') ∈ K := ⟨hw', hs', ht0', ht1'⟩
          exact isMinOn_iff.mp hmin_on (w', τ') hmem'
        have ⟨hsum_z, hkkt1⟩ := quadHinge_min_kkt hq hf2 hpstar.1 hpstar.2.1 hpstar.2.2.1 hpstar.2.2.2
          hmin_pair hlt
        let eT : V ≃ {v : V // v ∈ (Finset.univ : Finset V)} :=
          { toFun := fun v => ⟨v, Finset.mem_univ v⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hLBS_V : LevelBiSeymour q D :=
          levelBiSeymour_of_equiv eT (fun _ _ => Iff.rfl) (hLBS Finset.univ ⟨v₀, Finset.mem_univ v₀⟩)
        obtain ⟨v, hv⟩ := hLBS_V wstar τstar hpstar.1 hpstar.2.2.1 (by linarith [hpstar.2.1, hpstar.2.2.2])
        have hC_pos : 0 < fdnConst q := by
          unfold fdnConst
          have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        have hmul : fdnConst q * (quadHingeObj q D wstar τstar / fdnConst q) = quadHingeObj q D wstar τstar :=
          mul_div_cancel₀ _ hC_pos.ne'
        have hmaster := quadHinge_biSeymour_master_le hq hf2 hpstar.1
          (V_val := quadHingeObj q D wstar τstar / fdnConst q) hsum_z v
          (by rw [hmul]; exact hkkt1 v (hpos v))
        rw [hmul] at hmaster
        linarith
    intro w τ hw h0 hW
    set W := ∑ v : V, w v
    by_cases hW0 : W = 0
    · have ht0 : τ = 0 := by linarith
      subst ht0
      have hne_nn := nonEdgeQuad_nonneg D hw
      have hhinge_nn : 0 ≤ ∑ v : V, quadHingeTerm 0 (inLoad D w v) (w v) :=
        Finset.sum_nonneg fun v _ => quadHingeTerm_nonneg (hw v)
      nlinarith [fdnConst_nonneg (by omega : 2 ≤ q)]
    · have hW_pos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hw v) (Ne.symm hW0)
      have hmem : (fun v => W⁻¹ * w v, W⁻¹ * τ) ∈ K := by
        refine ⟨fun v => mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw v), ?_,
          mul_nonneg (inv_nonneg.mpr hW_pos.le) h0, ?_⟩
        · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne'
        · rw [inv_mul_eq_div, div_le_one hW_pos]; exact hW
      have h1 : 0 ≤ quadHingeObj q D (fun v => W⁻¹ * w v) (W⁻¹ * τ) :=
        le_trans hmin_nn (isMinOn_iff.mp hmin_on (fun v => W⁻¹ * w v, W⁻¹ * τ) hmem)
      rw [quadHingeObj_scale q D (inv_nonneg.mpr hW_pos.le)] at h1
      have h2 : 0 ≤ quadHingeObj q D w τ := by
        have hsq : 0 < (W⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hW_pos)
        nlinarith
      unfold quadHingeObj at h2; linarith

/-- **1-Line Direct Bridge `BI-SEYMOUR-PACK(q)` ⇒ `LEVEL-BI-SEYMOUR(q)` (Closes `dan27`, `C_{qr+1}(1..r)`, etc.!):** -/
theorem levelBiSeymourStrict_of_biSeymourPack {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (hpack : BiSeymourPack q D) : LevelBiSeymourStrict q D := by
  obtain ⟨r, hr_nn, hr_sum, hr_out, hr_in⟩ := hpack
  intro w τ hw _ _
  set z := qhCut D w τ
  set u := qhComp D w τ
  set f : V → ℝ := fun v =>
    ((q : ℝ) - 1) * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) +
    (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)
  have hsum_nn : 0 ≤ ∑ v : V, r v * f v := by
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have h1 : (∑ v : V, r v * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v)) =
        ∑ v : V, z v * (nonEdgeLoad D r v - ((q : ℝ) - 2) * inLoad D r v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hne := sum_mul_nonEdgeLoad_symm D r z
      have hio : (∑ v : V, r v * (((q : ℝ) - 2) * outLoad D z v)) =
          ∑ v : V, z v * (((q : ℝ) - 2) * inLoad D r v) := by
        have ha : (∑ v : V, r v * (((q : ℝ) - 2) * outLoad D z v)) =
            ((q : ℝ) - 2) * ∑ v : V, r v * outLoad D z v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        have hb : (∑ v : V, z v * (((q : ℝ) - 2) * inLoad D r v)) =
            ((q : ℝ) - 2) * ∑ v : V, z v * inLoad D r v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [ha, hb, sum_mul_inLoad_eq_outLoad]
      linarith
    have h2 : (∑ v : V, r v * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)) =
        ∑ v : V, u v * (nonEdgeLoad D r v - ((q : ℝ) - 2) * outLoad D r v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hne := sum_mul_nonEdgeLoad_symm D r u
      have hio : (∑ v : V, r v * (((q : ℝ) - 2) * inLoad D u v)) =
          ∑ v : V, u v * (((q : ℝ) - 2) * outLoad D r v) := by
        have ha : (∑ v : V, r v * (((q : ℝ) - 2) * inLoad D u v)) =
            ((q : ℝ) - 2) * ∑ v : V, r v * inLoad D u v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        have hb : (∑ v : V, u v * (((q : ℝ) - 2) * outLoad D r v)) =
            ((q : ℝ) - 2) * ∑ v : V, u v * outLoad D r v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [ha, hb, sum_mul_inLoad_eq_outLoad]
      linarith
    have h1_nn : 0 ≤ ∑ v : V, z v * (nonEdgeLoad D r v - ((q : ℝ) - 2) * inLoad D r v) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (qhCut_nonneg D hw τ v) (by linarith [hr_in v])
    have h2_nn : 0 ≤ ∑ v : V, u v * (nonEdgeLoad D r v - ((q : ℝ) - 2) * outLoad D r v) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (qhComp_nonneg D w τ v) (by linarith [hr_out v])
    have hexp : (∑ v : V, r v * f v) =
        ((q : ℝ) - 1) * (∑ v : V, r v * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v)) +
        (∑ v : V, r v * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)) := by
      dsimp only [f]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hexp, h1, h2]
    nlinarith
  by_contra hneg; push Not at hneg
  have hlt : (∑ v : V, r v * f v) < 0 := by
    have hne : ∃ v : V, 0 < r v := by
      by_contra h0; push Not at h0
      have hzero : (∑ v : V, r v) = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (h0 v) (hr_nn v)
      linarith
    obtain ⟨v₀, hv₀⟩ := hne
    calc (∑ v : V, r v * f v)
        = r v₀ * f v₀ + ∑ v ∈ Finset.univ.erase v₀, r v * f v :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
      _ < 0 + 0 := add_lt_add_of_lt_of_le (mul_neg_of_pos_of_neg hv₀ (hneg v₀))
          (Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hr_nn v) (hneg v).le)
      _ = 0 := add_zero 0
  linarith

/-- **END-TO-END SINGLE-LINE CLOSURE TARGET:**
    Proving the 1-vertex Seymour inequality `LevelBiSeymour q D` on every finite nonempty
    `q`-free digraph (`q ≥ 3`) proves **FULL LITERAL `CH.CaccettaHaggkvistConjecture`**! -/
theorem literal_CH_of_levelBiSeymour
    (hLBS : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → LevelBiSeymour q D) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_quadHinge fun q m hq hm D _ hfq => ?_
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hfq k hk1 (by omega)
  refine quadHinge_of_levelBiSeymour hq m (Fintype.card_fin m) hf2 fun S hSne => ?_
  set k := Fintype.card {v : Fin m // v ∈ S}
  obtain ⟨v₀, hv₀⟩ := hSne
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  let e : {v : Fin m // v ∈ S} ≃ Fin k := Fintype.equivFin _
  let D' : Fin k → Fin k → Prop := fun a b => D (e.symm a).1 (e.symm b).1
  have hfq' : IsQFree D' q := by
    intro r hr1 hr2 a hcyc
    have hwalk : ∀ {len : ℕ} {x y : Fin k},
        hasWalk D' len x y → hasWalk D len (e.symm x).1 (e.symm y).1 := by
      intro len
      induction len with
      | zero => intro x y h; rw [hasWalk] at h ⊢; subst h; rfl
      | succ l ih =>
        intro x y ⟨z, hxz, hzy⟩
        exact ⟨(e.symm z).1, hxz, ih hzy⟩
    exact hfq r hr1 hr2 (e.symm a).1 (hwalk hcyc)
  have hD' : LevelBiSeymour q D' := hLBS q k hq hk1 D' hfq'
  exact levelBiSeymour_of_equiv e (fun a b => by dsimp only [D']; simp) hD'

/-- **Strict (`no_bc`) 1-Vertex Closure Target:**
    Proving `LevelBiSeymourStrict q D` (no `+ b, c` slack terms!) on all finite nonempty
    `q`-free digraphs (`q ≥ 3`) proves **FULL LITERAL `CH.CaccettaHaggkvistConjecture`**! -/
theorem literal_CH_of_levelBiSeymourStrict
    (hLBS : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → LevelBiSeymourStrict q D) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_levelBiSeymour fun q m hq hm D _ hfq =>
    levelBiSeymour_of_strict (by omega) (hLBS q m hq hm D hfq)

/-! ### Part 7: Single-Slice `HingeCH` Equivalence, 4-Line All-`q` DAG Proof,
    Hard-Cut `MONOTONE-BI-SEYMOUR(q)` Reduction, and Exact LP Farkas Dual -/

/-- Single-slice **`HINGE-CH(q)`** (`τ = W / q`):
    `((q - 2) / q) * W² ≤ wᵀ E w + q(q - 2) * ∑ v, h(W / q; inLoad D w v, w_v)`. -/
def HingeCH {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    ((q : ℝ) - 2) / (q : ℝ) * (∑ v : V, w v) ^ 2 ≤
      nonEdgeQuad D w +
        fdnConst q * ∑ v : V, quadHingeTerm ((∑ u : V, w u) / (q : ℝ)) (inLoad D w v) (w v)

/-- Adjoin a universal sink (`none`) to `D`: every `some u` points to `none`, and `none` has out-degree 0. -/
def addSinkRel {V : Type*} (D : V → V → Prop) : Option V → Option V → Prop
  | some u, some v => D u v
  | some _, none => True
  | none, _ => False

instance instDecidableRelAddSink {V : Type*} (D : V → V → Prop) [DecidableRel D] :
    DecidableRel (addSinkRel D)
  | some u, some v => inferInstanceAs (Decidable (D u v))
  | some _, none => isTrue trivial
  | none, _ => isFalse id

/-- Adjoin a universal source (`none`) to `D`: `none` points to every `some v`, and `none` has in-degree 0. -/
def addSourceRel {V : Type*} (D : V → V → Prop) : Option V → Option V → Prop
  | some u, some v => D u v
  | none, some _ => True
  | _, none => False

instance instDecidableRelAddSource {V : Type*} (D : V → V → Prop) [DecidableRel D] :
    DecidableRel (addSourceRel D)
  | some u, some v => inferInstanceAs (Decidable (D u v))
  | none, some _ => isTrue trivial
  | some _, none => isFalse id
  | none, none => isFalse id

lemma isQFree_addSinkRel {V : Type*} {q : ℕ} {D : V → V → Prop} (hf : IsQFree D q) :
    IsQFree (addSinkRel D) q := by
  have hno : ∀ {k : ℕ} {b : Option V}, 1 ≤ k → ¬ hasWalk (addSinkRel D) k none b := by
    intro k b hk
    cases k with
    | zero => omega
    | succ l => rintro ⟨_, hstep, _⟩; exact hstep
  have hsome : ∀ {k : ℕ} {u v : V}, hasWalk (addSinkRel D) k (some u) (some v) → hasWalk D k u v := by
    intro k
    induction k with
    | zero => intro u v h; rw [hasWalk] at h ⊢; exact Option.some.inj h
    | succ l ih =>
      intro u v ⟨z, huz, hzv⟩
      cases z with
      | none =>
        cases l with
        | zero => rw [hasWalk] at hzv; exact absurd hzv (by simp)
        | succ l' => exact absurd hzv (hno (by omega))
      | some w => exact ⟨w, huz, ih hzv⟩
  intro k hk1 hk2 a hcyc
  cases a with
  | none => exact hno hk1 hcyc
  | some u => exact hf k hk1 hk2 u (hsome hcyc)

lemma isQFree_addSourceRel {V : Type*} {q : ℕ} {D : V → V → Prop} (hf : IsQFree D q) :
    IsQFree (addSourceRel D) q := by
  have hno : ∀ {k : ℕ} {a : Option V}, 1 ≤ k → ¬ hasWalk (addSourceRel D) k a none := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ l ih =>
      intro a _ ⟨z, haz, hzn⟩
      cases l with
      | zero =>
        rw [hasWalk] at hzn; subst hzn
        cases a <;> exact haz
      | succ l' => exact ih (by omega) hzn
  have hsome : ∀ {k : ℕ} {u v : V}, hasWalk (addSourceRel D) k (some u) (some v) → hasWalk D k u v := by
    intro k
    induction k with
    | zero => intro u v h; rw [hasWalk] at h ⊢; exact Option.some.inj h
    | succ l ih =>
      intro u v ⟨z, huz, hzv⟩
      cases z with
      | none => exact huz.elim
      | some w => exact ⟨w, huz, ih hzv⟩
  intro k hk1 hk2 a hcyc
  cases a with
  | none => exact hno hk1 hcyc
  | some u => exact hf k hk1 hk2 u (hsome hcyc)

/-- **EXACT ALL-`τ` ⇔ `τ = W / q` EQUIVALENCE (`quadHinge_of_hingeCH`, All `q ≥ 2`):**
    If `HingeCH q` holds on `addSinkRel D` and `addSourceRel D` (just adjoining 1 universal
    sink or source!), then full all-`τ` `QuadHinge q D` holds! -/
theorem quadHinge_of_hingeCH {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (hSink : HingeCH q (addSinkRel D)) (hSrc : HingeCH q (addSourceRel D)) :
    QuadHinge q D := by
  intro w τ hw htau0 htauW
  set W := ∑ v : V, w v
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  by_cases hcase : W ≤ (q : ℝ) * τ
  · -- Case 1: `τ ≥ W / q` → adjoin universal sink of weight `α = q τ - W ≥ 0`!
    let α : ℝ := (q : ℝ) * τ - W
    have hα : 0 ≤ α := by linarith
    let w' : Option V → ℝ | none => α | some v => w v
    have hw' : ∀ x, 0 ≤ w' x := fun x => by cases x with | none => exact hα | some v => exact hw v
    have hsum' : (∑ x : Option V, w' x) = (q : ℝ) * τ := by
      rw [Fintype.sum_option]; dsimp only [w', α, W]; ring
    have htau' : (∑ x : Option V, w' x) / (q : ℝ) = τ := by
      rw [hsum', mul_div_cancel_left₀ _ hq_pos.ne']
    have hne' : nonEdgeQuad (addSinkRel D) w' = nonEdgeQuad D w := by
      unfold nonEdgeQuad
      rw [Fintype.sum_option]
      have h0 : (∑ y : Option V, if none ≠ y ∧ ¬ addSinkRel D none y ∧ ¬ addSinkRel D y none then w' none * w' y else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        cases y <;> simp [addSinkRel]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_option]
      simp [addSinkRel, w']
    have hin_some : ∀ v : V, inLoad (addSinkRel D) w' (some v) = inLoad D w v := by
      intro v; unfold inLoad inN
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_option]
      simp only [addSinkRel, ↓reduceIte, zero_add]
      rfl
    have hin_none : inLoad (addSinkRel D) w' none = W := by
      unfold inLoad inN; rw [Finset.sum_filter, Fintype.sum_option]
      simp [addSinkRel, w', W]
    have h := hSink w' hw'
    rw [htau', hsum', hne', Fintype.sum_option, hin_none] at h
    have hnone_zero : quadHingeTerm τ W (w' none) = 0 := by
      unfold quadHingeTerm; simp [htauW]
    have hsome_eq : (∑ v : V, quadHingeTerm τ (inLoad (addSinkRel D) w' (some v)) (w' (some v))) =
        ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) :=
      Finset.sum_congr rfl fun v _ => by rw [hin_some v]
    rw [hnone_zero, zero_add, hsome_eq] at h
    have hlhs : ((q : ℝ) - 2) / (q : ℝ) * ((q : ℝ) * τ) ^ 2 = fdnConst q * τ ^ 2 := by
      unfold fdnConst; field_simp
    linarith
  · -- Case 2: `τ < W / q` → adjoin universal source of weight `β = (W - q τ) / (q - 1) ≥ 0`!
    push Not at hcase
    let β : ℝ := (W - (q : ℝ) * τ) / ((q : ℝ) - 1)
    have hβ : 0 ≤ β := div_nonneg (by linarith) hq1_pos.le
    let w' : Option V → ℝ | none => β | some v => w v
    have hw' : ∀ x, 0 ≤ w' x := fun x => by cases x with | none => exact hβ | some v => exact hw v
    have hsum' : (∑ x : Option V, w' x) = (q : ℝ) * (τ + β) := by
      rw [Fintype.sum_option]; dsimp only [w', β, W]
      field_simp [hq1_pos.ne']; ring
    have htau' : (∑ x : Option V, w' x) / (q : ℝ) = τ + β := by
      rw [hsum', mul_div_cancel_left₀ _ hq_pos.ne']
    have hne' : nonEdgeQuad (addSourceRel D) w' = nonEdgeQuad D w := by
      unfold nonEdgeQuad
      rw [Fintype.sum_option]
      have h0 : (∑ y : Option V, if none ≠ y ∧ ¬ addSourceRel D none y ∧ ¬ addSourceRel D y none then w' none * w' y else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        cases y <;> simp [addSourceRel]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_option]
      simp [addSourceRel, w']
    have hin_some : ∀ v : V, inLoad (addSourceRel D) w' (some v) = β + inLoad D w v := by
      intro v; unfold inLoad inN
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_option]
      simp only [addSourceRel, ↓reduceIte]
      rfl
    have hin_none : inLoad (addSourceRel D) w' none = 0 := by
      unfold inLoad inN; rw [Finset.sum_filter, Fintype.sum_option]
      simp [addSourceRel]
    have h := hSrc w' hw'
    rw [htau', hsum', hne', Fintype.sum_option, hin_none] at h
    have hnone_val : quadHingeTerm (τ + β) 0 (w' none) = (τ + β) ^ 2 - τ ^ 2 := by
      dsimp only [w']
      rw [quadHingeTerm_eq_tail hβ (by linarith)]
      ring
    have hsome_eq : (∑ v : V, quadHingeTerm (τ + β) (inLoad (addSourceRel D) w' (some v)) (w' (some v))) =
        ∑ v : V, quadHingeTerm τ (inLoad D w v) (w v) :=
      Finset.sum_congr rfl fun v _ => by
        rw [hin_some v, quadHingeTerm_shift]; dsimp only [w']
        have hsub : τ + β - β = τ := by ring
        rw [hsub]
    rw [hnone_val, hsome_eq] at h
    have hlhs : ((q : ℝ) - 2) / (q : ℝ) * ((q : ℝ) * (τ + β)) ^ 2 = fdnConst q * (τ + β) ^ 2 := by
      unfold fdnConst; field_simp
    linarith

/-- Parametric-`α` strict **`LEVEL-BI-SEYMOUR(q, α)`** (`inLoad` convention):
    `∃ v, α (E z - (q - 2) A z)_v + (1 - α) (E u - (q - 2) Aᵀ u)_v ≥ 0`. -/
def LevelBiSeymourAlpha {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (α : ℝ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (w : V → ℝ) (τ : ℝ), (∀ v, 0 ≤ w v) → 0 ≤ τ → τ ≤ ∑ v : V, w v →
    ∃ v : V,
      0 ≤ α * (nonEdgeLoad D (qhCut D w τ) v - ((q : ℝ) - 2) * outLoad D (qhCut D w τ) v) +
          (1 - α) * (nonEdgeLoad D (qhComp D w τ) v - ((q : ℝ) - 2) * inLoad D (qhComp D w τ) v)

lemma levelBiSeymourStrict_of_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D]
    (h : LevelBiSeymourAlpha q (((q : ℝ) - 1) / (q : ℝ)) D) :
    LevelBiSeymourStrict q D := by
  intro w τ hw h0 hW
  obtain ⟨v, hv⟩ := h w τ hw h0 hW
  refine ⟨v, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hmul := mul_nonneg hq_pos.le hv
  have hident : (q : ℝ) * ((((q : ℝ) - 1) / (q : ℝ)) *
        (nonEdgeLoad D (qhCut D w τ) v - ((q : ℝ) - 2) * outLoad D (qhCut D w τ) v) +
      (1 - ((q : ℝ) - 1) / (q : ℝ)) *
        (nonEdgeLoad D (qhComp D w τ) v - ((q : ℝ) - 2) * inLoad D (qhComp D w τ) v)) =
      ((q : ℝ) - 1) * (nonEdgeLoad D (qhCut D w τ) v - ((q : ℝ) - 2) * outLoad D (qhCut D w τ) v) +
        (nonEdgeLoad D (qhComp D w τ) v - ((q : ℝ) - 2) * inLoad D (qhComp D w τ) v) := by
    field_simp [hq_pos.ne']; ring
  linarith

/-- **COMPLETE 4-LINE ALL-`q` DAG PROOF OF `LEVEL-BI-SEYMOUR(q, α)` (Exact `α ≥ (q-2)/(q-1)` Threshold!):**
    For EVERY finite nonempty acyclic digraph `D` (admitting topological order `ord`), EVERY `q ≥ 2`,
    and EVERY `α ∈ [(q - 2) / (q - 1), 1]`, `LevelBiSeymourAlpha q α D` holds unconditionally!
    (At `q = 3`, this gives the exact phase transition `α ≥ 1/2`!) -/
theorem levelBiSeymourAlpha_of_acyclic {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (hα1 : α ≤ 1)
    (hα_thresh : (1 - α) * ((q : ℝ) - 2) ≤ α)
    {D : V → V → Prop} [DecidableRel D] (ord : V → ℕ)
    (hord : ∀ u v, D u v → ord u < ord v) :
    LevelBiSeymourAlpha q α D := by
  have hf2 : IsQFree D 2 := by
    intro k hk1 hk2 a hcyc
    have hlt : ∀ {l : ℕ} {x y : V}, 1 ≤ l → hasWalk D l x y → ord x < ord y := by
      intro l
      induction l with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro x y _ ⟨z, hxz, hzy⟩
        cases m with
        | zero => rw [hasWalk] at hzy; subst hzy; exact hord x z hxz
        | succ m' => exact lt_trans (hord x z hxz) (ih (by omega) hzy)
    exact lt_irrefl (ord a) (hlt hk1 hcyc)
  have hα_nn : 0 ≤ α := by
    have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
      have hq2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    nlinarith
  have h1α_nn : 0 ≤ 1 - α := by linarith
  intro w τ hw _ _
  set z := qhCut D w τ
  set u := qhComp D w τ
  have hz_nn : ∀ x, 0 ≤ z x := qhCut_nonneg D hw τ
  have hu_nn : ∀ x, 0 ≤ u x := qhComp_nonneg D w τ
  have hne_z_nn : ∀ v, 0 ≤ nonEdgeLoad D z v := fun v =>
    Finset.sum_nonneg fun x _ => by split_ifs; exact hz_nn x; exact le_rfl
  have hne_u_nn : ∀ v, 0 ≤ nonEdgeLoad D u v := fun v =>
    Finset.sum_nonneg fun x _ => by split_ifs; exact hu_nn x; exact le_rfl
  set S : Finset V := Finset.univ.filter fun x => 0 < z x
  set T : Finset V := Finset.univ.filter fun x => 0 < u x
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · -- Case 3: Both `S` and `T` nonempty: take `v₁ = source(T)` and `v₀ = sink(S)`!
      obtain ⟨v₁, hv₁T, hv₁min⟩ := T.exists_min_image ord hT
      obtain ⟨v₀, hv₀S, hv₀max⟩ := S.exists_max_image ord hS
      have hv₁_upos : 0 < u v₁ := (Finset.mem_filter.mp hv₁T).2
      have hv₀_zpos : 0 < z v₀ := (Finset.mem_filter.mp hv₀S).2
      -- Step 1: `inLoad D u v₁ = 0`, so `inLoad D z v₁ = inLoad D w v₁`, hence `∑ z ≥ τ`!
      have hin_u_v₁ : inLoad D u v₁ = 0 := by
        unfold inLoad inN
        refine Finset.sum_eq_zero fun y hy => ?_
        have hdy : D y v₁ := mem_inN.mp hy
        by_contra hne0
        have hypos : 0 < u y := lt_of_le_of_ne (hu_nn y) (Ne.symm hne0)
        have hle := hv₁min y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hypos⟩)
        exact absurd (hord y v₁ hdy) (not_lt.mpr hle)
      have hin_z_v₁ : inLoad D z v₁ = inLoad D w v₁ := by
        have hsp : inLoad D w v₁ = inLoad D z v₁ + inLoad D u v₁ := by
          unfold inLoad; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => (qhCut_add_qhComp D w τ y).symm
        linarith
      have hzv₁_ge : τ - inLoad D w v₁ ≤ z v₁ := by
        have hltw : z v₁ < w v₁ := by unfold u qhComp at hv₁_upos; linarith
        unfold z qhCut at hltw ⊢
        have hmin_eq : min (w v₁) (max 0 (τ - inLoad D w v₁)) = max 0 (τ - inLoad D w v₁) := by
          by_cases hle : w v₁ ≤ max 0 (τ - inLoad D w v₁)
          · rw [min_eq_left hle] at hltw; exact absurd hltw (lt_irrefl _)
          · exact min_eq_right (le_of_not_ge hle)
        rw [hmin_eq]; exact le_max_right _ _
      have hZ_ge_tau : τ ≤ ∑ x : V, z x := by
        have hpart₁ := oriented_vertex_partition hf2 z v₁
        have hout_nn : 0 ≤ outLoad D z v₁ := Finset.sum_nonneg fun x _ => hz_nn x
        linarith [hne_z_nn v₁]
      -- Step 2: `outLoad D z v₀ = 0` and `z v₀ + inLoad D w v₀ ≤ τ ≤ ∑ z`!
      have hout_z_v₀ : outLoad D z v₀ = 0 := by
        unfold outLoad outN
        refine Finset.sum_eq_zero fun y hy => ?_
        have hdy : D v₀ y := mem_outN.mp hy
        by_contra hne0
        have hypos : 0 < z y := lt_of_le_of_ne (hz_nn y) (Ne.symm hne0)
        have hle := hv₀max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hypos⟩)
        exact absurd (hord v₀ y hdy) (not_lt.mpr hle)
      have hzv₀_le : z v₀ ≤ τ - inLoad D w v₀ := by
        have hmax_pos : 0 < max 0 (τ - inLoad D w v₀) :=
          lt_of_lt_of_le hv₀_zpos (min_le_right _ _)
        have hpos : 0 < τ - inLoad D w v₀ := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hmax_pos; exact lt_irrefl _ hmax_pos
        calc z v₀ ≤ max 0 (τ - inLoad D w v₀) := min_le_right _ _
          _ = τ - inLoad D w v₀ := max_eq_right hpos.le
      have hin_sp₀ : inLoad D w v₀ = inLoad D z v₀ + inLoad D u v₀ := by
        unfold inLoad; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => (qhCut_add_qhComp D w τ y).symm
      -- Step 3: `nonEdgeLoad D z v₀ ≥ inLoad D u v₀`!
      have hpart₀ := oriented_vertex_partition hf2 z v₀
      have hEz_ge : inLoad D u v₀ ≤ nonEdgeLoad D z v₀ := by linarith
      have hin_u_nn : 0 ≤ inLoad D u v₀ := Finset.sum_nonneg fun x _ => hu_nn x
      -- Step 4: Conclude at `v₀`!
      refine ⟨v₀, ?_⟩
      rw [hout_z_v₀, mul_zero, sub_zero]
      have h1 : α * inLoad D u v₀ ≤ α * nonEdgeLoad D z v₀ := mul_le_mul_of_nonneg_left hEz_ge hα_nn
      have h2 : (1 - α) * ((q : ℝ) - 2) * inLoad D u v₀ ≤ α * inLoad D u v₀ :=
        mul_le_mul_of_nonneg_right hα_thresh hin_u_nn
      have h3 : 0 ≤ (1 - α) * nonEdgeLoad D u v₀ := mul_nonneg h1α_nn (hne_u_nn v₀)
      linarith
    · -- Case 2: `T = ∅` (`u ≡ 0`) → pick global sink `v₀ = argmax ord`!
      obtain ⟨v₀, _, hv₀max⟩ := Finset.univ.exists_max_image ord Finset.univ_nonempty
      have hout_z : outLoad D z v₀ = 0 := by
        unfold outLoad outN
        refine Finset.sum_eq_zero fun y hy => ?_
        exact absurd (hord v₀ y (mem_outN.mp hy)) (not_lt.mpr (hv₀max y (Finset.mem_univ y)))
      have hin_u : inLoad D u v₀ = 0 := by
        unfold inLoad inN
        refine Finset.sum_eq_zero fun y _ => ?_
        have hnot : y ∉ T := fun h => hT ⟨y, h⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hu_nn y)
      refine ⟨v₀, ?_⟩
      simp only [hout_z, hin_u, mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg hα_nn (hne_z_nn v₀)) (mul_nonneg h1α_nn (hne_u_nn v₀))
  · -- Case 1: `S = ∅` (`z ≡ 0`) → pick global source `v₁ = argmin ord`!
    obtain ⟨v₁, _, hv₁min⟩ := Finset.univ.exists_min_image ord Finset.univ_nonempty
    have hin_u : inLoad D u v₁ = 0 := by
      unfold inLoad inN
      refine Finset.sum_eq_zero fun y hy => ?_
      exact absurd (hord y v₁ (mem_inN.mp hy)) (not_lt.mpr (hv₁min y (Finset.mem_univ y)))
    have hout_z : outLoad D z v₁ = 0 := by
      unfold outLoad outN
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : y ∉ S := fun h => hS ⟨y, h⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hz_nn y)
    refine ⟨v₁, ?_⟩
    simp only [hout_z, hin_u, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hα_nn (hne_z_nn v₁)) (mul_nonneg h1α_nn (hne_u_nn v₁))

/-- Corollary: Every finite nonempty DAG satisfies `LevelBiSeymourStrict q D` for every `q ≥ 2`. -/
theorem levelBiSeymourStrict_of_acyclic {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {q : ℕ} (hq : 2 ≤ q) {D : V → V → Prop} [DecidableRel D] (ord : V → ℕ)
    (hord : ∀ u v, D u v → ord u < ord v) :
    LevelBiSeymourStrict q D := by
  apply levelBiSeymourStrict_of_alpha hq
  refine levelBiSeymourAlpha_of_acyclic hq ?_ ?_ ord hord
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    rw [div_le_one hq_pos]; linarith
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hident : (1 - ((q : ℝ) - 1) / (q : ℝ)) * ((q : ℝ) - 2) = ((q : ℝ) - 2) / (q : ℝ) := by
      field_simp [hq_pos.ne']; ring
    rw [hident]
    exact div_le_div_of_nonneg_right (by linarith) hq_pos.le

/-- **Hard-Cut `MONOTONE-BI-SEYMOUR(q, α)`** (ZERO `min`/`max`! Pure bipartition `V = S ⊔ T`!):
    For every bipartition `S`, weight `w ≥ 0`, and threshold `τ` with
    `inLoad D w x + w x ≤ τ` on `S` and `τ ≤ inLoad D w y` on `¬ S`,
    some vertex `v` satisfies `α (E z - (q - 2) A z)_v + (1 - α) (E u - (q - 2) Aᵀ u)_v ≥ 0`,
    where `z = w|_S` and `u = w|_{¬ S}`. -/
def MonotoneBiSeymour {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (α : ℝ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (S : V → Prop) [DecidablePred S] (w : V → ℝ) (τ : ℝ),
    (∀ v, 0 ≤ w v) →
    (∀ x, S x → inLoad D w x + w x ≤ τ) →
    (∀ y, ¬ S y → τ ≤ inLoad D w y) →
    ∃ v : V,
      0 ≤ α * (nonEdgeLoad D (fun x => if S x then w x else 0) v -
                ((q : ℝ) - 2) * outLoad D (fun x => if S x then w x else 0) v) +
          (1 - α) * (nonEdgeLoad D (fun x => if S x then 0 else w x) v -
                ((q : ℝ) - 2) * inLoad D (fun x => if S x then 0 else w x) v)

/-- Uniform 2-vertex transitive blowup `D × T_2` on `V × Bool`. -/
def blowup2Rel {V : Type*} (D : V → V → Prop) : (V × Bool) → (V × Bool) → Prop :=
  fun a b => (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true) ∨ (a.1 ≠ b.1 ∧ D a.1 b.1)

instance instDecidableRelBlowup2 {V : Type*} [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : DecidableRel (blowup2Rel D) :=
  fun a b => by unfold blowup2Rel; infer_instance

lemma isQFree_blowup2Rel {V : Type*} {q : ℕ}
    {D : V → V → Prop} (hf : IsQFree D q) : IsQFree (blowup2Rel D) q := by
  have hproj : ∀ {k : ℕ} {a b : V × Bool}, hasWalk (blowup2Rel D) k a b →
      (a.1 = b.1 ∧ (k = 0 ∨ (k = 1 ∧ a.2 = false ∧ b.2 = true))) ∨
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ hasWalk D l a.1 b.1 := by
    intro k
    induction k with
    | zero =>
      intro a b h; rw [hasWalk] at h; subst h
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    | succ m ih =>
      intro a b ⟨c, hac, hcb⟩
      rcases hac with ⟨heq, ha2, hc2⟩ | ⟨_, hd⟩
      · rcases ih hcb with ⟨hcb1, h0 | ⟨_, hc2', _⟩⟩ | ⟨l, hl1, hlm, hw⟩
        · subst h0
          rw [hasWalk] at hcb; subst hcb
          exact Or.inl ⟨heq, Or.inr ⟨rfl, ha2, hc2⟩⟩
        · rw [hc2] at hc2'; exact Bool.noConfusion hc2'
        · exact Or.inr ⟨l, hl1, by omega, by rwa [heq]⟩
      · rcases ih hcb with ⟨hcb1, _⟩ | ⟨l, hl1, hlm, hw⟩
        · exact Or.inr ⟨1, le_rfl, by omega, ⟨b.1, by rwa [← hcb1], rfl⟩⟩
        · exact Or.inr ⟨l + 1, by omega, by omega, ⟨c.1, hd, hw⟩⟩
  intro k hk1 hk2 a hcyc
  rcases hproj hcyc with ⟨_, h0 | ⟨_, hf', ht'⟩⟩ | ⟨l, hl1, hlk, hw⟩
  · omega
  · rw [hf'] at ht'; exact Bool.noConfusion ht'
  · exact hf l hl1 (by omega) a.1 hw

/-- **EXACT HARD-CUT REDUCTION (`levelBiSeymourAlpha_of_monotoneBiSeymour`, All `q ≥ 2`):**
    If `MonotoneBiSeymour q α` holds on `blowup2Rel D` (`D × T_2`), then `LevelBiSeymourAlpha q α D` holds! -/
theorem levelBiSeymourAlpha_of_monotoneBiSeymour {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {α : ℝ} {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (hM : MonotoneBiSeymour q α (blowup2Rel D)) :
    LevelBiSeymourAlpha q α D := by
  have hirr : ∀ v : V, ¬ D v v := fun v h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  intro w τ hw _ _
  set z := qhCut D w τ
  set u := qhComp D w τ
  let w' : V × Bool → ℝ := fun p => if p.2 = false then z p.1 else u p.1
  let S' : V × Bool → Prop := fun p =>
    (p.2 = false ∧ inLoad D w p.1 < τ) ∨ (p.2 = true ∧ inLoad D w p.1 + z p.1 < τ)
  have hw'_nn : ∀ p, 0 ≤ w' p := fun p => by
    dsimp only [w']; split_ifs; exact qhCut_nonneg D hw τ p.1; exact qhComp_nonneg D w τ p.1
  have hin_f : ∀ x : V, inLoad (blowup2Rel D) w' (x, false) = inLoad D w x := by
    intro x; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]
    by_cases hyx : y = x
    · subst hyx; simp [blowup2Rel, hirr y]
    · simp only [blowup2Rel, hyx, false_and, false_or, ne_eq, not_false_eq_true, true_and,
        w', Bool.true_eq_false, ↓reduceIte]
      by_cases hd : D y x
      · simp only [hd, ↓reduceIte]; have := qhCut_add_qhComp D w τ y; linarith
      · simp [hd]
  have hin_t : ∀ x : V, inLoad (blowup2Rel D) w' (x, true) = inLoad D w x + z x := by
    intro x; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    have hsplit : (∑ y : V, ∑ b : Bool, if blowup2Rel D (y, b) (x, true) then w' (y, b) else 0) =
        (∑ y : V, if D y x then w y else 0) + ∑ y : V, if y = x then z x else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool]
      by_cases hyx : y = x
      · subst hyx; simp [blowup2Rel, hirr y, w']
      · simp only [blowup2Rel, hyx, false_and, false_or, ne_eq, not_false_eq_true, true_and,
          w', Bool.true_eq_false, ↓reduceIte]
        by_cases hd : D y x
        · simp only [hd, ↓reduceIte]; have := qhCut_add_qhComp D w τ y; linarith
        · simp [hd]
    rw [hsplit]; simp
  have hu_zero_of_lt : ∀ x : V, inLoad D w x + z x < τ → u x = 0 := by
    intro x hlt
    by_contra hne
    have hupos : 0 < u x := lt_of_le_of_ne (qhComp_nonneg D w τ x) (Ne.symm hne)
    have hzw : z x < w x := by unfold u qhComp at hupos; linarith
    have hmin : z x = max 0 (τ - inLoad D w x) := by
      unfold z qhCut at hzw ⊢
      by_cases hle : w x ≤ max 0 (τ - inLoad D w x)
      · rw [min_eq_left hle] at hzw; exact absurd hzw (lt_irrefl _)
      · exact min_eq_right (le_of_not_ge hle)
    have hge : τ - inLoad D w x ≤ z x := by rw [hmin]; exact le_max_right _ _
    linarith
  have hz_zero_of_ge : ∀ x : V, τ ≤ inLoad D w x → z x = 0 := by
    intro x hge; unfold z qhCut
    rw [max_eq_left (by linarith : τ - inLoad D w x ≤ 0), min_eq_right (hw x)]
  have hS_le : ∀ p : V × Bool, S' p → inLoad (blowup2Rel D) w' p + w' p ≤ τ := by
    rintro ⟨x, b⟩ hp
    cases b with
    | false =>
      have hlt : inLoad D w x < τ := by rcases hp with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact Bool.noConfusion h
      rw [hin_f x]; dsimp only [w']; simp only [↓reduceIte]
      have hle : z x ≤ τ - inLoad D w x :=
        le_trans (min_le_right _ _) (le_of_eq (max_eq_right (by linarith)))
      linarith
    | true =>
      have hlt : inLoad D w x + z x < τ := by rcases hp with ⟨h, _⟩ | ⟨_, h⟩; exact Bool.noConfusion h; exact h
      rw [hin_t x]; dsimp only [w']; simp only [Bool.true_eq_false, ↓reduceIte]
      rw [hu_zero_of_lt x hlt]; linarith
  have hT_ge : ∀ p : V × Bool, ¬ S' p → τ ≤ inLoad (blowup2Rel D) w' p := by
    rintro ⟨x, b⟩ hp
    cases b with
    | false =>
      rw [hin_f x]
      by_contra hlt; push Not at hlt
      exact hp (Or.inl ⟨rfl, hlt⟩)
    | true =>
      rw [hin_t x]
      by_contra hlt; push Not at hlt
      exact hp (Or.inr ⟨rfl, hlt⟩)
  obtain ⟨⟨v, bv⟩, hv⟩ := hM S' w' τ hw'_nn hS_le hT_ge
  refine ⟨v, ?_⟩
  let z' : V × Bool → ℝ := fun x => if S' x then w' x else 0
  let u' : V × Bool → ℝ := fun x => if S' x then 0 else w' x
  have hz'_f : ∀ x : V, z' (x, false) = z x := by
    intro x; dsimp only [z', w']; simp only [↓reduceIte]
    split_ifs with hs
    · rfl
    · have hge : τ ≤ inLoad D w x := by
        by_contra hlt; push Not at hlt; exact hs (Or.inl ⟨rfl, hlt⟩)
      exact (hz_zero_of_ge x hge).symm
  have hz'_t : ∀ x : V, z' (x, true) = 0 := by
    intro x; dsimp only [z', w']; simp only [Bool.true_eq_false, ↓reduceIte]
    split_ifs with hs
    · have hlt : inLoad D w x + z x < τ := by
        rcases hs with ⟨h, _⟩ | ⟨_, h⟩; exact Bool.noConfusion h; exact h
      exact hu_zero_of_lt x hlt
    · rfl
  have hu'_f : ∀ x : V, u' (x, false) = 0 := by
    intro x; dsimp only [u', w']; simp only [↓reduceIte]
    split_ifs with hs
    · rfl
    · have hge : τ ≤ inLoad D w x := by
        by_contra hlt; push Not at hlt; exact hs (Or.inl ⟨rfl, hlt⟩)
      exact hz_zero_of_ge x hge
  have hu'_t : ∀ x : V, u' (x, true) = u x := by
    intro x; dsimp only [u', w']; simp only [Bool.true_eq_false, ↓reduceIte]
    split_ifs with hs
    · have hlt : inLoad D w x + z x < τ := by
        rcases hs with ⟨h, _⟩ | ⟨_, h⟩; exact Bool.noConfusion h; exact h
      exact (hu_zero_of_lt x hlt).symm
    · rfl
  change 0 ≤ α * (nonEdgeLoad (blowup2Rel D) z' (v, bv) - ((q : ℝ) - 2) * outLoad (blowup2Rel D) z' (v, bv)) +
      (1 - α) * (nonEdgeLoad (blowup2Rel D) u' (v, bv) - ((q : ℝ) - 2) * inLoad (blowup2Rel D) u' (v, bv)) at hv
  have hEz : nonEdgeLoad (blowup2Rel D) z' (v, bv) = nonEdgeLoad D z v := by
    unfold nonEdgeLoad; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, hz'_t x, hz'_f x]
    by_cases hvx : v = x
    · subst hvx; cases bv <;> simp [blowup2Rel]
    · have hxv : x ≠ v := Ne.symm hvx
      have hne_f : (v, bv) ≠ (x, false) := fun h => hvx (congrArg Prod.fst h)
      simp [blowup2Rel, hvx, hxv, hne_f]
  have hEu : nonEdgeLoad (blowup2Rel D) u' (v, bv) = nonEdgeLoad D u v := by
    unfold nonEdgeLoad; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, hu'_t x, hu'_f x]
    by_cases hvx : v = x
    · subst hvx; cases bv <;> simp [blowup2Rel]
    · have hxv : x ≠ v := Ne.symm hvx
      have hne_t : (v, bv) ≠ (x, true) := fun h => hvx (congrArg Prod.fst h)
      simp [blowup2Rel, hvx, hxv, hne_t]
  have hAz : outLoad (blowup2Rel D) z' (v, bv) = outLoad D z v := by
    unfold outLoad outN; rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, hz'_t x, hz'_f x]
    by_cases hvx : v = x
    · subst hvx; cases bv <;> simp [blowup2Rel, hirr v]
    · simp [blowup2Rel, hvx]
  have hATu : inLoad (blowup2Rel D) u' (v, bv) = inLoad D u v := by
    unfold inLoad inN; rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, hu'_t x, hu'_f x]
    by_cases hxv : x = v
    · subst hxv; cases bv <;> simp [blowup2Rel, hirr x]
    · simp [blowup2Rel, hxv]
  rw [hEz, hEu, hAz, hATu] at hv
  exact hv

/-- **EXACT LP FARKAS DUAL OF `MONOTONE-BI-SEYMOUR(q, α)`** (`inLoad` convention):
    A tuple `(p, λ, μ)` with `p ∈ Δ_V`, `λ ≥ 0` on `S`, `μ ≥ 0` on `¬ S`, `∑ λ = ∑ μ`, such that:
    - On `S`: `α (E p - (q - 2) Aᵀ p)_x + λ_x + (A λ - A μ)_x ≥ 0`,
    - On `¬ S`: `(1 - α) (E p - (q - 2) A p)_y + (A λ - A μ)_y ≥ 0`. -/
def MonotoneBiSeymourFarkasDual {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (α : ℝ) (D : V → V → Prop) [DecidableRel D] (S : V → Prop) : Prop :=
  ∃ (p lam mu : V → ℝ),
    (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
    (∀ v, 0 ≤ lam v) ∧ (∀ v, ¬ S v → lam v = 0) ∧
    (∀ v, 0 ≤ mu v) ∧ (∀ v, S v → mu v = 0) ∧
    (∑ v : V, lam v = ∑ v : V, mu v) ∧
    (∀ x, S x →
      0 ≤ α * (nonEdgeLoad D p x - ((q : ℝ) - 2) * inLoad D p x) +
          lam x + (outLoad D lam x - outLoad D mu x)) ∧
    (∀ y, ¬ S y →
      0 ≤ (1 - α) * (nonEdgeLoad D p y - ((q : ℝ) - 2) * outLoad D p y) +
          (outLoad D lam y - outLoad D mu y))

/-- **EXACT LP FARKAS DUALITY BRIDGE (`monotoneBiSeymour_of_farkasDual`, All `q ≥ 2`):**
    If every bipartition `S` of `D` admits a `MonotoneBiSeymourFarkasDual` certificate `(p, λ, μ)`,
    then `MonotoneBiSeymour q α D` holds unconditionally! -/
theorem monotoneBiSeymour_of_farkasDual {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {α : ℝ} {D : V → V → Prop} [DecidableRel D]
    (hF : ∀ S : V → Prop, [DecidablePred S] → MonotoneBiSeymourFarkasDual q α D S) :
    MonotoneBiSeymour q α D := by
  intro S _ w τ hw hS hT
  obtain ⟨p, lam, mu, hp_nn, hp_sum, hlam_nn, hlam0, hmu_nn, hmu0, hbal, hdS, hdT⟩ := hF S
  set z : V → ℝ := fun x => if S x then w x else 0
  set u : V → ℝ := fun x => if S x then 0 else w x
  set f : V → ℝ := fun v =>
    α * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) +
    (1 - α) * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)
  -- Duality identities: `∑ p_v f_v = ∑ w_x [S-coeff or T-coeff]`
  have h1 : (∑ v : V, p v * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v)) =
      ∑ v : V, z v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hne := sum_mul_nonEdgeLoad_symm D p z
    have hio : (∑ v : V, p v * (((q : ℝ) - 2) * outLoad D z v)) =
        ∑ v : V, z v * (((q : ℝ) - 2) * inLoad D p v) := by
      have ha : (∑ v : V, p v * (((q : ℝ) - 2) * outLoad D z v)) =
          ((q : ℝ) - 2) * ∑ v : V, p v * outLoad D z v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      have hb : (∑ v : V, z v * (((q : ℝ) - 2) * inLoad D p v)) =
          ((q : ℝ) - 2) * ∑ v : V, z v * inLoad D p v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [ha, hb, sum_mul_inLoad_eq_outLoad]
    linarith
  have h2 : (∑ v : V, p v * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v)) =
      ∑ v : V, u v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hne := sum_mul_nonEdgeLoad_symm D p u
    have hio : (∑ v : V, p v * (((q : ℝ) - 2) * inLoad D u v)) =
        ∑ v : V, u v * (((q : ℝ) - 2) * outLoad D p v) := by
      have ha : (∑ v : V, p v * (((q : ℝ) - 2) * inLoad D u v)) =
          ((q : ℝ) - 2) * ∑ v : V, p v * inLoad D u v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      have hb : (∑ v : V, u v * (((q : ℝ) - 2) * outLoad D p v)) =
          ((q : ℝ) - 2) * ∑ v : V, u v * outLoad D p v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [ha, hb, sum_mul_inLoad_eq_outLoad]
    linarith
  -- Monotonicity nonnegativity: `∑ w_v (A μ - A λ - λ)_v ≥ 0`!
  have hmono : (∑ v : V, w v * ((if S v then lam v else 0) + (outLoad D lam v - outLoad D mu v))) ≤ 0 := by
    have hlam_in : (∑ v : V, w v * outLoad D lam v) = ∑ v : V, lam v * inLoad D w v :=
      (sum_mul_inLoad_eq_outLoad D w lam).symm
    have hmu_in : (∑ v : V, w v * outLoad D mu v) = ∑ v : V, mu v * inLoad D w v :=
      (sum_mul_inLoad_eq_outLoad D w mu).symm
    have hlam_self : (∑ v : V, w v * (if S v then lam v else 0)) = ∑ v : V, lam v * w v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : S v
      · simp [hv]; ring
      · simp [hv, hlam0 v hv]
    have hexp : (∑ v : V, w v * ((if S v then lam v else 0) + (outLoad D lam v - outLoad D mu v))) =
        (∑ v : V, lam v * (inLoad D w v + w v)) - ∑ v : V, mu v * inLoad D w v := by
      have hsp : (∑ v : V, w v * ((if S v then lam v else 0) + (outLoad D lam v - outLoad D mu v))) =
          (∑ v : V, w v * (if S v then lam v else 0)) + (∑ v : V, w v * outLoad D lam v) -
          (∑ v : V, w v * outLoad D mu v) := by
        have hp : ∀ v, w v * ((if S v then lam v else 0) + (outLoad D lam v - outLoad D mu v)) =
            (w v * (if S v then lam v else 0) + w v * outLoad D lam v) - w v * outLoad D mu v :=
          fun v => by ring
        simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsp, hlam_self, hlam_in, hmu_in]
      have hcomb : (∑ v : V, lam v * w v) + (∑ v : V, lam v * inLoad D w v) =
          ∑ v : V, lam v * (inLoad D w v + w v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      linarith
    rw [hexp]
    have hle1 : (∑ v : V, lam v * (inLoad D w v + w v)) ≤ ∑ v : V, lam v * τ := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : S v
      · exact mul_le_mul_of_nonneg_left (hS v hv) (hlam_nn v)
      · rw [hlam0 v hv, zero_mul, zero_mul]
    have hge2 : (∑ v : V, mu v * τ) ≤ ∑ v : V, mu v * inLoad D w v := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : S v
      · rw [hmu0 v hv, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hT v hv) (hmu_nn v)
    have heqτ : (∑ v : V, lam v * τ) = ∑ v : V, mu v * τ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hbal]
    linarith
  -- Combine `∑ p_v f_v + ∑ w_v (dual mono) ≥ 0`, hence `∑ p_v f_v ≥ 0`!
  have hsum_nn : 0 ≤ ∑ v : V, p v * f v := by
    have hpf : (∑ v : V, p v * f v) =
        (∑ v : V, α * (z v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v))) +
        (∑ v : V, (1 - α) * (u v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v))) := by
      dsimp only [f]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have ha : (∑ v : V, p v * (α * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v))) =
          α * ∑ v : V, p v * (nonEdgeLoad D z v - ((q : ℝ) - 2) * outLoad D z v) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      have hb : (∑ v : V, p v * ((1 - α) * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v))) =
          (1 - α) * ∑ v : V, p v * (nonEdgeLoad D u v - ((q : ℝ) - 2) * inLoad D u v) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [ha, hb, h1, h2, Finset.mul_sum, Finset.mul_sum]
    have htot_nn : 0 ≤ (∑ v : V, p v * f v) +
        (∑ v : V, w v * ((if S v then lam v else 0) + (outLoad D lam v - outLoad D mu v))) := by
      rw [hpf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun v _ => ?_
      dsimp only [z, u]
      by_cases hv : S v
      · simp only [hv, ↓reduceIte, zero_mul, mul_zero, add_zero]
        have hfac : α * (w v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v)) +
            w v * (lam v + (outLoad D lam v - outLoad D mu v)) =
            w v * (α * (nonEdgeLoad D p v - ((q : ℝ) - 2) * inLoad D p v) +
              lam v + (outLoad D lam v - outLoad D mu v)) := by ring
        rw [hfac]
        exact mul_nonneg (hw v) (hdS v hv)
      · simp only [hv, ↓reduceIte, zero_mul, mul_zero, zero_add]
        have hfac : (1 - α) * (w v * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v)) +
            w v * (outLoad D lam v - outLoad D mu v) =
            w v * ((1 - α) * (nonEdgeLoad D p v - ((q : ℝ) - 2) * outLoad D p v) +
              (outLoad D lam v - outLoad D mu v)) := by ring
        rw [hfac]
        exact mul_nonneg (hw v) (hdT v hv)
    linarith
  by_contra hneg; push Not at hneg
  have hlt : (∑ v : V, p v * f v) < 0 := by
    have hne : ∃ v : V, 0 < p v := by
      by_contra h0; push Not at h0
      have hzero : (∑ v : V, p v) = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (h0 v) (hp_nn v)
      linarith
    obtain ⟨v₀, hv₀⟩ := hne
    calc (∑ v : V, p v * f v)
        = p v₀ * f v₀ + ∑ v ∈ Finset.univ.erase v₀, p v * f v :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
      _ < 0 + 0 := add_lt_add_of_lt_of_le (mul_neg_of_pos_of_neg hv₀ (hneg v₀))
          (Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp_nn v) (hneg v).le)
      _ = 0 := add_zero 0
  linarith

/-- **SINGLE PURE-MATRIX CLOSURE TARGET FOR FULL `CH` (`literal_CH_of_farkasDual`, All `q ≥ 3`):**
    Proving that every finite nonempty `q`-free digraph `D` and every bipartition `S` admits a
    `MonotoneBiSeymourFarkasDual` tuple `(p, λ, μ)` at `α = (q - 1) / q` proves
    **FULL LITERAL `CH.CaccettaHaggkvistConjecture`**! -/
theorem literal_CH_of_farkasDual
    (hFD : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
        ∀ S : Fin m → Prop, [DecidablePred S] →
          MonotoneBiSeymourFarkasDual q (((q : ℝ) - 1) / (q : ℝ)) D S) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_levelBiSeymourStrict fun q m hq hm D _ hfq => ?_
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hfq k hk1 (by omega)
  apply levelBiSeymourStrict_of_alpha (by omega)
  refine levelBiSeymourAlpha_of_monotoneBiSeymour hf2 (monotoneBiSeymour_of_farkasDual fun S _ => ?_)
  set k := Fintype.card (Fin m × Bool)
  have hk1 : 1 ≤ k := by simp [k]; omega
  let e : (Fin m × Bool) ≃ Fin k := Fintype.equivFin _
  let D' : Fin k → Fin k → Prop := fun a b => blowup2Rel D (e.symm a) (e.symm b)
  have hfq2 : IsQFree (blowup2Rel D) q := isQFree_blowup2Rel hfq
  have hfq' : IsQFree D' q := by
    intro r hr1 hr2 a hcyc
    have hwalk : ∀ {len : ℕ} {x y : Fin k},
        hasWalk D' len x y → hasWalk (blowup2Rel D) len (e.symm x) (e.symm y) := by
      intro len
      induction len with
      | zero => intro x y h; rw [hasWalk] at h ⊢; subst h; rfl
      | succ l ih => intro x y ⟨z, hxz, hzy⟩; exact ⟨e.symm z, hxz, ih hzy⟩
    exact hfq2 r hr1 hr2 (e.symm a) (hwalk hcyc)
  let S' : Fin k → Prop := fun a => S (e.symm a)
  obtain ⟨p, lam, mu, hp_nn, hp_sum, hlam_nn, hlam0, hmu_nn, hmu0, hbal, hdS, hdT⟩ :=
    hFD q k hq hk1 D' hfq' S'
  have htr_in : ∀ (f : Fin k → ℝ) (x : Fin m × Bool),
      inLoad (blowup2Rel D) (fun y => f (e y)) x = inLoad D' f (e x) := by
    intro f x; unfold inLoad inN
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    dsimp only [D']; simp
  have htr_out : ∀ (f : Fin k → ℝ) (x : Fin m × Bool),
      outLoad (blowup2Rel D) (fun y => f (e y)) x = outLoad D' f (e x) := by
    intro f x; unfold outLoad outN
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    dsimp only [D']; simp
  have htr_ne : ∀ (f : Fin k → ℝ) (x : Fin m × Bool),
      nonEdgeLoad (blowup2Rel D) (fun y => f (e y)) x = nonEdgeLoad D' f (e x) := by
    intro f x; unfold nonEdgeLoad
    refine Fintype.sum_equiv e _ _ fun y => ?_
    by_cases h1 : x = y
    · subst h1; simp
    · have h2 : e x ≠ e y := fun h => h1 (e.injective h)
      dsimp only [D']; simp [h1, h2]
  refine ⟨fun x => p (e x), fun x => lam (e x), fun x => mu (e x),
    fun x => hp_nn _, by rwa [Fintype.sum_equiv e _ _ fun _ => rfl],
    fun x => hlam_nn _, fun x hx => hlam0 (e x) (by dsimp only [S']; simpa using hx),
    fun x => hmu_nn _, fun x hx => hmu0 (e x) (by dsimp only [S']; simpa using hx),
    by rw [Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_equiv e _ _ fun _ => rfl]; exact hbal,
    fun x hx => ?_, fun y hy => ?_⟩
  · rw [htr_ne, htr_in, htr_out, htr_out]
    exact hdS (e x) (by dsimp only [S']; simpa using hx)
  · rw [htr_ne, htr_out, htr_out, htr_out]
    exact hdT (e y) (by dsimp only [S']; simpa using hy)

end

end LeanCH.DirectCapstone
