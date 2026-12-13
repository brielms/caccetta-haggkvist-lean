import checkpoints.direct_capstone.DirectCH.SeymourPack

/-! # Cut-Price Hinge Law (M8), Doubly-Cheap Arc Intersection (M9), Within-Row Straddle Obstruction (M10), and Two-Equalizer Seymour–Fisher Separation (M6)

Building directly on [SeymourPack](DirectCH/SeymourPack.lean), this module proves four unconditional
structural theorems constraining any `ShiftFirst D 3` counterexample and genuine `CutBasePrices`:

1. **Theorem M8 — Exact Hinge Law (`reciprocal_hinge_le`):**
   Specializing `reciprocal_stochastic_dom` to the monotone test function `φ(x) = -min (c₀ / x) 1`
   yields in 5 lines (zero calculus, zero `ShiftFirst` needed) for every `c₀ > 0` and any
   `CutBasePrices D a b h g`:
   `∑_{k → l} b_k a_l h_{kl} (1 - c₀ g_{lk})₊ ≤ ∑_{k → l} b_k a_l (h_{kl} - c₀)₊`.

2. **Theorem M9 — Doubly-Cheap Arc Intersection (`doublyCheap_arc_floor`, `doublyCheap_twoEqualizer_floor`,
   `doublyCheap_mass_gt_three_W`, `exists_doublyCheap_arc`):**
   Resolves the shared-arc question of `CrossPivot.md` for genuine cut prices: combining forward and
   reverse Theorem M8 at `c₀ = 1` proves that every `ShiftFirst D 3` counterexample with genuine
   cut prices must contain doubly-cheap arcs (`h_{kl} < 1 ∧ g_{lk} < 1`) obeying
   `W + (1/2) ∑ w_k w_l [(h_{kl}-1)₊(1-g_{lk})₊ + (g_{lk}-1)₊(1-h_{kl})₊] ≤ ∑ w_k w_l (1-h_{kl})₊(1-g_{lk})₊`,
   and under `price_floor` (`h_{kl} > 2/3`) their total arc mass strictly exceeds `3 W`.
   The paired two-equalizer `(w, v)` version adds `+ ‖v - w‖₂² / 6`.

3. **Theorem M10 — Exact Within-Row Straddle Obstruction (`straddle_obstruction_with_floor`,
   `no_monotone_row_cutPrices`):**
   Defining the within-row / within-column threshold-1 straddles `S_i⁺ = min(L_i⁺, E_i⁺)` and
   `S_l⁻ = min(L_l⁻, E_l⁻)`, pointwise imbalance cancellation in Theorem M8 at `c₀ = 1` under
   `price_floor` (`2/3 ≤ h_{kl}`) yields
   `(2/3) W + (2/3) ∑ w_l S_l⁻ + ∑ w_k w_l (h_{kl} - 2/3) (1 - g_{lk})₊ ≤ ∑ w_i S_i⁺`.
   In particular, **every `ShiftFirst D 3` counterexample whose forward rows do not straddle `1`
   (`S_i⁺ = 0` for all `i`, including all row-constant cut prices) is unconditionally ruled out.**

4. **Theorem M6 — Two-Equalizer Seymour–Fisher Separation (`twoEqualizer_seymourFisher_gap`,
   `twoEqualizer_l1_ge_two`, `no_selfDual_shiftEqualizer`):**
   Pairing `seymourFisher_forward` (`∃ y ∈ Δ_V, Aᵀ y ≤ E y`) with forward and reverse shifted
   equalizers `(w, v)` proves `1/2 ≤ ∑ (w_i - v_i) (y(I_i) + y_i / 3)` and hence `2 ≤ ∑ |w_i - v_i|`
   on every 3-free shifted-equalizer pair (ruling out `w = v` unconditionally).
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

/-! ### Part 1: Theorem M8 — Exact Hinge Law from `reciprocal_stochastic_dom` -/

/-- **Theorem M8 (Exact Cut-Price Hinge Law):**
For every `c₀ > 0` and every `CutBasePrices D a b h g`,
`∑_{k → l} b_k a_l h_{kl} max(0, 1 - c₀ g_{lk}) ≤ ∑_{k → l} b_k a_l max(0, h_{kl} - c₀)`. -/
theorem reciprocal_hinge_le {a b : V → ℝ} {h g : V → V → ℝ}
    (H : CutBasePrices D a b h g) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * max 0 (1 - c₀ * g l k)) ≤
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (h k l - c₀) := by
  let φ : ℝ → ℝ := fun x => -min (c₀ / x) 1
  have hφ : ∀ x y : ℝ, 0 < x → x ≤ y → φ x ≤ φ y := by
    intro x y hx hxy
    have hdiv : c₀ / y ≤ c₀ / x := div_le_div_of_nonneg_left hc₀.le hx hxy
    have hmin : min (c₀ / y) 1 ≤ min (c₀ / x) 1 := min_le_min_right 1 hdiv
    dsimp only [φ]
    linarith
  have hdom := reciprocal_stochastic_dom H φ hφ
  have hL : (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * φ (1 / g l k)) =
      -(∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * min (c₀ * g l k) 1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hg : (g l k) ≠ 0 := (H.g_pos l k (mem_outN.mp hl)).ne'
    have hdiv : c₀ / (1 / g l k) = c₀ * g l k := by field_simp [hg]
    dsimp only [φ]
    rw [hdiv]
    ring
  have hR : (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * φ (h k l)) =
      -(∑ k : V, ∑ l ∈ outN D k, b k * a l * min c₀ (h k l)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hh : 0 < h k l := H.h_pos k l (mem_outN.mp hl)
    have hmul : h k l * min (c₀ / h k l) 1 = min c₀ (h k l) := by
      rw [mul_min_of_nonneg _ _ hh.le, mul_one, mul_div_cancel₀ _ hh.ne']
    dsimp only [φ]
    have h1 : b k * a l * h k l * -min (c₀ / h k l) 1 =
        -(b k * a l * (h k l * min (c₀ / h k l) 1)) := by ring
    rw [h1, hmul]
  have hmin_le : (∑ k : V, ∑ l ∈ outN D k, b k * a l * min c₀ (h k l)) ≤
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * min (c₀ * g l k) 1) := by
    linarith
  have hid : ∀ k : V, ∀ l ∈ outN D k,
      b k * a l * (h k l * min (c₀ * g l k) 1) - b k * a l * min c₀ (h k l) =
        b k * a l * max 0 (h k l - c₀) - b k * a l * h k l * max 0 (1 - c₀ * g l k) := by
    intro k l _
    have h1 : min c₀ (h k l) = h k l - max 0 (h k l - c₀) := by
      rcases le_total c₀ (h k l) with hle | hle
      · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]; ring
      · rw [min_eq_right hle, max_eq_left (sub_nonpos.mpr hle)]; ring
    have h2 : min (c₀ * g l k) 1 = 1 - max 0 (1 - c₀ * g l k) := by
      rcases le_total (c₀ * g l k) 1 with hle | hle
      · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]; ring
      · rw [min_eq_right hle, max_eq_left (sub_nonpos.mpr hle)]; ring
    rw [h1, h2]
    ring
  have hsum_eq :
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * min (c₀ * g l k) 1)) -
        (∑ k : V, ∑ l ∈ outN D k, b k * a l * min c₀ (h k l)) =
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (h k l - c₀)) -
        (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * max 0 (1 - c₀ * g l k)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l hl => hid k l hl
  linarith

/-- **Corollary of Theorem M8 (Global Minimum-Price Spread Floor):**
If `c₀ > 0` is a global lower bound on forward cut prices (`∀ k l, D k l → c₀ ≤ h k l`), then on
any 2-free shifted equalizer `w_i + 3 w(O_i) = W + 1` with genuine `CutBasePrices D w w h g` and
row/column budgets `≤ E_i`, no row straddles `c₀` and Theorem M8 at `c₀` immediately forces
`(1 + c₀²) W ≤ (1 - c₀)² ∑_{k → l} w_k w_l`. In particular, near-1 price profiles
(`1 - h_min < √(3 / (W + 1))`) are unconditionally excluded. -/
theorem price_min_spread_floor (hf2 : IsQFree D 2)
    {w : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D w w h g)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hmin : ∀ k l, D k l → c₀ ≤ h k l)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D w k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, w k * g l k) ≤ nonEdgeLoad D w l) :
    (1 + c₀ ^ 2) * (∑ j : V, w j) ≤
      (1 - c₀) ^ 2 * (∑ k : V, ∑ l ∈ outN D k, w k * w l) := by
  have hhinge := reciprocal_hinge_le H hc₀
  have hpart := oriented_quad_partition hf2 w
  have hww : (∑ i : V, w i ^ 2) + 3 * (∑ i : V, w i * outLoad D w i) =
      (∑ j : V, w j) * ((∑ j : V, w j) + 1) := by
    calc
      (∑ i : V, w i ^ 2) + 3 * (∑ i : V, w i * outLoad D w i) =
          ∑ i : V, w i * (w i + 3 * outLoad D w i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, w i * ((∑ j : V, w j) + 1) := sum_congr rfl fun i _ => by rw [hw i]
      _ = (∑ j : V, w j) * ((∑ j : V, w j) + 1) := by rw [← sum_mul]
  have hE_eq : nonEdgeQuad D w = (∑ i : V, w i * outLoad D w i) - ∑ j : V, w j := by linarith
  have hA_eq : (∑ k : V, ∑ l ∈ outN D k, w k * w l) = ∑ i : V, w i * outLoad D w i := by
    refine sum_congr rfl fun k _ => ?_; unfold outLoad; rw [mul_sum]
  have hsum_h : (∑ k : V, ∑ l ∈ outN D k, w k * w l * h k l) ≤ nonEdgeQuad D w := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun k _ => ?_
    have h1 : (∑ l ∈ outN D k, w k * w l * h k l) = w k * ∑ l ∈ outN D k, w l * h k l := by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hcap_f k) (H.a_pos k).le
  have hsum_g : (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) ≤ nonEdgeQuad D w := by
    have hswap : (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) =
        ∑ l : V, w l * ∑ k ∈ inN D l, w k * g l k := by
      simp_rw [outN, inN, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      by_cases hkl : D k l
      · simp [hkl]; ring
      · simp [hkl]
    rw [hswap, nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcap_b l) (H.a_pos l).le
  have hRHS_eq :
      (∑ k : V, ∑ l ∈ outN D k, w k * w l * max 0 (h k l - c₀)) =
      (∑ k : V, ∑ l ∈ outN D k, w k * w l * h k l) -
        c₀ * (∑ k : V, ∑ l ∈ outN D k, w k * w l) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [max_eq_right (sub_nonneg.mpr (hmin k l (mem_outN.mp hl)))]
    ring
  have hLHS_ge :
      c₀ * (∑ k : V, ∑ l ∈ outN D k, w k * w l) -
        c₀ ^ 2 * (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) ≤
      ∑ k : V, ∑ l ∈ outN D k, w k * w l * h k l * max 0 (1 - c₀ * g l k) := by
    have hrew :
        c₀ * (∑ k : V, ∑ l ∈ outN D k, w k * w l) -
          c₀ ^ 2 * (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) =
        ∑ k : V, ∑ l ∈ outN D k, w k * w l * c₀ * (1 - c₀ * g l k) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [hrew]
    refine sum_le_sum fun k _ => sum_le_sum fun l hl => ?_
    have hww : 0 ≤ w k * w l := mul_nonneg (H.a_pos k).le (H.a_pos l).le
    have h1 : c₀ * (1 - c₀ * g l k) ≤ c₀ * max 0 (1 - c₀ * g l k) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hc₀.le
    have h2 : c₀ * max 0 (1 - c₀ * g l k) ≤ h k l * max 0 (1 - c₀ * g l k) :=
      mul_le_mul_of_nonneg_right (hmin k l (mem_outN.mp hl)) (le_max_left _ _)
    have h3 : w k * w l * (c₀ * (1 - c₀ * g l k)) ≤
        w k * w l * (h k l * max 0 (1 - c₀ * g l k)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hww
    linarith
  have hc2_nn : 0 ≤ c₀ ^ 2 := sq_nonneg c₀
  have h1 : c₀ ^ 2 * (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) ≤ c₀ ^ 2 * nonEdgeQuad D w :=
    mul_le_mul_of_nonneg_left hsum_g hc2_nn
  nlinarith

/-! ### Part 2: Theorem M9 — Doubly-Cheap Arc Intersection -/

private lemma pos_sub_neg_one (x : ℝ) : max 0 (x - 1) - max 0 (1 - x) = x - 1 := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring

private lemma hinge_split_one (x y : ℝ) :
    x * max 0 (1 - y) - max 0 (x - 1) =
      (max 0 (1 - y) - max 0 (x - 1)) +
      max 0 (x - 1) * max 0 (1 - y) -
      max 0 (1 - x) * max 0 (1 - y) := by
  have hx := pos_sub_neg_one x
  linear_combination -max 0 (1 - y) * hx

/-- **Theorem M9 (General Two-Sided Doubly-Cheap Arc Intersection Floor):**
Whenever `(h, g)` satisfies `CutBasePrices` in both orientations (forward on `(D, a, b)` and reverse
on `(revAdj D, b, a)`), the doubly-cheap product sum satisfies:
`∑ b_k a_l (1 - h_{kl})₊ (1 - g_{lk})₊ ≥ (1/2) [∑ b_k a_l (1 - h_{kl}) + ∑ b_k a_l (1 - g_{lk})]
  + (1/2) ∑ b_k a_l [(h_{kl}-1)₊(1-g_{lk})₊ + (g_{lk}-1)₊(1-h_{kl})₊]`. -/
theorem doublyCheap_arc_floor {a b : V → ℝ} {h g : V → V → ℝ}
    (Hf : CutBasePrices D a b h g)
    (Hb : CutBasePrices (revAdj D) b a g h) :
    ((∑ k : V, ∑ l ∈ outN D k, b k * a l * (1 - h k l)) +
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * (1 - g l k))) / 2 +
    (∑ k : V, ∑ l ∈ outN D k, b k * a l *
      (max 0 (h k l - 1) * max 0 (1 - g l k) + max 0 (g l k - 1) * max 0 (1 - h k l))) / 2 ≤
      ∑ k : V, ∑ l ∈ outN D k, b k * a l * (max 0 (1 - h k l) * max 0 (1 - g l k)) := by
  have hf1 := reciprocal_hinge_le Hf zero_lt_one
  have hb1_raw := reciprocal_hinge_le Hb zero_lt_one
  -- Rewrite hb1_raw from `(revAdj D)` sums over `(l, k ∈ inN D l)` to sums over `(k, l ∈ outN D k)`.
  have hb1 :
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * g l k * max 0 (1 - h k l)) ≤
        ∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (g l k - 1) := by
    have hL : (∑ l : V, ∑ k ∈ outN (revAdj D) l, a l * b k * g l k * max 0 (1 - 1 * h k l)) =
        ∑ k : V, ∑ l ∈ outN D k, b k * a l * g l k * max 0 (1 - h k l) := by
      have h1 : (∑ l : V, ∑ k ∈ outN (revAdj D) l, a l * b k * g l k * max 0 (1 - 1 * h k l)) =
          ∑ l : V, ∑ k : V, if D k l then a l * b k * g l k * max 0 (1 - h k l) else 0 := by
        refine sum_congr rfl fun l _ => ?_
        rw [outN, sum_filter]
        refine sum_congr rfl fun k _ => ?_
        by_cases hkl : D k l <;> simp [revAdj, hkl]
      have h2 : (∑ k : V, ∑ l ∈ outN D k, b k * a l * g l k * max 0 (1 - h k l)) =
          ∑ k : V, ∑ l : V, if D k l then b k * a l * g l k * max 0 (1 - h k l) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        rw [outN, sum_filter]
      rw [h1, h2, sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    have hR : (∑ l : V, ∑ k ∈ outN (revAdj D) l, a l * b k * max 0 (g l k - 1)) =
        ∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (g l k - 1) := by
      have h1 : (∑ l : V, ∑ k ∈ outN (revAdj D) l, a l * b k * max 0 (g l k - 1)) =
          ∑ l : V, ∑ k : V, if D k l then a l * b k * max 0 (g l k - 1) else 0 := by
        refine sum_congr rfl fun l _ => ?_
        rw [outN, sum_filter]
        refine sum_congr rfl fun k _ => ?_
        by_cases hkl : D k l <;> simp [revAdj, hkl]
      have h2 : (∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (g l k - 1)) =
          ∑ k : V, ∑ l : V, if D k l then b k * a l * max 0 (g l k - 1) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        rw [outN, sum_filter]
      rw [h1, h2, sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    linarith
  have hsum :
      (∑ k : V, ∑ l ∈ outN D k, b k * a l *
        (h k l * max 0 (1 - g l k) - max 0 (h k l - 1) +
          (g l k * max 0 (1 - h k l) - max 0 (g l k - 1)))) ≤ 0 := by
    have h1 : (∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * max 0 (1 - g l k) - max 0 (h k l - 1))) ≤ 0 := by
      have heq : (∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * max 0 (1 - g l k) - max 0 (h k l - 1))) =
          (∑ k : V, ∑ l ∈ outN D k, b k * a l * h k l * max 0 (1 - 1 * g l k)) -
            (∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (h k l - 1)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun l _ => by simp only [one_mul]; ring
      linarith
    have h2 : (∑ k : V, ∑ l ∈ outN D k, b k * a l * (g l k * max 0 (1 - h k l) - max 0 (g l k - 1))) ≤ 0 := by
      have heq : (∑ k : V, ∑ l ∈ outN D k, b k * a l * (g l k * max 0 (1 - h k l) - max 0 (g l k - 1))) =
          (∑ k : V, ∑ l ∈ outN D k, b k * a l * g l k * max 0 (1 - h k l)) -
            (∑ k : V, ∑ l ∈ outN D k, b k * a l * max 0 (g l k - 1)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun l _ => by ring
      linarith
    have hadd :
        (∑ k : V, ∑ l ∈ outN D k, b k * a l *
          (h k l * max 0 (1 - g l k) - max 0 (h k l - 1) +
            (g l k * max 0 (1 - h k l) - max 0 (g l k - 1)))) =
        (∑ k : V, ∑ l ∈ outN D k, b k * a l * (h k l * max 0 (1 - g l k) - max 0 (h k l - 1))) +
        (∑ k : V, ∑ l ∈ outN D k, b k * a l * (g l k * max 0 (1 - h k l) - max 0 (g l k - 1))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    linarith
  have hid :
      (∑ k : V, ∑ l ∈ outN D k, b k * a l *
        (h k l * max 0 (1 - g l k) - max 0 (h k l - 1) +
          (g l k * max 0 (1 - h k l) - max 0 (g l k - 1)))) =
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * (1 - h k l)) +
      (∑ k : V, ∑ l ∈ outN D k, b k * a l * (1 - g l k)) +
      (∑ k : V, ∑ l ∈ outN D k, b k * a l *
        (max 0 (h k l - 1) * max 0 (1 - g l k) + max 0 (g l k - 1) * max 0 (1 - h k l))) -
      2 * (∑ k : V, ∑ l ∈ outN D k, b k * a l * (max 0 (1 - h k l) * max 0 (1 - g l k))) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    have h1 := hinge_split_one (h k l) (g l k)
    have h2 := hinge_split_one (g l k) (h k l)
    have h3 := pos_sub_neg_one (h k l)
    have h4 := pos_sub_neg_one (g l k)
    linarith [show b k * a l *
      ((h k l * max 0 (1 - g l k) - max 0 (h k l - 1)) +
        (g l k * max 0 (1 - h k l) - max 0 (g l k - 1))) =
      b k * a l * ((1 - h k l) + (1 - g l k) +
        (max 0 (h k l - 1) * max 0 (1 - g l k) + max 0 (g l k - 1) * max 0 (1 - h k l)) -
        2 * (max 0 (1 - h k l) * max 0 (1 - g l k))) by
      congr 1; linarith]
  linarith

/-- **Theorem M9 (Two-Equalizer `(w, v)` Specialization):**
For paired forward/reverse shifted equalizers `(w, v)` with mixed two-sided `CutBasePrices`,
`W + ‖v - w‖₂² / 6 ≤ ∑_{k → l} v_k w_l (1 - h_{kl})₊ (1 - g_{lk})₊`. -/
theorem doublyCheap_twoEqualizer_floor (hf2 : IsQFree D 2)
    {w v : V → ℝ} {h g : V → V → ℝ}
    (Hf : CutBasePrices D w v h g) (Hb : CutBasePrices (revAdj D) v w g h)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D v k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, v k * g l k) ≤ nonEdgeLoad D w l) :
    (∑ j : V, w j) + (∑ i : V, (v i - w i) ^ 2) / 6 ≤
      ∑ k : V, ∑ l ∈ outN D k, v k * w l * (max 0 (1 - h k l) * max 0 (1 - g l k)) := by
  have hfloor := doublyCheap_arc_floor Hf Hb
  have hbud := twoEqualizer_cross_budget hf2 hw hv
  have hsum_h : (∑ k : V, ∑ l ∈ outN D k, v k * w l * h k l) ≤ nonEdgeQuad D v := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun k _ => ?_
    have h1 : (∑ l ∈ outN D k, v k * w l * h k l) = v k * ∑ l ∈ outN D k, w l * h k l := by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hcap_f k) (Hf.b_pos k).le
  have hsum_g : (∑ k : V, ∑ l ∈ outN D k, v k * w l * g l k) ≤ nonEdgeQuad D w := by
    have hswap : (∑ k : V, ∑ l ∈ outN D k, v k * w l * g l k) =
        ∑ l : V, w l * ∑ k ∈ inN D l, v k * g l k := by
      simp_rw [outN, inN, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      by_cases hkl : D k l
      · simp [hkl]; ring
      · simp [hkl]
    rw [hswap, nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcap_b l) (Hf.a_pos l).le
  have hsum_1 : (∑ k : V, ∑ l ∈ outN D k, v k * w l) = ∑ k : V, v k * outLoad D w k := by
    refine sum_congr rfl fun k _ => ?_
    unfold outLoad; rw [mul_sum]
  have h1m_h : (∑ k : V, ∑ l ∈ outN D k, v k * w l * (1 - h k l)) =
      (∑ k : V, ∑ l ∈ outN D k, v k * w l) - ∑ k : V, ∑ l ∈ outN D k, v k * w l * h k l := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have h1m_g : (∑ k : V, ∑ l ∈ outN D k, v k * w l * (1 - g l k)) =
      (∑ k : V, ∑ l ∈ outN D k, v k * w l) - ∑ k : V, ∑ l ∈ outN D k, v k * w l * g l k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have hcross_nn : 0 ≤ ∑ k : V, ∑ l ∈ outN D k, v k * w l *
      (max 0 (h k l - 1) * max 0 (1 - g l k) + max 0 (g l k - 1) * max 0 (1 - h k l)) := by
    refine sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg
      (mul_nonneg (Hf.b_pos k).le (Hf.a_pos l).le)
      (add_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (mul_nonneg (le_max_left _ _) (le_max_left _ _)))
  linarith

/-- **Theorem M9 (Doubly-Cheap Arc Mass > `3 W` & Existence Corollary):**
Under `price_floor` (`2/3 < h_{kl}`) and single-equalizer `w_i + 3 w(O_i) = W + 1` (with `W > 0`),
the doubly-cheap arcs `h_{kl} < 1 ∧ g_{lk} < 1` have total arc weight strictly exceeding `3 W`
(and in particular at least one doubly-cheap arc must exist!). -/
theorem doublyCheap_mass_gt_three_W [Nonempty V] (hf2 : IsQFree D 2)
    {w : V → ℝ} {h g : V → V → ℝ}
    (Hf : CutBasePrices D w w h g) (Hb : CutBasePrices (revAdj D) w w g h)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hfloor : ∀ k l, D k l → (2 / 3 : ℝ) < h k l)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D w k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, w k * g l k) ≤ nonEdgeLoad D w l) :
    3 * (∑ j : V, w j) <
      ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1), w k * w l := by
  have hW_pos : 0 < ∑ j : V, w j := sum_pos (fun j _ => Hf.a_pos j) univ_nonempty
  have hfl := doublyCheap_arc_floor Hf Hb
  have hpart := oriented_quad_partition hf2 w
  have hww : (∑ i : V, w i ^ 2) + 3 * (∑ i : V, w i * outLoad D w i) =
      (∑ j : V, w j) * ((∑ j : V, w j) + 1) := by
    calc
      (∑ i : V, w i ^ 2) + 3 * (∑ i : V, w i * outLoad D w i) =
          ∑ i : V, w i * (w i + 3 * outLoad D w i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, w i * ((∑ j : V, w j) + 1) := sum_congr rfl fun i _ => by rw [hw i]
      _ = (∑ j : V, w j) * ((∑ j : V, w j) + 1) := by rw [← sum_mul]
  have hE_eq : nonEdgeQuad D w = (∑ i : V, w i * outLoad D w i) - ∑ j : V, w j := by linarith
  have hsum_h : (∑ k : V, ∑ l ∈ outN D k, w k * w l * h k l) ≤ nonEdgeQuad D w := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun k _ => ?_
    have h1 : (∑ l ∈ outN D k, w k * w l * h k l) = w k * ∑ l ∈ outN D k, w l * h k l := by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hcap_f k) (Hf.a_pos k).le
  have hsum_g : (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) ≤ nonEdgeQuad D w := by
    have hswap : (∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k) =
        ∑ l : V, w l * ∑ k ∈ inN D l, w k * g l k := by
      simp_rw [outN, inN, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      by_cases hkl : D k l
      · simp [hkl]; ring
      · simp [hkl]
    rw [hswap, nonEdgeQuad_eq_sum_nonEdgeLoad]
    refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcap_b l) (Hf.a_pos l).le
  have hsum_1 : (∑ k : V, ∑ l ∈ outN D k, w k * w l) = ∑ k : V, w k * outLoad D w k := by
    refine sum_congr rfl fun k _ => ?_; unfold outLoad; rw [mul_sum]
  have h1m_h : (∑ k : V, ∑ l ∈ outN D k, w k * w l * (1 - h k l)) =
      (∑ k : V, ∑ l ∈ outN D k, w k * w l) - ∑ k : V, ∑ l ∈ outN D k, w k * w l * h k l := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have h1m_g : (∑ k : V, ∑ l ∈ outN D k, w k * w l * (1 - g l k)) =
      (∑ k : V, ∑ l ∈ outN D k, w k * w l) - ∑ k : V, ∑ l ∈ outN D k, w k * w l * g l k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have hcross_nn : 0 ≤ ∑ k : V, ∑ l ∈ outN D k, w k * w l *
      (max 0 (h k l - 1) * max 0 (1 - g l k) + max 0 (g l k - 1) * max 0 (1 - h k l)) := by
    refine sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg
      (mul_nonneg (Hf.a_pos k).le (Hf.a_pos l).le)
      (add_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (mul_nonneg (le_max_left _ _) (le_max_left _ _)))
  have hW_le_prod : (∑ j : V, w j) ≤
      ∑ k : V, ∑ l ∈ outN D k, w k * w l * (max 0 (1 - h k l) * max 0 (1 - g l k)) := by
    linarith
  -- Every doubly-cheap term has `(1 - h) < 1/3` and `(1 - g) < 1`, so strictly `< (1/3) w_k w_l`.
  have hprod_eq :
      (∑ k : V, ∑ l ∈ outN D k, w k * w l * (max 0 (1 - h k l) * max 0 (1 - g l k))) =
      ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1),
        w k * w l * ((1 - h k l) * (1 - g l k)) := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases hlt : h k l < 1 ∧ g l k < 1
    · simp [hlt, max_eq_right (sub_nonneg.mpr hlt.1.le), max_eq_right (sub_nonneg.mpr hlt.2.le)]
    · simp only [hlt, ↓reduceIte]
      rcases not_and_or.mp hlt with hh | hg
      · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hh))]; ring
      · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hg))]; ring
  -- Since the LHS ≥ W > 0, there exists at least one doubly-cheap arc `(k0, l0)`, making the
  -- pointwise strict bound `(1 - h)(1 - g) < 1/3` yield a strict sum inequality!
  have hex : ∃ k : V, ∃ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1), True := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1),
        w k * w l * ((1 - h k l) * (1 - g l k))) = 0 := by
      refine sum_eq_zero fun k _ => sum_eq_zero fun l hl => (hnone k l hl).elim
    linarith
  have hterm_lt : ∀ k : V, ∀ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1),
      w k * w l * ((1 - h k l) * (1 - g l k)) < (1 / 3 : ℝ) * (w k * w l) := by
    intro k l hl
    obtain ⟨hlO, hlt1, glt1⟩ := mem_filter.mp hl
    have hkl : D k l := mem_outN.mp hlO
    have hgt : (2 / 3 : ℝ) < h k l := hfloor k l hkl
    have hgpos : 0 < g l k := Hf.g_pos l k hkl
    have hprod_lt : (1 - h k l) * (1 - g l k) < (1 / 3 : ℝ) := by
      have h1 : 0 < 1 - h k l := sub_pos.mpr hlt1
      have h2 : 1 - h k l < 1 / 3 := by linarith
      have h3 : 0 < 1 - g l k := sub_pos.mpr glt1
      have h4 : 1 - g l k < 1 := by linarith
      nlinarith
    have hww_pos : 0 < w k * w l := mul_pos (Hf.a_pos k) (Hf.a_pos l)
    nlinarith
  obtain ⟨k0, l0, hl0, _⟩ := hex
  have hstrict :
      (∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1),
        w k * w l * ((1 - h k l) * (1 - g l k))) <
      ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1),
        (1 / 3 : ℝ) * (w k * w l) := by
    refine sum_lt_sum (fun k _ => sum_le_sum fun l hl => (hterm_lt k l hl).le)
      ⟨k0, mem_univ k0, sum_lt_sum (fun l hl => (hterm_lt k0 l hl).le)
        ⟨l0, hl0, hterm_lt k0 l0 hl0⟩⟩
  have hfac :
      (∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1), (1 / 3 : ℝ) * (w k * w l)) =
      (1 / 3 : ℝ) * ∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1), w k * w l := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
  linarith

/-- Direct existence corollary of `doublyCheap_mass_gt_three_W`: genuine cut prices on a
`ShiftFirst D 3` counterexample must share at least one doubly-cheap arc `h_{kl} < 1 ∧ g_{lk} < 1`. -/
theorem exists_doublyCheap_arc [Nonempty V] (hf2 : IsQFree D 2)
    {w : V → ℝ} {h g : V → V → ℝ}
    (Hf : CutBasePrices D w w h g) (Hb : CutBasePrices (revAdj D) w w g h)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hfloor : ∀ k l, D k l → (2 / 3 : ℝ) < h k l)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D w k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, w k * g l k) ≤ nonEdgeLoad D w l) :
    ∃ k l : V, D k l ∧ h k l < 1 ∧ g l k < 1 := by
  have hgt := doublyCheap_mass_gt_three_W hf2 Hf Hb hw hfloor hcap_f hcap_b
  have hW_pos : 0 < ∑ j : V, w j := sum_pos (fun j _ => Hf.a_pos j) univ_nonempty
  by_contra hnone
  push Not at hnone
  have h0 : (∑ k : V, ∑ l ∈ (outN D k).filter (fun l => h k l < 1 ∧ g l k < 1), w k * w l) = 0 := by
    refine sum_eq_zero fun k _ => sum_eq_zero fun l hl => ?_
    obtain ⟨hlO, hh, hg⟩ := mem_filter.mp hl
    exact absurd hg (not_lt.mpr (hnone k l (mem_outN.mp hlO) hh))
  linarith

/-! ### Part 3: Theorem M10 — Exact Within-Row Straddle Obstruction -/

/-- Within-row threshold-1 cheap deficit `L_i⁺ = ∑_{j ∈ O_i} w_j max(0, 1 - h_{ij})`. -/
def rowLoss (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ outN D i, w j * max 0 (1 - h i j)

/-- Within-row threshold-1 expensive excess `E_i⁺ = ∑_{j ∈ O_i} w_j max(0, h_{ij} - 1)`. -/
def rowExcess (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ outN D i, w j * max 0 (h i j - 1)

/-- Within-column threshold-1 cheap deficit `L_l⁻ = ∑_{k ∈ I_l} w_k max(0, 1 - g_{lk})`. -/
def colLoss (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (g : V → V → ℝ) (l : V) : ℝ :=
  ∑ k ∈ inN D l, w k * max 0 (1 - g l k)

/-- Within-column threshold-1 expensive excess `E_l⁻ = ∑_{k ∈ I_l} w_k max(0, g_{lk} - 1)`. -/
def colExcess (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (g : V → V → ℝ) (l : V) : ℝ :=
  ∑ k ∈ inN D l, w k * max 0 (g l k - 1)

/-- Within-row threshold-1 straddle `S_i⁺ = min(L_i⁺, E_i⁺)` (vanishes iff row `i` stays on one side of `1`). -/
def rowStraddle (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (i : V) : ℝ :=
  min (rowLoss D w h i) (rowExcess D w h i)

/-- Within-column threshold-1 straddle `S_l⁻ = min(L_l⁻, E_l⁻)`. -/
def colStraddle (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (g : V → V → ℝ) (l : V) : ℝ :=
  min (colLoss D w g l) (colExcess D w g l)

private lemma vertex_partition_2free_local (hf2 : IsQFree D 2) (w : V → ℝ) (v : V) :
    w v + inLoad D w v + outLoad D w v + nonEdgeLoad D w v = ∑ i : V, w i := by
  have hdisj1 : Disjoint ({v} : Finset V) (inN D v) := by
    simp only [disjoint_singleton_left, mem_inN]
    exact fun h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hdisj2 : Disjoint ({v} ∪ inN D v) (outN D v) := by
    rw [disjoint_left]
    intro u hu1 hu2
    rcases mem_union.mp hu1 with hv | hin
    · rw [mem_singleton.mp hv] at hu2
      exact hf2 1 (by omega) (by omega) v ⟨v, mem_outN.mp hu2, rfl⟩
    · exact hf2 2 (by omega) (by omega) v ⟨u, mem_outN.mp hu2, ⟨v, mem_inN.mp hin, rfl⟩⟩
  have hne_eq : nonEdgeLoad D w v =
      ∑ u ∈ univ \ (({v} ∪ inN D v) ∪ outN D v), w u := by
    unfold nonEdgeLoad
    rw [sdiff_eq_filter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [mem_union, mem_singleton, mem_inN, mem_outN, not_or]
    by_cases h1 : v = u <;> by_cases h2 : D u v <;> by_cases h3 : D v u <;>
      simp [h1, Ne.symm, h2, h3]
  rw [hne_eq]
  have htot := sum_sdiff (subset_univ (({v} ∪ inN D v) ∪ outN D v)) (f := w)
  rw [sum_union hdisj2, sum_union hdisj1, sum_singleton] at htot
  unfold inLoad outLoad
  linarith

private lemma pointwise_imbalance_bound (δ : ℝ) :
    (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * max 0 (2 * δ + 1) - max 0 (-δ - 1) - (4 / 3 : ℝ) * δ := by
  by_cases h1 : 0 ≤ 2 * δ + 1
  · have h2 : -δ - 1 ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_left h2]
    linarith
  · push Not at h1
    rw [max_eq_left h1.le]
    by_cases h2 : 0 ≤ -δ - 1
    · rw [max_eq_right h2]; linarith
    · push Not at h2; rw [max_eq_left h2.le]; linarith

/-- **Theorem M10 (Exact Within-Row Straddle Obstruction):**
On any 2-free digraph with shifted equalizer `w_i + 3 w(O_i) = W + 1`, genuine `CutBasePrices D w w h g`,
row/column budgets `≤ E_i`, and `price_floor` (`2/3 ≤ h_{kl}`):
`(2/3) W + (2/3) ∑ w_l S_l⁻ + ∑ w_k w_l (h_{kl} - 2/3) (1 - g_{lk})₊ ≤ ∑ w_i S_i⁺`. -/
theorem straddle_obstruction_with_floor (hf2 : IsQFree D 2)
    {w : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D w w h g)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D w k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, w k * g l k) ≤ nonEdgeLoad D w l) :
    (2 / 3 : ℝ) * (∑ j : V, w j) +
    (2 / 3 : ℝ) * (∑ l : V, w l * colStraddle D w g l) +
    (∑ k : V, ∑ l ∈ outN D k, w k * w l * (h k l - 2 / 3) * max 0 (1 - g l k)) ≤
      ∑ i : V, w i * rowStraddle D w h i := by
  have hhinge := reciprocal_hinge_le H zero_lt_one
  -- Rewrite hinge LHS as `(2/3) ∑ w_l L_l⁻ + ∑ w_k w_l (h - 2/3) (1 - g)₊` and RHS as `∑ w_i E_i⁺`.
  have hLHS_split :
      (∑ k : V, ∑ l ∈ outN D k, w k * w l * h k l * max 0 (1 - 1 * g l k)) =
      (2 / 3 : ℝ) * (∑ l : V, w l * colLoss D w g l) +
      (∑ k : V, ∑ l ∈ outN D k, w k * w l * (h k l - 2 / 3) * max 0 (1 - g l k)) := by
    have hcol_swap : (∑ l : V, w l * colLoss D w g l) =
        ∑ k : V, ∑ l ∈ outN D k, w k * w l * max 0 (1 - g l k) := by
      unfold colLoss
      simp_rw [inN, outN, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      by_cases hkl : D k l
      · simp [hkl]; ring
      · simp [hkl]
    rw [hcol_swap, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by simp only [one_mul]; ring
  have hRHS_eq :
      (∑ k : V, ∑ l ∈ outN D k, w k * w l * max 0 (h k l - 1)) =
      ∑ i : V, w i * rowExcess D w h i := by
    refine sum_congr rfl fun i _ => ?_
    unfold rowExcess; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  -- Pointwise decompositions from `E_i = 2 O_i - I_i - 1`:
  -- `L_i⁺ - E_i⁺ ≥ δ_i + 1` ⇒ `E_i⁺ ≤ max(0, -δ_i - 1) + S_i⁺`
  -- `L_l⁻ - E_l⁻ ≥ 2 δ_l + 1` ⇒ `L_l⁻ ≥ max(0, 2 δ_l + 1) + S_l⁻`
  have hrow_diff : ∀ i : V,
      inLoad D w i - outLoad D w i + 1 ≤ rowLoss D w h i - rowExcess D w h i := by
    intro i
    have hpart := vertex_partition_2free_local hf2 w i
    have hE : nonEdgeLoad D w i = 2 * outLoad D w i - inLoad D w i - 1 := by linarith [hw i]
    have hdiff : rowLoss D w h i - rowExcess D w h i =
        outLoad D w i - ∑ j ∈ outN D i, w j * h i j := by
      unfold rowLoss rowExcess outLoad
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := pos_sub_neg_one (h i j)
      linarith [show w j * max 0 (1 - h i j) - w j * max 0 (h i j - 1) =
        w j * (1 - h i j) by rw [← mul_sub]; congr 1; linarith]
    linarith [hcap_f i]
  have hcol_diff : ∀ l : V,
      2 * (inLoad D w l - outLoad D w l) + 1 ≤ colLoss D w g l - colExcess D w g l := by
    intro l
    have hpart := vertex_partition_2free_local hf2 w l
    have hE : nonEdgeLoad D w l = 2 * outLoad D w l - inLoad D w l - 1 := by linarith [hw l]
    have hdiff : colLoss D w g l - colExcess D w g l =
        inLoad D w l - ∑ k ∈ inN D l, w k * g l k := by
      unfold colLoss colExcess inLoad
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have := pos_sub_neg_one (g l k)
      linarith [show w k * max 0 (1 - g l k) - w k * max 0 (g l k - 1) =
        w k * (1 - g l k) by rw [← mul_sub]; congr 1; linarith]
    linarith [hcap_b l]
  have hE_le : ∀ i : V,
      rowExcess D w h i ≤ max 0 (-(inLoad D w i - outLoad D w i) - 1) + rowStraddle D w h i := by
    intro i
    have hd := hrow_diff i
    unfold rowStraddle
    rcases le_total (rowLoss D w h i) (rowExcess D w h i) with hle | hle
    · rw [min_eq_left hle]
      have : rowExcess D w h i - rowLoss D w h i ≤ -(inLoad D w i - outLoad D w i) - 1 := by linarith
      linarith [le_max_right (0 : ℝ) (-(inLoad D w i - outLoad D w i) - 1)]
    · rw [min_eq_right hle]
      linarith [le_max_left (0 : ℝ) (-(inLoad D w i - outLoad D w i) - 1)]
  have hL_ge : ∀ l : V,
      max 0 (2 * (inLoad D w l - outLoad D w l) + 1) + colStraddle D w g l ≤ colLoss D w g l := by
    intro l
    have hd := hcol_diff l
    unfold colStraddle
    rcases le_total (colLoss D w g l) (colExcess D w g l) with hle | hle
    · rw [min_eq_left hle]
      have : 2 * (inLoad D w l - outLoad D w l) + 1 ≤ 0 := by linarith
      rw [max_eq_left this]; linarith
    · rw [min_eq_right hle]
      rcases le_total (0 : ℝ) (2 * (inLoad D w l - outLoad D w l) + 1) with h0 | h0
      · rw [max_eq_right h0]; linarith
      · rw [max_eq_left h0]; linarith
  -- Sum the pointwise imbalance bound weighted by `w i`, using `∑ w_i (I_i - O_i) = 0`.
  have hcancel : (∑ i : V, w i * (inLoad D w i - outLoad D w i)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    linarith [sum_mul_inLoad_eq_outLoad D w w]
  have hpt_sum :
      (2 / 3 : ℝ) * (∑ i : V, w i) +
      (2 / 3 : ℝ) * (∑ i : V, w i * colStraddle D w g i) -
      (∑ i : V, w i * rowStraddle D w h i) ≤
      (2 / 3 : ℝ) * (∑ i : V, w i * colLoss D w g i) -
      (∑ i : V, w i * rowExcess D w h i) := by
    have h1 : ∀ i : V,
        w i * ((2 / 3 : ℝ) + (2 / 3 : ℝ) * colStraddle D w g i - rowStraddle D w h i) ≤
        w i * ((2 / 3 : ℝ) * colLoss D w g i - rowExcess D w h i -
          (4 / 3 : ℝ) * (inLoad D w i - outLoad D w i)) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (H.a_pos i).le
      have hpb := pointwise_imbalance_bound (inLoad D w i - outLoad D w i)
      linarith [hE_le i, hL_ge i]
    have hsum1 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    have hLrew :
        (∑ i : V, w i * ((2 / 3 : ℝ) + (2 / 3 : ℝ) * colStraddle D w g i - rowStraddle D w h i)) =
        (2 / 3 : ℝ) * (∑ i : V, w i) +
        (2 / 3 : ℝ) * (∑ i : V, w i * colStraddle D w g i) -
        (∑ i : V, w i * rowStraddle D w h i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hRrew :
        (∑ i : V, w i * ((2 / 3 : ℝ) * colLoss D w g i - rowExcess D w h i -
          (4 / 3 : ℝ) * (inLoad D w i - outLoad D w i))) =
        (2 / 3 : ℝ) * (∑ i : V, w i * colLoss D w g i) -
        (∑ i : V, w i * rowExcess D w h i) -
        (4 / 3 : ℝ) * (∑ i : V, w i * (inLoad D w i - outLoad D w i)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hLrew, hRrew, hcancel, mul_zero, sub_zero] at hsum1
    exact hsum1
  linarith

/-- **Theorem M10 (Unconditional Monotone-Row Closure):**
No nonempty 2-free shifted-equalizer counterexample with genuine `CutBasePrices` and `price_floor`
(`2/3 ≤ h_{kl}`) can have non-straddling forward rows (`∀ i, rowStraddle D w h i = 0`, in
particular any row-constant cut prices). -/
theorem no_monotone_row_cutPrices [Nonempty V] (hf2 : IsQFree D 2)
    {w : V → ℝ} {h g : V → V → ℝ} (H : CutBasePrices D w w h g)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hfloor : ∀ k l, D k l → (2 / 3 : ℝ) ≤ h k l)
    (hcap_f : ∀ k, (∑ l ∈ outN D k, w l * h k l) ≤ nonEdgeLoad D w k)
    (hcap_b : ∀ l, (∑ k ∈ inN D l, w k * g l k) ≤ nonEdgeLoad D w l)
    (hmono : ∀ i : V, rowStraddle D w h i = 0) : False := by
  have hobs := straddle_obstruction_with_floor hf2 H hw hcap_f hcap_b
  have hRHS0 : (∑ i : V, w i * rowStraddle D w h i) = 0 :=
    sum_eq_zero fun i _ => by rw [hmono i, mul_zero]
  have hS_nn : 0 ≤ ∑ l : V, w l * colStraddle D w g l := by
    refine sum_nonneg fun l _ => mul_nonneg (H.a_pos l).le ?_
    unfold colStraddle colLoss colExcess
    exact le_min
      (sum_nonneg fun k _ => mul_nonneg (H.a_pos k).le (le_max_left _ _))
      (sum_nonneg fun k _ => mul_nonneg (H.a_pos k).le (le_max_left _ _))
  have hfl_nn : 0 ≤ ∑ k : V, ∑ l ∈ outN D k, w k * w l * (h k l - 2 / 3) * max 0 (1 - g l k) := by
    refine sum_nonneg fun k _ => sum_nonneg fun l hl => ?_
    have h1 : 0 ≤ h k l - 2 / 3 := sub_nonneg.mpr (hfloor k l (mem_outN.mp hl))
    exact mul_nonneg (mul_nonneg (mul_nonneg (H.a_pos k).le (H.a_pos l).le) h1) (le_max_left _ _)
  have hW_pos : 0 < ∑ j : V, w j := sum_pos (fun j _ => H.a_pos j) univ_nonempty
  linarith

/-! ### Part 4: Theorem M6 — Two-Equalizer Seymour–Fisher Separation (`‖w - v‖₁ ≥ 2`) -/

/-- **Theorem M6 (Part A — Exact Seymour–Fisher Separation Functional):**
For every 2-free digraph with forward and reverse shifted equalizers `(w, v)` (`w, v > 0`) and
every forward Seymour–Fisher distribution `y ∈ 𝒮⁺(D)` (`y ∈ Δ_V`, `Aᵀ y ≤ E y`),
`1 / 2 ≤ ∑_i (w_i - v_i) (y(I_i) + y_i / 3)`. -/
theorem twoEqualizer_seymourFisher_gap (hf2 : IsQFree D 2) {w v y : V → ℝ}
    (hv_pos : ∀ i, 0 ≤ v i)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1)
    (hys : ∑ i : V, y i = 1)
    (hsey : ∀ i : V, inLoad D y i ≤ nonEdgeLoad D y i) :
    (1 / 2 : ℝ) ≤ ∑ i : V, (w i - v i) * (inLoad D y i + y i / 3) := by
  have hW : (∑ j : V, v j) = ∑ j : V, w j := twoEqualizer_sum_eq hw hv
  set W := ∑ j : V, w j
  have hw_eval : (∑ i : V, w i * (inLoad D y i + y i / 3)) = (W + 1) / 3 := by
    have h1 : (∑ i : V, w i * (inLoad D y i + y i / 3)) =
        (∑ i : V, w i * inLoad D y i) + (∑ i : V, y i * w i) / 3 := by
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, sum_mul_inLoad_eq_outLoad D y w]
    have h2 : (∑ i : V, y i * (w i + 3 * outLoad D w i)) = W + 1 := by
      calc
        (∑ i : V, y i * (w i + 3 * outLoad D w i)) = ∑ i : V, y i * (W + 1) :=
          sum_congr rfl fun i _ => by rw [hw i]
        _ = (∑ i : V, y i) * (W + 1) := by rw [← sum_mul]
        _ = W + 1 := by rw [hys, one_mul]
    have h3 : (∑ i : V, y i * (w i + 3 * outLoad D w i)) =
        (∑ i : V, y i * w i) + 3 * (∑ i : V, y i * outLoad D w i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hv_eval : (∑ i : V, v i * (inLoad D y i + y i / 3)) ≤ (W - 1 / 2) / 3 := by
    have hpt : ∀ i : V, v i * (y i + 2 * inLoad D y i + outLoad D y i) ≤ v i := by
      intro i
      have hpart := vertex_partition_2free_local hf2 y i
      have hle : y i + 2 * inLoad D y i + outLoad D y i ≤ 1 := by linarith [hsey i, hys]
      simpa using mul_le_mul_of_nonneg_left hle (hv_pos i)
    have hsum_v : (∑ i : V, v i * y i) + 2 * (∑ i : V, v i * inLoad D y i) +
        (∑ i : V, v i * outLoad D y i) ≤ W := by
      have h1 := sum_le_sum fun i (_ : i ∈ univ) => hpt i
      have hL : (∑ i : V, v i * (y i + 2 * inLoad D y i + outLoad D y i)) =
          (∑ i : V, v i * y i) + 2 * (∑ i : V, v i * inLoad D y i) +
          (∑ i : V, v i * outLoad D y i) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith [hW]
    have hvAy : (∑ i : V, v i * outLoad D y i) = (W + 1 - ∑ i : V, v i * y i) / 3 := by
      rw [← sum_mul_inLoad_eq_outLoad D v y]
      have h2 : (∑ i : V, y i * (v i + 3 * inLoad D v i)) = W + 1 := by
        calc
          (∑ i : V, y i * (v i + 3 * inLoad D v i)) = ∑ i : V, y i * (W + 1) :=
            sum_congr rfl fun i _ => by rw [hv i, hW]
          _ = (∑ i : V, y i) * (W + 1) := by rw [← sum_mul]
          _ = W + 1 := by rw [hys, one_mul]
      have h3 : (∑ i : V, y i * (v i + 3 * inLoad D v i)) =
          (∑ i : V, v i * y i) + 3 * (∑ i : V, y i * inLoad D v i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    have hrew : (∑ i : V, v i * (inLoad D y i + y i / 3)) =
        (∑ i : V, v i * inLoad D y i) + (∑ i : V, v i * y i) / 3 := by
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hsub : (∑ i : V, (w i - v i) * (inLoad D y i + y i / 3)) =
      (∑ i : V, w i * (inLoad D y i + y i / 3)) -
      (∑ i : V, v i * (inLoad D y i + y i / 3)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- **Theorem M6 (Part B — Unconditional `L¹` Separation `‖w - v‖₁ ≥ 2`):**
Every finite nonempty 3-free digraph with forward and reverse shifted equalizers `(w, v)` (`v ≥ 0`)
obeys `2 ≤ ∑_i |w_i - v_i|` (using `seymourFisher_forward` unconditionally). -/
theorem twoEqualizer_l1_ge_two [Nonempty V] (hf3 : IsQFree D 3) {w v : V → ℝ}
    (hv_pos : ∀ i, 0 ≤ v i)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1) :
    (2 : ℝ) ≤ ∑ i : V, |w i - v i| := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  obtain ⟨y, hy, hys, hsey⟩ := seymourFisher_forward hf3
  have hgap := twoEqualizer_seymourFisher_gap hf2 hv_pos hw hv hys hsey
  have hW : (∑ j : V, v j) = ∑ j : V, w j := twoEqualizer_sum_eq hw hv
  have hzero : (∑ i : V, (w i - v i) * (1 / 4 : ℝ)) = 0 := by
    rw [← sum_mul, sum_sub_distrib, hW, sub_self, zero_mul]
  have hbound : ∀ i : V,
      (w i - v i) * (inLoad D y i + y i / 3 - 1 / 4) ≤ |w i - v i| * (1 / 4 : ℝ) := by
    intro i
    have hpart := vertex_partition_2free_local hf2 y i
    have hout_nn : 0 ≤ outLoad D y i := sum_nonneg fun j _ => hy j
    have hin_nn : 0 ≤ inLoad D y i := sum_nonneg fun j _ => hy j
    have hf_lo : 0 ≤ inLoad D y i + y i / 3 := by linarith [hy i]
    have hf_hi : inLoad D y i + y i / 3 ≤ 1 / 2 := by linarith [hsey i, hys, hy i]
    have habs : |inLoad D y i + y i / 3 - 1 / 4| ≤ 1 / 4 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hle1 : (w i - v i) * (inLoad D y i + y i / 3 - 1 / 4) ≤
        |(w i - v i) * (inLoad D y i + y i / 3 - 1 / 4)| := le_abs_self _
    rw [abs_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left habs (abs_nonneg _))
  have hsum_le := sum_le_sum fun i (_ : i ∈ univ) => hbound i
  have hL : (∑ i : V, (w i - v i) * (inLoad D y i + y i / 3 - 1 / 4)) =
      (∑ i : V, (w i - v i) * (inLoad D y i + y i / 3)) -
      (∑ i : V, (w i - v i) * (1 / 4 : ℝ)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hL, hzero, sub_zero, ← sum_mul] at hsum_le
  linarith

/-- Immediate 1-line corollary of `twoEqualizer_l1_ge_two`: no nonempty 3-free digraph admits a
self-dual (`w = v ≥ 0`) shifted equalizer (in particular no `w`-Eulerian `ShiftFirst D 3`). -/
theorem no_selfDual_shiftEqualizer [Nonempty V] (hf3 : IsQFree D 3) {w : V → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_f : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hw_r : ∀ i, w i + 3 * inLoad D w i = (∑ j : V, w j) + 1) : False := by
  have h := twoEqualizer_l1_ge_two hf3 hw_nn hw_f hw_r
  simp at h
  linarith

/-! ### Part 5: Theorem M11 — Exact Cheap-Set Saturation Law -/

/-- The 2-step reach of a subset `X ⊆ O_i` inside the non-edge set `E_i` of `i`:
`R_i⁺(X) = {z ∈ E_i : ∃ x ∈ X, D x z}`. -/
def reachInNonEdge (D : V → V → Prop) [DecidableRel D] (i : V) (X : Finset V) : Finset V :=
  univ.filter fun z => z ≠ i ∧ ¬ D i z ∧ ¬ D z i ∧ ∃ x ∈ X, D x z

/-- **Theorem M11 (Exact Cheap-Set Saturation Identity):**
On any 3-free digraph with shifted equalizer `w_i + 3 w(O_i) = W + 1`, for any vertex `i`, any
subset `X ⊆ O_i`, any sink subset `U ⊆ X` (no arcs from `U` to `X \ U`), and every `u ∈ U`,
writing `X̄ = O_i \ X` and `R = R_i⁺(X)`:
`w_i + 3 (w(X) - w(R)) + 3 w(X̄ \ O_u) + 3 w(R \ O_u) = w_u + 3 w(O_u ∩ U)`.
Applying vertex-minimality `w_u + 3 w(O_u ∩ U) ≤ w(U)` (from `ShiftFirst D 3` on `U ⊆ O_i ⊂neq V`)
strictly refines `CutPrices.terminal` by exposing the exact slack `3 w(X̄ \ O_u) + 3 w(R \ O_u)`. -/
theorem cheapSet_saturation_identity (hf3 : IsQFree D 3) {w : V → ℝ}
    (hw : ∀ j, w j + 3 * outLoad D w j = (∑ v : V, w v) + 1)
    {i u : V} {X U : Finset V}
    (hX : X ⊆ outN D i) (hU : U ⊆ X) (hu : u ∈ U)
    (hsink : ∀ x ∈ U, ∀ y ∈ X, D x y → y ∈ U) :
    let R := reachInNonEdge D i X
    let Xc := outN D i \ X
    w i + 3 * ((∑ j ∈ X, w j) - ∑ z ∈ R, w z) +
      3 * (∑ j ∈ Xc \ outN D u, w j) + 3 * (∑ z ∈ R \ outN D u, w z) =
    w u + 3 * (∑ j ∈ outN D u ∩ U, w j) := by
  intro R Xc
  have huX : u ∈ X := hU hu
  have hiu : D i u := mem_outN.mp (hX huX)
  -- In a 3-free digraph, every `z ∈ O_u` lies in `O_i` or in `R = R_i⁺(X)`.
  have hOu_sub : outN D u ⊆ outN D i ∪ R := by
    intro z hz
    have huz : D u z := mem_outN.mp hz
    by_cases hiz : D i z
    · exact mem_union_left R (mem_outN.mpr hiz)
    · refine mem_union_right (outN D i) ?_
      dsimp only [R, reachInNonEdge]
      rw [mem_filter]
      refine ⟨mem_univ z, ?_, hiz, ?_, ⟨u, huX, huz⟩⟩
      · intro hzi; subst hzi
        exact hf3 2 (by omega) (by omega) z ⟨u, hiu, ⟨z, huz, rfl⟩⟩
      · intro hzi
        exact hf3 3 (by omega) (by omega) i ⟨u, hiu, ⟨z, huz, ⟨i, hzi, rfl⟩⟩⟩
  have hdisj_Oi_R : Disjoint (outN D i) R := by
    rw [disjoint_left]
    intro z hzO hzR
    exact (mem_filter.mp hzR).2.2.1 (mem_outN.mp hzO)
  have hOu_split : outN D u = (outN D u ∩ U) ∪ (outN D u ∩ Xc) ∪ (outN D u ∩ R) := by
    ext z
    simp only [mem_union, mem_inter]
    constructor
    · intro hz
      rcases mem_union.mp (hOu_sub hz) with hzO | hzR
      · by_cases hzX : z ∈ X
        · exact Or.inl (Or.inl ⟨hz, hsink u hu z hzX (mem_outN.mp hz)⟩)
        · exact Or.inl (Or.inr ⟨hz, mem_sdiff.mpr ⟨hzO, hzX⟩⟩)
      · exact Or.inr ⟨hz, hzR⟩
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  have hd1 : Disjoint (outN D u ∩ U) (outN D u ∩ Xc) := by
    rw [disjoint_left]
    intro z hz1 hz2
    exact (mem_sdiff.mp (mem_inter.mp hz2).2).2 (hU (mem_inter.mp hz1).2)
  have hd2 : Disjoint ((outN D u ∩ U) ∪ (outN D u ∩ Xc)) (outN D u ∩ R) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have hzR : z ∈ R := (mem_inter.mp hz2).2
    rcases mem_union.mp hz1 with h1 | h2
    · exact disjoint_left.mp hdisj_Oi_R (hX (hU (mem_inter.mp h1).2)) hzR
    · exact disjoint_left.mp hdisj_Oi_R (mem_sdiff.mp (mem_inter.mp h2).2).1 hzR
  have hOu_sum : outLoad D w u =
      (∑ j ∈ outN D u ∩ U, w j) + (∑ j ∈ outN D u ∩ Xc, w j) + (∑ z ∈ outN D u ∩ R, w z) := by
    conv_lhs => unfold outLoad; rw [hOu_split, sum_union hd2, sum_union hd1]
  have hOi_sum : outLoad D w i = (∑ j ∈ X, w j) + ∑ j ∈ Xc, w j := by
    unfold outLoad
    have := sum_sdiff hX (f := w)
    linarith
  have hXc_sum : (∑ j ∈ Xc \ outN D u, w j) + (∑ j ∈ outN D u ∩ Xc, w j) = ∑ j ∈ Xc, w j := by
    have := sum_inter_add_sum_sdiff Xc (outN D u) w
    rw [inter_comm] at this
    linarith
  have hR_sum : (∑ z ∈ R \ outN D u, w z) + (∑ z ∈ outN D u ∩ R, w z) = ∑ z ∈ R, w z := by
    have := sum_inter_add_sum_sdiff R (outN D u) w
    rw [inter_comm] at this
    linarith
  have heq_iw : w i + 3 * outLoad D w i = w u + 3 * outLoad D w u := by linarith [hw i, hw u]
  linarith

/-- **Theorem M11 (Cheap-Set Saturation Inequality):**
Combining `cheapSet_saturation_identity` with vertex-minimality `w_u + 3 w(O_u ∩ U) ≤ w(U)` on a
sink subset `U ⊆ X ⊆ O_i` yields
`w_i + 3 (w(X) - w(R_i⁺(X))) + 3 w((O_i \ X) \ O_u) + 3 w(R_i⁺(X) \ O_u) ≤ w(U)`. -/
theorem cheapSet_saturation_bound (hf3 : IsQFree D 3) {w : V → ℝ}
    (hw : ∀ j, w j + 3 * outLoad D w j = (∑ v : V, w v) + 1)
    {i u : V} {X U : Finset V}
    (hX : X ⊆ outN D i) (hU : U ⊆ X) (hu : u ∈ U)
    (hsink : ∀ x ∈ U, ∀ y ∈ X, D x y → y ∈ U)
    (hmin : w u + 3 * (∑ j ∈ outN D u ∩ U, w j) ≤ ∑ j ∈ U, w j) :
    let R := reachInNonEdge D i X
    let Xc := outN D i \ X
    w i + 3 * ((∑ j ∈ X, w j) - ∑ z ∈ R, w z) +
      3 * (∑ j ∈ Xc \ outN D u, w j) + 3 * (∑ z ∈ R \ outN D u, w z) ≤
    ∑ j ∈ U, w j := by
  have hid := cheapSet_saturation_identity hf3 hw hX hU hu hsink
  linarith

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
/-- **Theorem M11 (In-Neighbor Exclusion for Tight Cheap-Set Saturation):**
In a 3-free digraph, no in-neighbor of `u` can lie in `O_u` or be reached in one step from `O_u`.
Hence whenever `u ∈ X` dominates `(O_i \ X) ∪ R_i⁺(X)`, `I_u` is disjoint from `R_i⁺(O_i)`. -/
theorem cheapSet_inN_avoids_twoStep (hf3 : IsQFree D 3) {u y z : V}
    (huy : D u y) (hyz : D y z) : ¬ D z u :=
  fun hzu => hf3 3 (by omega) (by omega) u ⟨y, huy, ⟨z, hyz, ⟨u, hzu, rfl⟩⟩⟩

end

end LeanCH.DirectCapstone
