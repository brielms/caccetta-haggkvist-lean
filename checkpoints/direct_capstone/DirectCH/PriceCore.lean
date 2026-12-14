import checkpoints.direct_capstone.DirectCH.EchoLiteral
import checkpoints.direct_capstone.DirectCH.MultiResidualBCCT

/-! # `PriceCore` — Continuous-Price Layer-Cake Credit, 4-Free Core `D_{<1}`,
Eulerian / 2-Block `CH(3)`, and Harmonic-Mean Split Admissibility

This module bridges the two-weight coverage-price framework (`EchoLiteral` / `EchoMixed` /
`SquarePrice`) with `MultiResidualBCCT`, establishing four unconditional structural theorems for
every 3-free digraph:

1. **Two-Weight `EC / CE` Layer-Cake Credit (`ec_layerCake_credit`, `ec_credit_global`) &
   Continuous `K = ∅` Lemma (`both_quote_gt_one_forces_ce`):**
   For arbitrary positive weights `(w, v)`, arbitrary coverage prices `(h, g)`, every vertex `i`,
   and every threshold `τ > 0`, every `EC` arc (`h i j > τ`, `g j i < τ`) pays an exact
   quadratic credit into the `< 1/τ, < τ` positive diagonal quadrant:
   `∑_{j ∈ O_i, τ < h i j} v j * (h i j / τ - 1) * max 0 (τ - g j i)
      ≤ ∑_{k ∈ Z_i, p i k < 1/τ} w k * (1/τ - p i k) * max 0 (τ - p k i)`.
   Moreover, any diagonal `(i, k)` with both `p i k > 1` and `p k i > 1` forces both witness arcs
   to be `CE` arcs (`h < 1 < g`).

2. **Universal 4-Free Core `D_{<1}` (`cheapCore_fourFree`, `cheapCore_threeFold_seymour`) &
   Cheap-2-Path Exclusion (`cheap_twoStep_disjoint_backHigh`):**
   The subgraph `cheapCore D h g := fun i j => D i j ∧ h i j * g j i < 1` is unconditionally
   4-free on every 3-free digraph, unlocking `MultiResidualBCCT` (`k = 3`, weighted 3-fold
   Seymour) directly on `cheapCore D h g` for arbitrary nonnegative weights.

3. **Unconditional Eulerian & Equitable 2-Block Non-Eulerian `CH(3)`
   (`weighted_CH3_of_eulerian`, `literal_CH3_of_eulerian`, `weighted_CH3_of_equitable_twoBlock`):**
   Weighted `SNC` (`MultiResidualBCCT`, `k = 2`) proves weighted and literal `CH(3)` on every
   Eulerian 3-free digraph (`outLoad ≤ inLoad`) in a few lines, and a `2 × 2` Z-matrix
   determinant sign argument extends this to every equitable 2-block non-Eulerian 3-free digraph.

4. **Harmonic-Mean Admissible Split (`harmonicWeight`, `harmonic_laws_exist`,
   `literal_CH3_of_harmonic_split`):**
   For every minimal shifted failure `ShiftFirst D 3` with equalizers `(u, w)`, the harmonic-mean
   weight `H i := 2 * u i * w i / (u i + w i)` yields unconditionally admissible split changes
   `x = u - H`, `y = w - H` (making the minus side single-weight `(H, H)`), wiring straight into
   `EchoLiteral.literal_CH3_of_split_prices`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone.PriceCore

open Finset
open scoped BigOperators Classical
open PathPrune Duplex SquareRate DiagonalRepair UnitLoads

noncomputable section

/-! ### Part 1: Two-Weight `EC / CE` Layer-Cake Credit & Continuous `K = ∅` Lemma -/

/-- Reverse-price upper bound on every 2-path `i → j → k` into `Z_i`, matching `EchoMixed`. -/
lemma quote_le_revPrice {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    {i j k : V} (ij : j ∈ outN D i) (jk : D j k) :
    quote D h k i ≤ g j i := by
  rcases quote_cases D h k i with zero | ⟨l, kl, li, eq⟩
  · rw [zero]
    exact (G j).nn i
  have rel := SquareRate.reciprocal pw pv H G (i := k) (l := j) (by
    intro x y kx jy xy
    have yj := flip_mem.mp jy
    have u := arc_corners free k x y j kx yj xy jk
    exact ⟨Cost.gap_symm _ _ _ u.1, mem_filter.mpr ⟨Cost.gap_symm _ _ _ u.2,
      ⟨k, jk, x, mem_arrows.mp kx, rfl⟩, ⟨y, xy, j, mem_arrows.mp yj, rfl⟩⟩⟩)
    (mem_arrows.mpr (mem_outN.mp kl)) (flip_mem.mpr (mem_arrows.mpr (mem_outN.mp ij))) li
  have hp : 0 < h k l := ((H k).nn l).lt_of_ne (by
    intro e
    rw [← e, zero_mul] at rel
    norm_num at rel)
  rw [eq, div_le_iff₀ hp, mul_comm]
  exact rel

/-- **Universal Continuous-Price Two-Weight `EC` Layer-Cake Credit (Row-Wise):**
    For every 3-free digraph `D`, positive weights `w, v`, forward prices `h > 0`, reverse
    prices `g`, vertex `i`, and threshold `τ > 0`, every `EC` arc (`h i j > τ`, `g j i < τ`)
    credits `(h i j / τ - 1) * (τ - g j i)` directly into the `(p i k < 1/τ, p k i < τ)`
    positive quadrant. -/
theorem ec_layerCake_credit {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    (i : V) {τ : ℝ} (hτ : 0 < τ) :
    ∑ j ∈ (outN D i).filter (fun j => τ < h i j),
        v j * (h i j / τ - 1) * max 0 (τ - g j i) ≤
      ∑ k ∈ (rowSet (gaps D) i).filter (fun k => quote D h i k < 1 / τ),
        w k * (1 / τ - quote D h i k) * max 0 (τ - quote D h k i) := by
  let X := outN D i
  let Xhigh := X.filter (fun j => τ < h i j)
  let levels := Xhigh.image (h i)
  let Tlt (L : ℝ) := X.filter (fun j => h i j < L)
  let Teq (L : ℝ) := X.filter (fun j => h i j = L)
  let U (L : ℝ) := reached D i (Tlt L ∪ Teq L) \ reached D i (Tlt L)
  have row := H i
  rw [arcs_row] at row
  have subm := SquareRate.cost_submodular D (gaps D) (fun k => (pw k).le) i
  -- Step 1: On each level `L ∈ levels`, `quote D h i k = 1 / L` for all `k ∈ U L`.
  have quote_on_U : ∀ L ∈ levels, ∀ k ∈ U L, quote D h i k = 1 / L := by
    intro L hL k hk
    have hLpos : 0 < L := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hL
      exact hτ.trans (mem_filter.mp hj).2
    obtain ⟨hk_in, hk_out⟩ := mem_sdiff.mp hk
    obtain ⟨hgap, j0, hj0_u, hj0k⟩ := reach_mem.mp hk_in
    have hj0_eq : j0 ∈ Teq L := by
      rcases mem_union.mp hj0_u with hlt | heq
      · exact (hk_out (reach_mem.mpr ⟨hgap, j0, hlt, hj0k⟩)).elim
      · exact heq
    have hj0X : j0 ∈ X := (mem_filter.mp hj0_eq).1
    have hge : 1 / L ≤ quote D h i k := by
      rw [← (mem_filter.mp hj0_eq).2]
      exact low_quote hj0X hj0k
    have hle : quote D h i k ≤ 1 / L := by
      rcases quote_cases D h i k with hzero | ⟨j1, hj1X, hj1k, hqeq⟩
      · rw [hzero]
        exact one_div_nonneg.mpr hLpos.le
      · rw [hqeq]
        have hLle : L ≤ h i j1 := by
          by_contra hlt
          push Not at hlt
          exact hk_out (reach_mem.mpr ⟨hgap, j1, mem_filter.mpr ⟨hj1X, hlt⟩, hj1k⟩)
        exact one_div_le_one_div_of_le hLpos hLle
    exact le_antisymm hle hge
  -- Step 2: Per-level transfer inequality.
  have level_bound : ∀ L ∈ levels,
      ∑ j ∈ Teq L, v j * (h i j / τ - 1) * max 0 (τ - g j i) ≤
        ∑ k ∈ U L, w k * (1 / τ - quote D h i k) * max 0 (τ - quote D h k i) := by
    intro L hL
    have hτL : τ < L := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hL
      exact (mem_filter.mp hj).2
    have hLpos : 0 < L := hτ.trans hτL
    have hcoeff_pos : 0 ≤ 1 / τ - 1 / L :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hτ hτL.le)
    have htr :
        ∑ j ∈ Teq L, (v j * h i j) * max 0 (τ - g j i) ≤
          ∑ k ∈ U L, w k * max 0 (τ - quote D h k i) := by
      refine transfer
        (fun j hj => mul_nonneg (pv j).le (pos i j (mem_filter.mp hj).1).le)
        (fun k _ => (pw k).le)
        (fun _ _ => le_max_left _ _)
        (fun _ _ => le_max_left _ _) ?_
      intro S hS
      have hdisj : Disjoint (Tlt L) S := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 : h i j < L := (mem_filter.mp hj1).2
        have h2 : h i j = L := (mem_filter.mp (hS hj2)).2
        linarith
      have hsuf : ∑ j ∈ Tlt L, v j * h i j = ∑ k ∈ reached D i (Tlt L), w k := by
        have m := row.suffix pv (by simp [SquareRate.cost, targets]) subm L
        dsimp only at m
        rw [SquareRate.cost, reach_eq] at m
        exact m
      have hdom : ∑ j ∈ Tlt L ∪ S, v j * h i j ≤ ∑ k ∈ reached D i (Tlt L ∪ S), w k := by
        have hsub : Tlt L ∪ S ⊆ X :=
          union_subset (filter_subset _ _) (hS.trans (filter_subset _ _))
        have hd := row.dominated pv subm hsub
        rw [SquareRate.cost, reach_eq] at hd
        exact hd
      have hreach_sub : reached D i (Tlt L) ⊆ reached D i (Tlt L ∪ S) := by
        intro k hk
        obtain ⟨hgap, j, hj, jk⟩ := reach_mem.mp hk
        exact reach_mem.mpr ⟨hgap, j, mem_union_left _ hj, jk⟩
      have hdiff_sub :
          reached D i (Tlt L ∪ S) \ reached D i (Tlt L) ⊆
            (U L).filter (fun k => ∃ j ∈ S, max 0 (τ - g j i) ≤ max 0 (τ - quote D h k i)) := by
        intro k hk
        obtain ⟨hk_in, hk_out⟩ := mem_sdiff.mp hk
        obtain ⟨hgap, j, hj_u, hjk⟩ := reach_mem.mp hk_in
        have hjS : j ∈ S := by
          rcases mem_union.mp hj_u with hlt | hs
          · exact (hk_out (reach_mem.mpr ⟨hgap, j, hlt, hjk⟩)).elim
          · exact hs
        have hkU : k ∈ U L :=
          mem_sdiff.mpr ⟨reach_mem.mpr ⟨hgap, j, mem_union_right _ (hS hjS), hjk⟩, hk_out⟩
        refine mem_filter.mpr ⟨hkU, j, hjS, ?_⟩
        have hcmp : quote D h k i ≤ g j i :=
          quote_le_revPrice free pw pv H G (mem_filter.mp (hS hjS)).1 hjk
        exact max_le_max_left 0 (sub_le_sub_left hcmp τ)
      have hsplit_lhs :
          ∑ j ∈ Tlt L ∪ S, v j * h i j =
            (∑ j ∈ Tlt L, v j * h i j) + ∑ j ∈ S, v j * h i j :=
        sum_union hdisj
      have hsplit_rhs :
          ∑ k ∈ reached D i (Tlt L ∪ S), w k =
            (∑ k ∈ reached D i (Tlt L), w k) +
              ∑ k ∈ reached D i (Tlt L ∪ S) \ reached D i (Tlt L), w k := by
        rw [← sum_sdiff hreach_sub, add_comm]
      have hsub_sum :
          ∑ k ∈ reached D i (Tlt L ∪ S) \ reached D i (Tlt L), w k ≤
            ∑ k ∈ (U L).filter
              (fun k => ∃ j ∈ S, max 0 (τ - g j i) ≤ max 0 (τ - quote D h k i)), w k :=
        sum_le_sum_of_subset_of_nonneg hdiff_sub (fun k _ _ => (pw k).le)
      linarith
    have hmul := mul_le_mul_of_nonneg_left htr hcoeff_pos
    rw [mul_sum, mul_sum] at hmul
    have hlhs :
        ∑ j ∈ Teq L, (1 / τ - 1 / L) * (v j * h i j * max 0 (τ - g j i)) =
          ∑ j ∈ Teq L, v j * (h i j / τ - 1) * max 0 (τ - g j i) := by
      refine sum_congr rfl fun j hj => ?_
      have hjL : h i j = L := (mem_filter.mp hj).2
      rw [hjL]
      field_simp [hLpos.ne', hτ.ne']
    have hrhs :
        ∑ k ∈ U L, (1 / τ - 1 / L) * (w k * max 0 (τ - quote D h k i)) =
          ∑ k ∈ U L, w k * (1 / τ - quote D h i k) * max 0 (τ - quote D h k i) := by
      refine sum_congr rfl fun k hk => ?_
      rw [quote_on_U L hL k hk]
      ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Step 3: Sum over all levels `L ∈ levels`.
  have hsum_levels :
      ∑ L ∈ levels, ∑ j ∈ Teq L, v j * (h i j / τ - 1) * max 0 (τ - g j i) ≤
        ∑ L ∈ levels, ∑ k ∈ U L, w k * (1 / τ - quote D h i k) * max 0 (τ - quote D h k i) :=
    sum_le_sum level_bound
  have hlhs_part :
      ∑ L ∈ levels, ∑ j ∈ Teq L, v j * (h i j / τ - 1) * max 0 (τ - g j i) =
        ∑ j ∈ Xhigh, v j * (h i j / τ - 1) * max 0 (τ - g j i) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Xhigh) (t := levels) (g := h i)
      (f := fun j => v j * (h i j / τ - 1) * max 0 (τ - g j i))
      (fun j hj => mem_image_of_mem (h i) hj)
    rw [← hfib]
    refine sum_congr rfl fun L hL => ?_
    have hτL : τ < L := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hL
      exact (mem_filter.mp hj).2
    refine sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Teq, Xhigh, mem_filter]
    constructor
    · rintro ⟨hjX, hjL⟩
      exact ⟨⟨hjX, hjL ▸ hτL⟩, hjL⟩
    · rintro ⟨⟨hjX, _⟩, hjL⟩
      exact ⟨hjX, hjL⟩
  have hdisj_U : (levels : Set ℝ).PairwiseDisjoint U := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    have h1 := quote_on_U L₁ hL₁ k hk₁
    have h2 := quote_on_U L₂ hL₂ k hk₂
    have heq : 1 / L₁ = 1 / L₂ := h1.symm.trans h2
    have hinv : L₁⁻¹ = L₂⁻¹ := by simpa [one_div] using heq
    exact hne (inv_injective hinv)
  have hbi_sub :
      levels.biUnion U ⊆ (rowSet (gaps D) i).filter (fun k => quote D h i k < 1 / τ) := by
    intro k hk
    obtain ⟨L, hL, hkU⟩ := mem_biUnion.mp hk
    have hτL : τ < L := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hL
      exact (mem_filter.mp hj).2
    have hgap : k ∈ rowSet (gaps D) i :=
      row_mem.mpr (reach_mem.mp (mem_sdiff.mp hkU).1).1
    refine mem_filter.mpr ⟨hgap, ?_⟩
    rw [quote_on_U L hL k hkU]
    exact one_div_lt_one_div_of_lt hτ hτL
  have hrhs_part :
      ∑ L ∈ levels, ∑ k ∈ U L, w k * (1 / τ - quote D h i k) * max 0 (τ - quote D h k i) ≤
        ∑ k ∈ (rowSet (gaps D) i).filter (fun k => quote D h i k < 1 / τ),
          w k * (1 / τ - quote D h i k) * max 0 (τ - quote D h k i) := by
    rw [← Finset.sum_biUnion hdisj_U]
    refine sum_le_sum_of_subset_of_nonneg hbi_sub fun k hk _ => ?_
    have hqlt : quote D h i k < 1 / τ := (mem_filter.mp hk).2
    exact mul_nonneg (mul_nonneg (pw k).le (sub_nonneg.mpr hqlt.le)) (le_max_left _ _)
  exact hlhs_part.symm.trans_le (hsum_levels.trans hrhs_part)

/-- **Global `τ = 1` Two-Weight `EC` Layer-Cake Credit:**
    Every `EC` arc (`h i j > 1`, `g j i < 1`) pays `(h i j - 1) * (1 - g j i)` directly into the
    `< 1, < 1` positive quadrant of `EchoMixed`. -/
theorem ec_credit_global {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g) :
    ∑ i, w i * ∑ j ∈ (outN D i).filter (fun j => 1 < h i j),
        v j * (h i j - 1) * max 0 (1 - g j i) ≤
      ∑ i, w i * ∑ k ∈ (rowSet (gaps D) i).filter (fun k => quote D h i k < 1),
        w k * (1 - quote D h i k) * max 0 (1 - quote D h k i) := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pw i).le
  simpa using ec_layerCake_credit free pw pv H pos G i (τ := 1) one_pos

/-- **Continuous `K = ∅` Lemma (4 lines):**
    For arbitrary continuous prices `(h, g)`, any pair `(i, k)` with BOTH `quote D h i k > 1`
    and `quote D h k i > 1` forces witness arcs `i → j → k` and `k → l → i` that are BOTH
    strictly `CE` arcs (`h < 1 < g`). In particular, if there are no `CE` arcs (`h < 1 < g`),
    then no non-edge has both forward quotes strictly above `1`. -/
theorem both_quote_gt_one_forces_ce {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    {i k : V} (hik : 1 < quote D h i k) (hki : 1 < quote D h k i) :
    (∃ j ∈ outN D i, D j k ∧ h i j < 1 ∧ 1 < g j i) ∧
      (∃ l ∈ outN D k, D l i ∧ h k l < 1 ∧ 1 < g l k) := by
  have half : ∀ a b : V, 1 < quote D h a b → 1 < quote D h b a →
      ∃ j ∈ outN D a, D j b ∧ h a j < 1 ∧ 1 < g j a := by
    intro a b hab hba
    rcases quote_cases D h a b with hzero | ⟨j, hj, hjb, heq⟩
    · linarith
    have hpos_aj : 0 < h a j := pos a j hj
    have hlt1 : h a j < 1 := by
      rw [heq, one_lt_div hpos_aj] at hab
      exact hab
    have hgt1 : 1 < g j a := hba.trans_le (quote_le_revPrice free pw pv H G hj hjb)
    exact ⟨j, hj, hjb, hlt1, hgt1⟩
  exact ⟨half i k hik hki, half k i hki hik⟩

/-! ### Part 2: Universal 4-Free Core `D_{<1}`, `MultiResidualBCCT`, & Cheap-2-Path Exclusion -/

/-- The cheap core `D_{<1}`: arcs `i → j` whose forward and reverse coverage prices satisfy
    `h i j * g j i < 1`. -/
def cheapCore {V : Type*} (D : V → V → Prop) (h g : V → V → ℝ) : V → V → Prop :=
  fun i j => D i j ∧ h i j * g j i < 1

/-- Exact opposite-arc reciprocal product on any directed 4-cycle `a → b → c → d → a`. -/
lemma square_opposite_reciprocal {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    {a b c d : V} (hab : D a b) (hbc : D b c) (hcd : D c d) (hda : D d a) :
    1 ≤ h c d * g b a := by
  exact SquareRate.reciprocal pw pv H G (i := c) (l := b) (by
    intro x y cx by_ xy
    have yb := flip_mem.mp by_
    have u := arc_corners free c x y b cx yb xy hbc
    exact ⟨Cost.gap_symm _ _ _ u.1, mem_filter.mpr ⟨Cost.gap_symm _ _ _ u.2,
      ⟨c, hbc, x, mem_arrows.mp cx, rfl⟩, ⟨y, xy, b, mem_arrows.mp yb, rfl⟩⟩⟩)
    (mem_arrows.mpr hcd) (flip_mem.mpr (mem_arrows.mpr hab)) hda

/-- **Universal 4-Free Core Theorem:**
    On every 3-free digraph `D`, the cheap core `cheapCore D h g` (`h i j * g j i < 1`) is
    unconditionally 4-free (`IsQFree (cheapCore D h g) 4`). -/
theorem cheapCore_fourFree {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g) :
    IsQFree (cheapCore D h g) 4 := by
  intro l hl1 hl4 a hw
  have lift : ∀ {n : ℕ} {x y : V}, hasWalk (cheapCore D h g) n x y → hasWalk D n x y := by
    intro n
    induction n with
    | zero => intro x y hxy; exact hxy
    | succ n ih =>
      intro x y ⟨u, hxu, huy⟩
      exact ⟨u, hxu.1, ih huy⟩
  by_cases hl3 : l ≤ 3
  · exact free l hl1 hl3 a (lift hw)
  have hl_eq : l = 4 := by omega
  subst hl_eq
  rcases hw with ⟨b, hab, c, hbc, d, hcd, a', hda, ha'⟩
  rw [ha'] at hda
  have r1 : 1 ≤ h c d * g b a :=
    square_opposite_reciprocal free pw pv H G hab.1 hbc.1 hcd.1 hda.1
  have r2 : 1 ≤ h a b * g d c :=
    square_opposite_reciprocal free pw pv H G hcd.1 hda.1 hab.1 hbc.1
  have h1nn : 0 ≤ h a b * g b a := mul_nonneg ((H a).nn b) ((G b).nn a)
  have h2nn : 0 ≤ h c d * g d c := mul_nonneg ((H c).nn d) ((G d).nn c)
  have hprod_ge : 1 ≤ (h a b * g b a) * (h c d * g d c) := by
    have hm : 1 * 1 ≤ (h a b * g d c) * (h c d * g b a) :=
      mul_le_mul r2 r1 zero_le_one (by linarith)
    have hrearr : (h a b * g d c) * (h c d * g b a) = (h a b * g b a) * (h c d * g d c) := by ring
    linarith
  have hprod_lt : (h a b * g b a) * (h c d * g d c) < 1 := by
    have hlt1 : (h a b * g b a) * (h c d * g d c) < 1 * 1 :=
      mul_lt_mul'' hab.2 hcd.2 h1nn h2nn
    linarith
  linarith

/-- **Unconditional Weighted 3-Fold Seymour on `cheapCore D h g`:**
    Applies `MultiResidualBCCT` (`k = 3`) directly to the 4-free subgraph `cheapCore D h g` for
    any nonnegative weight function `μ`. -/
theorem cheapCore_threeFold_seymour {m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D] {w v : Fin m → ℝ} {h g : Fin m → Fin m → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    (μ : Fin m → ℝ) (hμ : ∀ x, 0 ≤ μ x) :
    ∃ x : Fin m,
      3 * outLoad (cheapCore D h g) μ x ≤ reachLeLoad (cheapCore D h g) 3 μ x := by
  obtain ⟨x, hx⟩ := kFoldSeymour_realWeighted_of_twoKSubTwoFree (k := 3) (by omega) hm
    (cheapCore_fourFree free pw pv H G) μ hμ
  exact ⟨x, by simpa using hx⟩

/-- **Unconditional Cheap-2-Path Exclusion Lemma:**
    In any 3-free digraph, on any directed 4-cycle `i → j → k → l → i`, an arc `j → k` with
    `h j k < τ` forces the opposite incoming arc `l → i` to satisfy `1 / τ < g i l` (so
    `j → k` cannot enter the backward-cheap target set `B_i^-(1/τ)`). -/
theorem cheap_twoStep_disjoint_backHigh {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w v : V → ℝ} {h g : V → V → ℝ}
    (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    {i j k l : V} (hij : D i j) (hjk : D j k) (hkl : D k l) (hli : D l i)
    {τ : ℝ} (hτ : 0 < τ) (hcheap : h j k < τ) :
    1 / τ < g i l := by
  have hrec : 1 ≤ h j k * g i l :=
    square_opposite_reciprocal free pw pv H G hli hij hjk hkl
  have hgnn : 0 ≤ g i l := (G i).nn l
  have hgpos : 0 < g i l := hgnn.lt_of_ne (by
    intro heq
    rw [← heq, mul_zero] at hrec
    linarith)
  rw [div_lt_iff₀ hτ, mul_comm]
  have hmul : h j k * g i l < τ * g i l := mul_lt_mul_of_pos_right hcheap hgpos
  linarith

/-! ### Part 3: Unconditional Eulerian & Equitable 2-Block Non-Eulerian `CH(3)` -/

/-- Weighted in-neighborhood load of vertex `v` in `D`. -/
def inLoad {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => D u v), w u

/-- In any 3-free digraph, the `≤ 2`-reachability set `reachLe D 2 v` is disjoint from `{v}`
    and from the in-neighborhood of `v`. -/
lemma reachLe_two_plus_inLoad_le {m : ℕ} {D : Fin m → Fin m → Prop} [DecidableRel D]
    (free : IsQFree D 3) (w : Fin m → ℝ) (hw : ∀ x, 0 ≤ w x) (v : Fin m) :
    reachLeLoad D 2 w v + inLoad D w v + w v ≤ ∑ x : Fin m, w x := by
  let R := reachLe D 2 v
  let I := Finset.univ.filter (fun u => D u v)
  have hR_not_v : v ∉ R := by
    intro hv
    simp only [R, reachLe, mem_filter, mem_univ, true_and] at hv
    obtain ⟨l, hl1, hl2, hwalk⟩ := hv
    exact free l hl1 (by omega) v hwalk
  have hI_not_v : v ∉ I := by
    intro hv
    have hvv : D v v := (mem_filter.mp hv).2
    exact free 1 le_rfl (by omega) v ⟨v, hvv, rfl⟩
  have hRI_disj : Disjoint R I := by
    rw [Finset.disjoint_left]
    intro u huR huI
    simp only [R, reachLe, mem_filter, mem_univ, true_and] at huR
    obtain ⟨l, hl1, hl2, hwalk⟩ := huR
    have huv : D u v := (mem_filter.mp huI).2
    have hcyc : hasWalk D (l + 1) v v := hasWalk_trans hwalk ⟨v, huv, rfl⟩
    exact free (l + 1) (by omega) (by omega) v hcyc
  have hdisj_v : Disjoint (R ∪ I) {v} := by
    rw [Finset.disjoint_singleton_right, mem_union]
    exact not_or.mpr ⟨hR_not_v, hI_not_v⟩
  have hsum :
      ∑ x ∈ (R ∪ I) ∪ {v}, w x = reachLeLoad D 2 w v + inLoad D w v + w v := by
    rw [sum_union hdisj_v, sum_union hRI_disj, sum_singleton]
    rfl
  rw [← hsum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hw x)

/-- Weighted `SNC` bound (`2 * outLoad + inLoad + w v ≤ W`) for every 3-free digraph and every
    nonnegative weight `w`. -/
theorem weighted_snc_threeFree {m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (free : IsQFree D 3)
    (w : Fin m → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ v : Fin m, 2 * outLoad D w v + inLoad D w v + w v ≤ ∑ x : Fin m, w x := by
  have free2 : IsQFree D (2 * 2 - 2) := fun l hl1 hl2 v hw' => free l hl1 (by omega) v hw'
  obtain ⟨v, hv⟩ := kFoldSeymour_realWeighted_of_twoKSubTwoFree (k := 2) le_rfl hm free2 w hw
  have hdisj := reachLe_two_plus_inLoad_le free w hw v
  refine ⟨v, ?_⟩
  norm_num at hv
  linarith

/-- **Unconditional Weighted Eulerian `CH(3)` (1-line corollary of `MultiResidualBCCT` `k = 2`):**
    If every vertex has `outLoad D w v ≤ inLoad D w v`, then some vertex satisfies
    `3 * outLoad D w v + w v ≤ ∑ x, w x`. -/
theorem weighted_CH3_of_eulerian {m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (free : IsQFree D 3)
    (w : Fin m → ℝ) (hw : ∀ x, 0 ≤ w x)
    (heul : ∀ v : Fin m, outLoad D w v ≤ inLoad D w v) :
    ∃ v : Fin m, 3 * outLoad D w v + w v ≤ ∑ x : Fin m, w x := by
  obtain ⟨v, hv⟩ := weighted_snc_threeFree hm free w hw
  exact ⟨v, by linarith [heul v]⟩

/-- **Unconditional Literal Eulerian `CH(3)`:**
    Every loopless digraph on `n > 0` vertices with minimum outdegree `r > 0`, `n ≤ 3 * r`,
    and `outdegree(v) ≤ indegree(v)` at every vertex contains a directed cycle of length
    at most `⌈n / r⌉`. -/
theorem literal_CH3_of_eulerian {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (heul : ∀ v : Fin n,
      (outN (chAdj G n) v).card ≤ (Finset.univ.filter (fun u => chAdj G n u v)).card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ free deg
  obtain ⟨v, hv⟩ := weighted_CH3_of_eulerian hn free (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (fun v => by
      simp only [outLoad, inLoad, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast heul v)
  have hout : (r : ℝ) ≤ outLoad (chAdj G n) (fun _ => (1 : ℝ)) v := by
    simp only [outLoad, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast deg v
  have hsum : (∑ _ : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  rw [hsum] at hv
  have hnr : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast size
  linarith

/-- **Unconditional Equitable 2-Block Non-Eulerian `CH(3)` (4-line Z-matrix kill):**
    Suppose a 3-free digraph `D` on `Fin m` with positive vertex weights `w` admits a nonempty
    proper 2-partition `S, Sᶜ` whose block out- and in-densities are equitable (`P00, P01, P10, P11`
    with constant total out-weight `r`). Then `3 * r < ∑ x, w x` unconditionally (no 2-level
    price assumption and no Eulerian hypothesis required!). -/
theorem weighted_CH3_of_equitable_twoBlock {m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (free : IsQFree D 3)
    {w : Fin m → ℝ} (hw : ∀ x, 0 < w x)
    {S : Finset (Fin m)} (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty)
    {P00 P01 P10 P11 r : ℝ}
    (h0_outS : ∀ v ∈ S, ∑ u ∈ S.filter (fun u => D v u), w u = P00 * ∑ u ∈ S, w u)
    (h0_inS : ∀ v ∈ S, ∑ u ∈ S.filter (fun u => D u v), w u = P00 * ∑ u ∈ S, w u)
    (h0_outC : ∀ v ∈ S, ∑ u ∈ Sᶜ.filter (fun u => D v u), w u = P01 * ∑ u ∈ Sᶜ, w u)
    (h0_inC : ∀ v ∈ S, ∑ u ∈ Sᶜ.filter (fun u => D u v), w u = P10 * ∑ u ∈ Sᶜ, w u)
    (h1_outS : ∀ v ∈ Sᶜ, ∑ u ∈ S.filter (fun u => D v u), w u = P10 * ∑ u ∈ S, w u)
    (h1_inS : ∀ v ∈ Sᶜ, ∑ u ∈ S.filter (fun u => D u v), w u = P01 * ∑ u ∈ S, w u)
    (h1_outC : ∀ v ∈ Sᶜ, ∑ u ∈ Sᶜ.filter (fun u => D v u), w u = P11 * ∑ u ∈ Sᶜ, w u)
    (h1_inC : ∀ v ∈ Sᶜ, ∑ u ∈ Sᶜ.filter (fun u => D u v), w u = P11 * ∑ u ∈ Sᶜ, w u)
    (hdeg0 : P00 * (∑ u ∈ S, w u) + P01 * (∑ u ∈ Sᶜ, w u) = r)
    (hdeg1 : P10 * (∑ u ∈ S, w u) + P11 * (∑ u ∈ Sᶜ, w u) = r) :
    3 * r < ∑ x : Fin m, w x := by
  let W0 := ∑ u ∈ S, w u
  let W1 := ∑ u ∈ Sᶜ, w u
  have hW0 : 0 < W0 := sum_pos (fun u _ => hw u) hSne
  have hW1 : 0 < W1 := sum_pos (fun u _ => hw u) hScne
  have hWsum : W0 + W1 = ∑ x : Fin m, w x := sum_add_sum_compl S w
  -- Step 1: Restrict weighted `SNC` to `S` and `Sᶜ` to get strict `P00 < 1/3` and `P11 < 1/3`.
  have block_lt : ∀ (B : Finset (Fin m)) (hBne : B.Nonempty) (P : ℝ),
      (∀ v ∈ B, ∑ u ∈ B.filter (fun u => D v u), w u = P * ∑ u ∈ B, w u) →
      (∀ v ∈ B, ∑ u ∈ B.filter (fun u => D u v), w u = P * ∑ u ∈ B, w u) →
      3 * P < 1 := by
    intro B hBne P houtB hinB
    have hposB : 0 < ∑ u ∈ B, w u := sum_pos (fun u _ => hw u) hBne
    -- Apply `weighted_snc_threeFree` on `Fin B.card` via `B.equivFin` so the witness lies in `B`.
    let e := B.equivFin
    let k := B.card
    have hk : 1 ≤ k := hBne.card_pos
    let D' : Fin k → Fin k → Prop := fun a b => D (e.symm a).1 (e.symm b).1
    have hD'_free : IsQFree D' 3 := by
      intro l hl1 hl3 a hwalk
      have lift : ∀ {n : ℕ} {a b : Fin k}, hasWalk D' n a b →
          hasWalk D n (e.symm a).1 (e.symm b).1 := by
        intro n; induction n with
        | zero => intro a b h; subst h; rfl
        | succ n ih => intro a b ⟨u, hau, hub⟩; exact ⟨(e.symm u).1, hau, ih hub⟩
      exact free l hl1 hl3 (e.symm a).1 (lift hwalk)
    let w' : Fin k → ℝ := fun a => w (e.symm a).1
    have hw' : ∀ a, 0 ≤ w' a := fun a => (hw _).le
    have hsum' : ∑ a : Fin k, w' a = ∑ u ∈ B, w u := by
      rw [← sum_attach B w]
      exact Equiv.sum_comp e.symm (fun x : B => w x.1)
    have hout' : ∀ a : Fin k, outLoad D' w' a = P * ∑ u ∈ B, w u := by
      intro a
      rw [← houtB (e.symm a).1 (e.symm a).2]
      unfold outLoad outN
      rw [sum_filter, sum_filter, ← sum_attach B (fun u => if D (e.symm a).1 u then w u else 0)]
      exact Equiv.sum_comp e.symm (fun x : B => if D (e.symm a).1 x.1 then w x.1 else 0)
    have hin' : ∀ a : Fin k, inLoad D' w' a = P * ∑ u ∈ B, w u := by
      intro a
      rw [← hinB (e.symm a).1 (e.symm a).2]
      unfold inLoad
      rw [sum_filter, sum_filter, ← sum_attach B (fun u => if D u (e.symm a).1 then w u else 0)]
      exact Equiv.sum_comp e.symm (fun x : B => if D x.1 (e.symm a).1 then w x.1 else 0)
    obtain ⟨a, ha⟩ := weighted_snc_threeFree hk hD'_free w' hw'
    rw [hout' a, hin' a, hsum'] at ha
    have hwa_pos : 0 < w' a := hw _
    nlinarith
  have hP00 : 3 * P00 < 1 := block_lt S hSne P00 h0_outS h0_inS
  have hP11 : 3 * P11 < 1 := block_lt Sᶜ hScne P11 h1_outC h1_inC
  -- Step 2: Suppose for contradiction `W0 + W1 ≤ 3 * r`, build `y > 0` violating `weighted_snc_threeFree`.
  by_contra hge
  push Not at hge
  rw [← hWsum] at hge
  let W := W0 + W1
  have hW : 0 < W := add_pos hW0 hW1
  let d0 : ℝ := (1 - 3 * P00) / 3
  let d1 : ℝ := (1 - 3 * P11) / 3
  have hd0 : 0 < d0 := by dsimp only [d0]; linarith
  have hd1 : 0 < d1 := by dsimp only [d1]; linarith
  let eps : ℝ := r / W - 1 / 3
  have heps : 0 ≤ eps := by
    dsimp only [eps]
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hW]
    linarith
  let X : ℝ := P01 - 1 / 3
  let Y : ℝ := P10 - 1 / 3
  have hXeq : X * W1 = eps * W + d0 * W0 := by
    dsimp only [X, eps, d0, W]
    have hWne : W0 + W1 ≠ 0 := hW.ne'
    field_simp
    linarith [hdeg0]
  have hYeq : Y * W0 = eps * W + d1 * W1 := by
    dsimp only [Y, eps, d1, W]
    have hWne : W0 + W1 ≠ 0 := hW.ne'
    field_simp
    linarith [hdeg1]
  have hXpos : 0 < X := by
    have : 0 < X * W1 := by rw [hXeq]; nlinarith
    exact pos_of_mul_pos_left this hW1.le
  have hYpos : 0 < Y := by
    have : 0 < Y * W0 := by rw [hYeq]; nlinarith
    exact pos_of_mul_pos_left this hW0.le
  -- Choose positive block multipliers `c0 = (2*X+Y)/W0 > 0`, `c1 = (3*d0)/W1 > 0`:
  -- Row 0 of `M * (c0*W0, c1*W1)` is `0`, Row 1 is `9*d0*d1 - (2*X+Y)*(2*Y+X) ≤ 0`,
  -- and the strict `+ y v > 0` diagonal term in `weighted_snc_threeFree` closes both cases!
  have hXY_ge : d0 * d1 ≤ X * Y := by
    have h1 : (X * W1) * (Y * W0) = (eps * W + d0 * W0) * (eps * W + d1 * W1) := by
      rw [hXeq, hYeq]
    have h2 : (d0 * W0) * (d1 * W1) ≤ (eps * W + d0 * W0) * (eps * W + d1 * W1) :=
      mul_le_mul (by nlinarith) (by nlinarith) (mul_nonneg hd1.le hW1.le) (by nlinarith)
    have hmul_le : (d0 * d1) * (W0 * W1) ≤ (X * Y) * (W0 * W1) := by
      have ha : (d0 * W0) * (d1 * W1) = (d0 * d1) * (W0 * W1) := by ring
      have hb : (X * W1) * (Y * W0) = (X * Y) * (W0 * W1) := by ring
      linarith
    exact le_of_mul_le_mul_right hmul_le (mul_pos hW0 hW1)
  have hdet_le : 9 * (d0 * d1) ≤ (2 * X + Y) * (2 * Y + X) := by
    have hsq : 0 ≤ 2 * (X - Y) ^ 2 := by positivity
    nlinarith
  let c0 : ℝ := (2 * X + Y) / W0
  let c1 : ℝ := (3 * d0) / W1
  have hc0 : 0 < c0 := div_pos (by linarith) hW0
  have hc1 : 0 < c1 := div_pos (by linarith) hW1
  let y : Fin m → ℝ := fun x => if x ∈ S then c0 * w x else c1 * w x
  have hy_pos : ∀ x, 0 < y x := fun x => by
    dsimp only [y]; split_ifs
    · exact mul_pos hc0 (hw x)
    · exact mul_pos hc1 (hw x)
  have hYtot : ∑ x : Fin m, y x = c0 * W0 + c1 * W1 := by
    rw [← sum_add_sum_compl S y]
    congr 1
    · dsimp only [W0]; rw [mul_sum]
      refine sum_congr rfl fun u hu => by simp [y, hu]
    · dsimp only [W1]; rw [mul_sum]
      refine sum_congr rfl fun u hu => by
        have hns : u ∉ S := by simpa using hu
        simp [y, hns]
  have hy_out : ∀ v : Fin m, outLoad D y v =
      (if v ∈ S then P00 * (c0 * W0) + P01 * (c1 * W1)
       else P10 * (c0 * W0) + P11 * (c1 * W1)) := by
    intro v
    unfold outLoad outN
    rw [sum_filter, ← sum_add_sum_compl S]
    have hS_part :
        ∑ u ∈ S, (if D v u then y u else 0) =
          c0 * ∑ u ∈ S.filter (fun u => D v u), w u := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun u hu => by simp [y, hu]
    have hC_part :
        ∑ u ∈ Sᶜ, (if D v u then y u else 0) =
          c1 * ∑ u ∈ Sᶜ.filter (fun u => D v u), w u := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun u hu => by
        have hns : u ∉ S := by simpa using hu
        simp [y, hns]
    rw [hS_part, hC_part]
    split_ifs with hv
    · rw [h0_outS v hv, h0_outC v hv]; ring
    · have hvC : v ∈ Sᶜ := mem_compl.mpr hv
      rw [h1_outS v hvC, h1_outC v hvC]; ring
  have hy_in : ∀ v : Fin m, inLoad D y v =
      (if v ∈ S then P00 * (c0 * W0) + P10 * (c1 * W1)
       else P01 * (c0 * W0) + P11 * (c1 * W1)) := by
    intro v
    unfold inLoad
    rw [sum_filter, ← sum_add_sum_compl S]
    have hS_part :
        ∑ u ∈ S, (if D u v then y u else 0) =
          c0 * ∑ u ∈ S.filter (fun u => D u v), w u := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun u hu => by simp [y, hu]
    have hC_part :
        ∑ u ∈ Sᶜ, (if D u v then y u else 0) =
          c1 * ∑ u ∈ Sᶜ.filter (fun u => D u v), w u := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun u hu => by
        have hns : u ∉ S := by simpa using hu
        simp [y, hns]
    rw [hS_part, hC_part]
    split_ifs with hv
    · rw [h0_inS v hv, h0_inC v hv]; ring
    · have hvC : v ∈ Sᶜ := mem_compl.mpr hv
      rw [h1_inS v hvC, h1_inC v hvC]; ring
  obtain ⟨v, hv⟩ := weighted_snc_threeFree hm free y (fun x => (hy_pos x).le)
  rw [hy_out v, hy_in v, hYtot] at hv
  have hc0W0 : c0 * W0 = 2 * X + Y := div_mul_cancel₀ _ hW0.ne'
  have hc1W1 : c1 * W1 = 3 * d0 := div_mul_cancel₀ _ hW1.ne'
  have hP00_eq : 3 * P00 = 1 - 3 * d0 := by dsimp only [d0]; ring
  have hP11_eq : 3 * P11 = 1 - 3 * d1 := by dsimp only [d1]; ring
  have hP01_eq : P01 = X + 1 / 3 := by dsimp only [X]; ring
  have hP10_eq : P10 = Y + 1 / 3 := by dsimp only [Y]; ring
  have hyv : 0 < y v := hy_pos v
  split_ifs at hv with hvS
  · -- Vertex `v ∈ S`: `∑ y - (2*out + in) = 3*d0*(c0*W0) - (2*X+Y)*(c1*W1) = 0`, contradicting `+ y v > 0`!
    rw [hc0W0, hc1W1, hP01_eq, hP10_eq] at hv
    nlinarith [hP00_eq]
  · -- Vertex `v ∈ Sᶜ`: `∑ y - (2*out + in) = -(2*Y+X)*(c0*W0) + 3*d1*(c1*W1) = 9*d0*d1 - (2*X+Y)*(2*Y+X) ≤ 0`!
    rw [hc0W0, hc1W1, hP01_eq, hP10_eq] at hv
    nlinarith [hP11_eq, hdet_le]

/-! ### Part 4: Harmonic-Mean Admissible Split (`EchoLiteral` Integration) -/

/-- The harmonic mean of two positive weight vectors `u` and `w`. -/
def harmonicWeight {V : Type*} (u w : V → ℝ) (i : V) : ℝ :=
  2 * u i * w i / (u i + w i)

/-- Signed change `x = u - H` for the harmonic-mean split. -/
def harmonicShiftX {V : Type*} (u w : V → ℝ) (i : V) : ℝ :=
  u i - harmonicWeight u w i

/-- Signed change `y = w - H` for the harmonic-mean split. -/
def harmonicShiftY {V : Type*} (u w : V → ℝ) (i : V) : ℝ :=
  w i - harmonicWeight u w i

lemma harmonicWeight_pos {V : Type*} {u w : V → ℝ}
    (pu : ∀ i, 0 < u i) (pw : ∀ i, 0 < w i) (i : V) :
    0 < harmonicWeight u w i :=
  div_pos (by nlinarith [pu i, pw i]) (add_pos (pu i) (pw i))

lemma harmonic_plus_u_pos {V : Type*} {u w : V → ℝ}
    (pu : ∀ i, 0 < u i) (pw : ∀ i, 0 < w i) (i : V) :
    0 < (u + harmonicShiftX u w) i := by
  have hsum : 0 < u i + w i := add_pos (pu i) (pw i)
  have heq : (u + harmonicShiftX u w) i = 2 * u i ^ 2 / (u i + w i) := by
    simp only [Pi.add_apply, harmonicShiftX, harmonicWeight]
    field_simp [hsum.ne']
    ring
  rw [heq]
  exact div_pos (by nlinarith [pu i]) hsum

lemma harmonic_plus_w_pos {V : Type*} {u w : V → ℝ}
    (pu : ∀ i, 0 < u i) (pw : ∀ i, 0 < w i) (i : V) :
    0 < (w + harmonicShiftY u w) i := by
  have hsum : 0 < u i + w i := add_pos (pu i) (pw i)
  have heq : (w + harmonicShiftY u w) i = 2 * w i ^ 2 / (u i + w i) := by
    simp only [Pi.add_apply, harmonicShiftY, harmonicWeight]
    field_simp [hsum.ne']
    ring
  rw [heq]
  exact div_pos (by nlinarith [pw i]) hsum

lemma harmonic_minus_u_eq {V : Type*} (u w : V → ℝ) :
    u - harmonicShiftX u w = harmonicWeight u w := by
  ext i
  simp [harmonicShiftX]

lemma harmonic_minus_w_eq {V : Type*} (u w : V → ℝ) :
    w - harmonicShiftY u w = harmonicWeight u w := by
  ext i
  simp [harmonicShiftY]

/-- On every minimal shifted failure `ShiftFirst D 3`, the harmonic-mean split
    `x = u - H`, `y = w - H` is unconditionally admissible, yielding positive coverage laws on
    both the plus side `(2u²/(u+w), 2w²/(u+w))` and the single-weight minus side `(H, H)`. -/
theorem harmonic_laws_exist {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (first : ShiftFirst D 3) :
    let u := forward (revAdj D)
    let w := forward D
    let H := harmonicWeight u w
    ∃ h f : V → V → ℝ,
      Law D (u + harmonicShiftX u w) (w + harmonicShiftY u w) h ∧
      Law D H H f := by
  intro u w H
  have pu : ∀ i, 0 < u i := fun i => (forward_exact first.reverse i).1
  have pw : ∀ i, 0 < w i := fun i => (forward_exact first i).1
  obtain ⟨h, hh⟩ := law_exists first (harmonic_plus_u_pos pu pw) (harmonic_plus_w_pos pu pw)
  obtain ⟨f, hf⟩ := law_exists first (harmonicWeight_pos pu pw) (harmonicWeight_pos pu pw)
  exact ⟨h, f, hh, hf⟩

/-- Harmonic-mean specialization of `CanPay` (single-weight minus side `(H, H)`). -/
def CanPayHarmonic {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  let u := forward (revAdj D)
  let w := forward D
  ∃ h f : V → V → ℝ,
    Law D (u + harmonicShiftX u w) (w + harmonicShiftY u w) h ∧
    Law D (harmonicWeight u w) (harmonicWeight u w) f ∧
    0 ≤ split_score D u (harmonicShiftX u w) (harmonicShiftY u w) h f + discrepancy D

lemma CanPayHarmonic.toCanPay {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hp : CanPayHarmonic D) : CanPay D := by
  rcases hp with ⟨h, f, hplus, hminus, hpay⟩
  refine ⟨harmonicShiftX (forward (revAdj D)) (forward D),
    harmonicShiftY (forward (revAdj D)) (forward D), h, f, hplus, ?_, hpay⟩
  rw [harmonic_minus_u_eq, harmonic_minus_w_eq]
  exact hminus

/-- Direct reduction of literal `CH(3)` to the harmonic-mean split score (annihilating the
    `C_∞` period-`1/3` sawtooth null-mode identically). -/
def HarmonicThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 → CanPayHarmonic G ∨ CanPayHarmonic (revAdj G)

theorem literal_CH3_of_harmonic_split {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (test : HarmonicThrough n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_split_prices hn hr hloop hmin size ?_
  intro m hm hle H _ first sat
  exact (test m hm hle H first sat).imp CanPayHarmonic.toCanPay CanPayHarmonic.toCanPay

end
end LeanCH.DirectCapstone.PriceCore
