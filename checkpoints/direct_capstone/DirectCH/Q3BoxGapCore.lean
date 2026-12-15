import checkpoints.direct_capstone.DirectCH.Q3KirchhoffClosure

/-! # Exact Level-Set Conservation, Reciprocal Quote Correlation, & Unnormalized `BoxGapHead` Core for Full Literal `CH(3)`

This module upgrades the prime-Kirchhoff `ShiftCore` closure framework (`Q3KirchhoffClosure.lean`)
with four unconditional structural theorems directly targeting full literal `CH(3)`:

1. **Exact `RowRates` Lower Level-Set Tightness & Quote Pushforward Conservation (`rowRates_lower_level_tight`,
   `hall_transport_level_support`, `rowRates_quote_pushforward`, `rowRates_quote_sum_eq`):**
   Directly from `RowRates` + submodularity (independent of the greedy construction!), every lower
   level set `S_λ = {j ∈ outN D i | h i j ≤ λ}` is tight (`∑_{j ∈ S_λ} w_j h_{ij} = w(reachGap D i S_λ)`).
   Hence every Hall transport plan `τ` is supported on `arcQuote D h i k = 1 / h i j`, yielding the
   universal pushforward law
   `∑ k ∈ gapN D i, w k * F (arcQuote D h i k) = ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)`
   for every `F : ℝ → ℝ`, and exact sum `∑ k ∈ gapN D i, w k * arcQuote D h i k = w(outN D i)`.

2. **Reciprocal Quote Anti-Correlation (`shiftCore_quote_product_le`):**
   On every `ShiftCore D w`, `∑ i, w i * ∑ k ∈ gapN D i, w k * Q_{ik} * Q_{ki} ≤ w(E)`.

3. **Unnormalized Free-Routing `BoxGapHead` Bound (`shiftCore_boxGap_bound`) & Infinite-Slope Floor
   (`shiftCore_slope_umin_ge`):**
   Proves for every nonnegative routing `(γ, f)` on a `ShiftCore D w`:
   `W + ∑ j, w j * γ j * (2 D_j + 1) ≤ P_+(f)`
   and at every single vertex `j`:
   `2 D_j + 1 ≤ ∑ i ∈ inN D j, w i * arcUpperMin D h i j ≤ ∑ i ∈ inN D j, w i * arcUpper D h i j`.

4. **Sharpest Master Reductions of Full Literal `CH(3)` (`literal_CH3_of_slope_umin_lt`,
   `literal_CH3_of_boxGap_primal`, `literal_CH3_of_no_unnormalized_gap_witness`):**
   Reduces full all-`r` literal `CH(3)` (`n ≤ 3 * r`) on a prime, strongly connected, non-Eulerian,
   maximal `3`-free `ShiftCore D w` (with `h > 2 / 3`, Kirchhoff potential `g`, exact quote
   pushforward, and `∑ w_i w_k Q_{ik} Q_{ki} ≤ w(E)`) directly to any of:
   - the 1-line single-vertex slope kill `∃ j, ∑ i ∈ inN D j, w i * arcUpperMin D h i j < 2 D_j + 1`,
   - an unnormalized free-routing primal witness `P_+(f) < W + ∑ j, w j * γ j * (2 D_j + 1)`, or
   - refuting the 2-line unnormalized `BoxGapHead` dual system `(I) + (II)`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3BoxGapCore

open Finset
open scoped Classical
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3DualMaximalCore
open LeanCH.DirectCapstone.Q3ArcHeadClosure
open LeanCH.DirectCapstone.Q3KirchhoffClosure

noncomputable section

/-! ## Section 1: Exact `RowRates` Lower Level-Set Tightness & Quote Pushforward Law -/

section LevelSetConservation

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- **Exact Lower Level-Set Tightness (Direct from `RowRates` + Submodularity):**
For ANY submodular set function `f` with `f ∅ = 0`, positive weights `w > 0`, and ANY `RowRates`
witness `h` on `X`, every lower level set `S := {x ∈ X | h x ≤ lam}` is exact:
`∑ x ∈ S, w x * h x = f S`. -/
theorem rowRates_lower_level_tight {f : Finset V → ℝ} {w h : V → ℝ} {X : Finset V}
    (H : RowRates f w X h) (hzero : f ∅ = 0) (hw : ∀ x, 0 < w x)
    (hsubm : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (lam : ℝ) :
    (∑ x ∈ X.filter (fun x => h x ≤ lam), w x * h x) =
      f (X.filter (fun x => h x ≤ lam)) := by
  let S : Finset V := X.filter fun x => h x ≤ lam
  have hSX : S ⊆ X := filter_subset _ _
  have hle_dom : (∑ x ∈ S, w x * h x) ≤ f S := rowRates_dominated H hw hsubm hSX
  let K : Finset (Finset V) := S.powerset.filter fun U => f U ≤ ∑ x ∈ U, w x * h x
  have h0K : (∅ : Finset V) ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S), ?_⟩
    simp [hzero]
  obtain ⟨U, hUK, hUmax⟩ := exists_max_image K Finset.card ⟨∅, h0K⟩
  obtain ⟨hUpow, hfU_le⟩ := mem_filter.mp hUK
  have hUS : U ⊆ S := mem_powerset.mp hUpow
  have hUX : U ⊆ X := hUS.trans hSX
  have hUeqS : U = S := by
    by_contra hne
    have hdiff_ne : (S \ U).Nonempty := sdiff_nonempty.mpr fun hSU => hne (Subset.antisymm hUS hSU)
    obtain ⟨j, hjSU, hjmin⟩ := exists_min_image (S \ U) h hdiff_ne
    have hjS : j ∈ S := (mem_sdiff.mp hjSU).1
    have hjnotU : j ∉ U := (mem_sdiff.mp hjSU).2
    have hj_le_lam : h j ≤ lam := (mem_filter.mp hjS).2
    obtain ⟨P, hPX, hjP, hP⟩ := H.witness j (hSX hjS)
    have hge_hj : ∀ x ∈ P \ U, h j ≤ h x := fun x hx => by
      have hxP : x ∈ P := (mem_sdiff.mp hx).1
      have hxnotU : x ∉ U := (mem_sdiff.mp hx).2
      by_cases hxS : x ∈ S
      · exact hjmin x (mem_sdiff.mpr ⟨hxS, hxnotU⟩)
      · have hxgt : lam < h x := by
          by_contra! hle
          exact hxS (mem_filter.mpr ⟨hPX hxP, hle⟩)
        linarith
    have hstep := hP (P \ U) sdiff_subset
    rw [show P \ (P \ U) = U ∩ P by ext x; simp; tauto] at hstep
    have hsub1 : f (U ∪ P) - f U ≤ ∑ x ∈ P \ U, w x * h j := by
      rw [← sum_mul, mul_comm]
      linarith [hsubm U P, hstep]
    have hsum_le : ∑ x ∈ P \ U, w x * h j ≤ ∑ x ∈ P \ U, w x * h x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hge_hj x hx) (hw x).le
    have hsplit : ∑ x ∈ U ∪ P, w x * h x = (∑ x ∈ U, w x * h x) + ∑ x ∈ P \ U, w x * h x := by
      rw [← sum_sdiff (subset_union_left (s₁ := U) (s₂ := P)),
        show (U ∪ P) \ U = P \ U by ext x; simp; tauto, add_comm]
    have hdom_UP : (∑ x ∈ U ∪ P, w x * h x) ≤ f (U ∪ P) :=
      rowRates_dominated H hw hsubm (union_subset hUX hPX)
    have hsum_eq : ∑ x ∈ P \ U, w x * h j = ∑ x ∈ P \ U, w x * h x := by linarith
    have hdiff0 : ∑ x ∈ P \ U, w x * (h x - h j) = 0 := by
      have h1 : ∀ x, w x * (h x - h j) = w x * h x - w x * h j := fun _ => by ring
      simp_rw [h1, sum_sub_distrib]
      linarith
    have hUP_sub_S : U ∪ P ⊆ S := by
      intro x hx
      rcases mem_union.mp hx with hxU | hxP
      · exact hUS hxU
      · by_cases hxU : x ∈ U
        · exact hUS hxU
        · have hxPU : x ∈ P \ U := mem_sdiff.mpr ⟨hxP, hxU⟩
          have hterm0 : w x * (h x - h j) = 0 :=
            (sum_eq_zero_iff_of_nonneg fun y hy =>
              mul_nonneg (hw y).le (sub_nonneg.mpr (hge_hj y hy))).mp hdiff0 x hxPU
          have hxeq : h x = h j := by
            rcases mul_eq_zero.mp hterm0 with hw0 | hsub0
            · exact absurd hw0 (hw x).ne'
            · linarith
          exact mem_filter.mpr ⟨hPX hxP, by linarith⟩
    have hUP_mem : U ∪ P ∈ K := mem_filter.mpr ⟨mem_powerset.mpr hUP_sub_S, by linarith⟩
    have hlt : U ⊂ U ∪ P := ⟨subset_union_left, fun hrev => hjnotU (hrev (mem_union_right _ hjP))⟩
    exact (card_lt_card hlt).not_ge (hUmax (U ∪ P) hUP_mem)
  subst hUeqS
  exact le_antisymm hle_dom hfU_le

/-- Every Hall transport plan `τ` for a row `i` is supported exclusively on pairs `(j, k)`
minimizing `h i j` over all `2`-paths `i → j' → k`. -/
theorem hall_transport_level_support {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (hw : ∀ x, 0 < w x) {h : V → V → ℝ} {i : V}
    (H : RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {τ : V → V → ℝ}
    (hτ_nn : ∀ j k, 0 ≤ τ j k)
    (hτ_supp : ∀ j k, τ j k ≠ 0 → j ∈ outN D i ∧ k ∈ gapN D i ∧ D j k)
    (hτ_out : ∀ j ∈ outN D i, (∑ k ∈ gapN D i, τ j k) = w j * h i j)
    (hτ_gap : ∀ k ∈ gapN D i, (∑ j ∈ outN D i, τ j k) = w k)
    {j0 k0 : V} (hpos : τ j0 k0 ≠ 0) {j' : V} (hj' : j' ∈ outN D i) (hj'k0 : D j' k0) :
    h i j0 ≤ h i j' := by
  by_contra! hlt
  let S : Finset V := (outN D i).filter fun x => h i x ≤ h i j'
  have hj'S : j' ∈ S := mem_filter.mpr ⟨hj', le_rfl⟩
  have hsupp0 := hτ_supp j0 k0 hpos
  have hj0notS : j0 ∉ S := fun hm => not_le.mpr hlt (mem_filter.mp hm).2
  have hk0R : k0 ∈ reachGap D i S := mem_reachGap.mpr ⟨hsupp0.2.1, j', hj'S, hj'k0⟩
  have hzero : (∑ y ∈ reachGap D i ∅, w y) = 0 := by
    have : reachGap D i ∅ = ∅ := by ext k; simp [mem_reachGap]
    simp [this]
  have hsubm : ∀ A B : Finset V,
      (∑ k ∈ reachGap D i (A ∪ B), w k) + (∑ k ∈ reachGap D i (A ∩ B), w k) ≤
        (∑ k ∈ reachGap D i A, w k) + (∑ k ∈ reachGap D i B, w k) := fun A B => by
    simp_rw [reachGap_eq_biUnion]
    exact coverage_submodular (fun k => (hw k).le) _ A B
  have htight := rowRates_lower_level_tight H hzero hw hsubm (h i j')
  change (∑ j ∈ S, w j * h i j) = ∑ k ∈ reachGap D i S, w k at htight
  have hRsub : reachGap D i S ⊆ gapN D i := fun k hk => (mem_reachGap.mp hk).1
  have hSsub : S ⊆ outN D i := filter_subset _ _
  have hLHS : (∑ j ∈ S, w j * h i j) = ∑ k ∈ reachGap D i S, ∑ j ∈ S, τ j k := by
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← hτ_out j (hSsub hj)]
    symm
    refine sum_subset hRsub fun k hk hknot => ?_
    by_contra hne0
    have hjk := (hτ_supp j k hne0).2.2
    exact hknot (mem_reachGap.mpr ⟨hk, j, hj, hjk⟩)
  have hRHS : (∑ k ∈ reachGap D i S, w k) =
      (∑ k ∈ reachGap D i S, ∑ j ∈ S, τ j k) +
      (∑ k ∈ reachGap D i S, ∑ j ∈ outN D i \ S, τ j k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← hτ_gap k (hRsub hk), ← sum_sdiff hSsub, add_comm]
  have hrem0 : (∑ k ∈ reachGap D i S, ∑ j ∈ outN D i \ S, τ j k) = 0 := by linarith
  have hinner0 : (∑ j ∈ outN D i \ S, τ j k0) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => hτ_nn j k).mp hrem0 k0 hk0R
  have hterm0 : τ j0 k0 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun j _ => hτ_nn j k0).mp hinner0 j0
      (mem_sdiff.mpr ⟨hsupp0.1, hj0notS⟩)
  exact hpos hterm0

/-- On the support of any Hall transport plan `τ`, `arcQuote D h i k = 1 / h i j` identically! -/
theorem hall_transport_quote_eq {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (hw : ∀ x, 0 < w x) {h : V → V → ℝ} {i : V}
    (H : RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    (hh_pos : ∀ j ∈ outN D i, 0 < h i j)
    {τ : V → V → ℝ}
    (hτ_nn : ∀ j k, 0 ≤ τ j k)
    (hτ_supp : ∀ j k, τ j k ≠ 0 → j ∈ outN D i ∧ k ∈ gapN D i ∧ D j k)
    (hτ_out : ∀ j ∈ outN D i, (∑ k ∈ gapN D i, τ j k) = w j * h i j)
    (hτ_gap : ∀ k ∈ gapN D i, (∑ j ∈ outN D i, τ j k) = w k)
    {j0 k0 : V} (hpos : τ j0 k0 ≠ 0) :
    arcQuote D h i k0 = 1 / h i j0 := by
  have hsupp0 := hτ_supp j0 k0 hpos
  have hmem0 : j0 ∈ outN D i ∩ inN D k0 := mem_inter.mpr ⟨hsupp0.1, mem_inN.mpr hsupp0.2.2⟩
  have hne : (outN D i ∩ inN D k0).Nonempty := ⟨j0, hmem0⟩
  have hge : 1 / h i j0 ≤ arcQuote D h i k0 := by
    unfold arcQuote
    simp only [hne, ↓reduceDIte]
    exact le_max' _ _ (mem_image_of_mem (fun j => 1 / h i j) hmem0)
  have hle : arcQuote D h i k0 ≤ 1 / h i j0 := by
    rcases arcQuote_cases (D := D) h i k0 with h0 | ⟨j', hj', hj'k0, hqeq⟩
    · rw [h0]; exact div_nonneg zero_le_one (hh_pos j0 hsupp0.1).le
    · rw [hqeq]
      have hmin := hall_transport_level_support hw H hτ_nn hτ_supp hτ_out hτ_gap hpos hj' hj'k0
      exact one_div_le_one_div_of_le (hh_pos j0 hsupp0.1) hmin
  exact le_antisymm hle hge

/-- Helper: every row `i` of a `ShiftCore` has full reach `reachGap D i (outN D i) = gapN D i`
and admits an exact Hall transport plan `τ`. -/
lemma shiftCore_exists_row_transport {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (i : V) :
    ∃ τ : V → V → ℝ,
      (∀ j k, 0 ≤ τ j k) ∧
      (∀ j k, τ j k ≠ 0 → j ∈ outN D i ∧ k ∈ gapN D i ∧ D j k) ∧
      (∀ j ∈ outN D i, (∑ k ∈ gapN D i, τ j k) = w j * h i j) ∧
      (∀ k ∈ gapN D i, (∑ j ∈ outN D i, τ j k) = w k) := by
  have hreach_full : reachGap D i (outN D i) = gapN D i := by
    ext k
    constructor
    · intro hk; exact (mem_reachGap.mp hk).1
    · intro hk
      refine mem_reachGap.mpr ⟨hk, ?_⟩
      rw [gapN_eq_secondOutN C.hB i] at hk
      obtain ⟨_, _, j, hij, hjk⟩ := mem_secondOutN.mp hk
      exact ⟨j, mem_outN.mpr hij, hjk⟩
  have hOne : (outN D i).Nonempty := by
    by_contra hempty
    have heqi := C.heq i
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
    have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
    linarith
  have hgap_pos : 0 < ∑ k ∈ gapN D i, w k := by
    have hfl := shiftCore_coverage_floor C i hOne Subset.rfl
    rw [hreach_full] at hfl
    have hOpos : 0 < ∑ j ∈ outN D i, w j := sum_pos (fun j _ => C.hw_pos j) hOne
    linarith [C.hw_pos i]
  have htot : (∑ j ∈ outN D i, w j * h i j) = ∑ k ∈ gapN D i, w k := by
    rw [(hH i).total, hreach_full]
  refine exists_hall_transport (A := outN D i) (B := gapN D i) (E := D)
    (fun j _ => mul_nonneg (C.hw_pos j).le ((hH i).nn j)) (fun k _ => (C.hw_pos k).le)
    htot (by rw [htot]; exact hgap_pos) (fun S hSO => ?_)
  have hsubm : ∀ A B : Finset V,
      (∑ k ∈ reachGap D i (A ∪ B), w k) + (∑ k ∈ reachGap D i (A ∩ B), w k) ≤
        (∑ k ∈ reachGap D i A, w k) + (∑ k ∈ reachGap D i B, w k) := fun A B => by
    simp_rw [reachGap_eq_biUnion]
    exact coverage_submodular (fun k => (C.hw_pos k).le) _ A B
  exact rowRates_dominated (hH i) C.hw_pos hsubm hSO

/-- **Universal Quote Pushforward Conservation Law:**
On every `ShiftCore D w` with `RowRates` `h`, for EVERY row `i` and EVERY function `F : ℝ → ℝ`:
$$\sum_{k \in Z_i} w_k \, F(Q_{ik}) \;=\; \sum_{j \in O_i} w_j h_{ij} \, F(1 / h_{ij}).$$ -/
theorem rowRates_quote_pushforward {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    (i : V) (F : ℝ → ℝ) :
    (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
      ∑ j ∈ outN D i, w j * h i j * F (1 / h i j) := by
  obtain ⟨τ, hτ_nn, hτ_supp, hτ_out, hτ_gap⟩ := shiftCore_exists_row_transport C hH i
  have hh_pos : ∀ j ∈ outN D i, 0 < h i j := fun j hj => by
    linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
  calc ∑ k ∈ gapN D i, w k * F (arcQuote D h i k)
      = ∑ k ∈ gapN D i, (∑ j ∈ outN D i, τ j k) * F (arcQuote D h i k) :=
        sum_congr rfl fun k hk => by rw [hτ_gap k hk]
    _ = ∑ k ∈ gapN D i, ∑ j ∈ outN D i, τ j k * F (arcQuote D h i k) :=
        sum_congr rfl fun _ _ => sum_mul _ _ _
    _ = ∑ k ∈ gapN D i, ∑ j ∈ outN D i, τ j k * F (1 / h i j) :=
        sum_congr rfl fun k _ => sum_congr rfl fun j _ => by
          by_cases h0 : τ j k = 0
          · simp [h0]
          · rw [hall_transport_quote_eq C.hw_pos (hH i) hh_pos hτ_nn hτ_supp hτ_out hτ_gap h0]
    _ = ∑ j ∈ outN D i, ∑ k ∈ gapN D i, τ j k * F (1 / h i j) := sum_comm
    _ = ∑ j ∈ outN D i, (∑ k ∈ gapN D i, τ j k) * F (1 / h i j) :=
        sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
    _ = ∑ j ∈ outN D i, w j * h i j * F (1 / h i j) :=
        sum_congr rfl fun j hj => by rw [hτ_out j hj]

/-- **Exact Row Quote Sum:** On every `ShiftCore D w`, `∑ k ∈ gapN D i, w k * Q_{ik} = w(outN D i)`. -/
theorem rowRates_quote_sum_eq {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (i : V) :
    (∑ k ∈ gapN D i, w k * arcQuote D h i k) = ∑ j ∈ outN D i, w j := by
  have h1 := rowRates_quote_pushforward C hH i id
  dsimp only [id] at h1
  rw [h1]
  refine sum_congr rfl fun j hj => ?_
  have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
  field_simp

/-- **Reciprocal Quote Anti-Correlation (`∑ w_i w_k Q_{ik} Q_{ki} ≤ w(E)`):**
Combining `hall_transport_quote_eq` with `reciprocal_four_cycle` proves in 10 lines that on every
`ShiftCore D w`, the forward and reverse gap quotes have strictly negative covariance:
$$\sum_{i \in V} w_i \sum_{k \in Z_i} w_k \, Q_{ik} \, Q_{ki} \;\le\; \sum_{i \in V} w_i \sum_{k \in Z_i} w_k.$$ -/
theorem shiftCore_quote_product_le {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k := by
  have hg_ex : ∀ j : V, ∃ g_j, RowRates (fun S => ∑ y ∈ revReachGap D j S, w y) w (inN D j) g_j := fun j =>
    exists_rowRates _ (by
      have : revReachGap D j ∅ = ∅ := by ext k; simp [mem_revReachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hkx⟩ := mem_revReachGap.mp hk
        exact mem_revReachGap.mpr ⟨kg, x, hAB hx, hkx⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (inN D j)
  choose g hG using hg_ex
  have hrevReach_full : ∀ j : V, revReachGap D j (inN D j) = gapN D j := fun j => by
    ext k
    constructor
    · intro hk; exact (mem_revReachGap.mp hk).1
    · intro hk
      refine mem_revReachGap.mpr ⟨hk, ?_⟩
      have hkj : j ∈ secondOutN D k := by
        rw [← gapN_eq_secondOutN C.hB k, gapN_symm]; exact hk
      obtain ⟨_, _, i, hki, hij⟩ := mem_secondOutN.mp hkj
      exact ⟨i, mem_inN.mpr hij, hki⟩
  have hrow : ∀ i : V,
      (∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
        ∑ j ∈ outN D i, w j * g j i := fun i => by
    obtain ⟨τ, hτ_nn, hτ_supp, hτ_out, hτ_gap⟩ := shiftCore_exists_row_transport C hH i
    have hh_pos : ∀ j ∈ outN D i, 0 < h i j := fun j hj => by
      linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    have hrew : (∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) =
        ∑ j ∈ outN D i, ∑ k ∈ gapN D i, (τ j k / h i j) * arcQuote D h k i := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← hτ_gap k hk, sum_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases h0 : τ j k = 0
      · simp [h0]
      · rw [hall_transport_quote_eq C.hw_pos (hH i) hh_pos hτ_nn hτ_supp hτ_out hτ_gap h0]
        ring
    rw [hrew]
    refine sum_le_sum fun j hj => ?_
    have hpt : ∀ k ∈ gapN D i, (τ j k / h i j) * arcQuote D h k i ≤ (τ j k / h i j) * g j i := fun k _ => by
      by_cases h0 : τ j k = 0
      · simp [h0]
      · have hjk : D j k := (hτ_supp j k h0).2.2
        have hq := reciprocal_four_cycle C.hf C.hw_pos hH hG (mem_outN.mp hj) hjk
        exact mul_le_mul_of_nonneg_left hq (div_nonneg (hτ_nn j k) (hh_pos j hj).le)
    refine (sum_le_sum hpt).trans ?_
    rw [← sum_mul, ← sum_div, hτ_out j hj]
    have hsimp : w j * h i j / h i j * g j i = w j * g j i := by
      have hp := (hh_pos j hj).ne'
      field_simp
    exact le_of_eq hsimp
  have hsum1 : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
      ∑ i : V, w i * ∑ j ∈ outN D i, w j * g j i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (C.hw_pos i).le
  have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * g j i) =
      ∑ j : V, w j * ∑ i ∈ inN D j, w i * g j i := by
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * g j i =
        ∑ j : V, if D i j then w i * w j * g j i else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : V, w j * ∑ i ∈ inN D j, w i * g j i =
        ∑ i : V, if D i j then w i * w j * g j i else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  refine hsum1.trans ?_
  rw [hswap]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [(hG j).total, hrevReach_full j]

end LevelSetConservation

/-! ## Section 2: Infinite-Slope Floor (`arcUpperMin`) & Unnormalized `BoxGapHead` Core -/

section UnnormalizedBoxGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimum upper box price along arc `i → j`: `min_{k ∈ Z_i ∩ O_j} max 0 (1 - Q_{ki})`.
Note `0 ≤ arcUpperMin D h i j ≤ arcUpper D h i j`. -/
def arcUpperMin (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i j : V) : ℝ :=
  if hne : ((gapN D i).filter (D j)).Nonempty then
    (((gapN D i).filter (D j)).image (fun k => max (0 : ℝ) (1 - arcQuote D h k i))).min' (hne.image _)
  else 0

lemma arcUpperMin_le_arcUpper {D : V → V → Prop} [DecidableRel D] (h : V → V → ℝ) (i j : V) :
    arcUpperMin D h i j ≤ arcUpper D h i j := by
  unfold arcUpperMin arcUpper
  split_ifs with hne
  · obtain ⟨k, hk⟩ := hne
    exact (min'_le _ _ (mem_image_of_mem (fun k => max (0 : ℝ) (1 - arcQuote D h k i)) hk)).trans
      (le_max' _ _ (mem_image_of_mem (fun k => max (0 : ℝ) (1 - arcQuote D h k i)) hk))
  · exact le_rfl

/-- Every arc `i → j` in a `ShiftCore` reaches at least one gap `k ∈ gapN D i`. -/
lemma shiftCore_arc_reaches_gap {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (C : ShiftCore D w) {i j : V} (hij : D i j) :
    ((gapN D i).filter (D j)).Nonempty := by
  have hfl := shiftCore_coverage_floor C i (singleton_nonempty j) (singleton_subset_iff.mpr (mem_outN.mpr hij))
  have hpos : 0 < ∑ k ∈ reachGap D i {j}, w k := by
    rw [sum_singleton] at hfl
    linarith [C.hw_pos i, C.hw_pos j]
  have hne : (reachGap D i {j}).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨k, hk⟩ := hne
  obtain ⟨hkg, j', hj', hj'k⟩ := mem_reachGap.mp hk
  rw [mem_singleton] at hj'
  subst hj'
  exact ⟨k, mem_filter.mpr ⟨hkg, hj'k⟩⟩

/-- **Infinite-Slope Floor (`Slope(Umin) ≥ 2 D_j + 1` everywhere on `ShiftCore`):**
On EVERY `ShiftCore D w` and at EVERY vertex `j : V`,
$$2 D_j + 1 \;\le\; \sum_{i \in I_j} w_i \, U^{\min}_{ij} \;\le\; \sum_{i \in I_j} w_i \, U_{ij}.$$
Hence exhibiting a SINGLE vertex `j` with `∑ i ∈ inN D j, w i * arcUpperMin D h i j < 2 D_j + 1`
immediately refutes `ShiftCore`! -/
theorem shiftCore_slope_umin_ge {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) (j : V) :
    2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1 ≤
      ∑ i ∈ inN D j, w i * arcUpperMin D h i j := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hg_ex : ∀ u : V, ∃ g_u, RowRates (fun S => ∑ y ∈ revReachGap D u S, w y) w (inN D u) g_u := fun u =>
    exists_rowRates _ (by
      have : revReachGap D u ∅ = ∅ := by ext k; simp [mem_revReachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hkx⟩ := mem_revReachGap.mp hk
        exact mem_revReachGap.mpr ⟨kg, x, hAB hx, hkx⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (inN D u)
  choose g hG using hg_ex
  have hrevReach_full : revReachGap D j (inN D j) = gapN D j := by
    ext k
    constructor
    · intro hk; exact (mem_revReachGap.mp hk).1
    · intro hk
      refine mem_revReachGap.mpr ⟨hk, ?_⟩
      have hkj : j ∈ secondOutN D k := by
        rw [← gapN_eq_secondOutN C.hB k, gapN_symm]; exact hk
      obtain ⟨_, _, i, hki, hij⟩ := mem_secondOutN.mp hkj
      exact ⟨i, mem_inN.mpr hij, hki⟩
  have hpt : ∀ i ∈ inN D j, 1 - g j i ≤ arcUpperMin D h i j := fun i hi => by
    have hij : D i j := mem_inN.mp hi
    have hne := shiftCore_arc_reaches_gap C hij
    unfold arcUpperMin
    simp only [hne, ↓reduceDIte]
    refine le_min' _ (hne.image _) _ fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have hjk : D j k := (mem_filter.mp hk).2
    have hq := reciprocal_four_cycle C.hf C.hw_pos hH hG hij hjk
    exact le_trans (by linarith) (le_max_right 0 (1 - arcQuote D h k i))
  have hsum_le : (∑ i ∈ inN D j, w i * (1 - g j i)) ≤ ∑ i ∈ inN D j, w i * arcUpperMin D h i j :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (C.hw_pos i).le
  have hlhs : (∑ i ∈ inN D j, w i * (1 - g j i)) =
      (∑ i ∈ inN D j, w i) - ∑ k ∈ gapN D j, w k := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, (hG j).total, hrevReach_full]
  have h4 := four_way_sum hf2 w j
  have heq := C.heq j
  linarith

/-- **Unnormalized Free-Routing `BoxGapHead` Primal Bound:**
On EVERY `ShiftCore D w` with `RowRates` `h`, for EVERY nonnegative vertex multiplier `γ ≥ 0`
(NO normalization `∑ w_j γ_j = W` needed!) and EVERY valid nonnegative routing `f i j k ≥ 0`
with `∑ k ∈ gapN D i, f i j k = w j * γ j`, setting `r i k := ∑ j ∈ outN D i, f i j k`:
$$W + \sum_{j \in V} w_j \gamma_j (2 D_j + 1) \;\le\; \sum_{i \in V} w_i \sum_{k \in Z_i}
  \Bigl[(r_{ik} - w_k)_+ (1 - Q_{ki})_+ + (w_k - r_{ik})_+ (Q_{ki} - 1)_+\Bigr].$$ -/
theorem shiftCore_boxGap_bound {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {γ : V → ℝ} (hγ_nn : ∀ j, 0 ≤ γ j) {f : V → V → V → ℝ}
    (hf_nn : ∀ i j k, 0 ≤ f i j k)
    (hf_supp : ∀ i j k, f i j k ≠ 0 → j ∈ outN D i ∧ k ∈ gapN D i ∧ D j k)
    (hf_row : ∀ i, ∀ j ∈ outN D i, (∑ k ∈ gapN D i, f i j k) = w j * γ j) :
    (∑ v : V, w v) + (∑ j : V, w j * γ j * (2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1)) ≤
      ∑ i : V, w i * ∑ k ∈ gapN D i,
        (max (0 : ℝ) ((∑ j ∈ outN D i, f i j k) - w k) * max (0 : ℝ) (1 - arcQuote D h k i) +
         max (0 : ℝ) (w k - (∑ j ∈ outN D i, f i j k)) * max (0 : ℝ) (arcQuote D h k i - 1)) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hg_ex : ∀ j : V, ∃ g_j, RowRates (fun S => ∑ y ∈ revReachGap D j S, w y) w (inN D j) g_j := fun j =>
    exists_rowRates _ (by
      have : revReachGap D j ∅ = ∅ := by ext k; simp [mem_revReachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hkx⟩ := mem_revReachGap.mp hk
        exact mem_revReachGap.mpr ⟨kg, x, hAB hx, hkx⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (inN D j)
  choose g hG using hg_ex
  have hrevReach_full : ∀ j : V, revReachGap D j (inN D j) = gapN D j := fun j => by
    ext k
    constructor
    · intro hk; exact (mem_revReachGap.mp hk).1
    · intro hk
      refine mem_revReachGap.mpr ⟨hk, ?_⟩
      have hkj : j ∈ secondOutN D k := by
        rw [← gapN_eq_secondOutN C.hB k, gapN_symm]; exact hk
      obtain ⟨_, _, i, hki, hij⟩ := mem_secondOutN.mp hkj
      exact ⟨i, mem_inN.mpr hij, hki⟩
  let r : V → V → ℝ := fun i k => ∑ j ∈ outN D i, f i j k
  have hr_sum : ∀ i : V, ∑ k ∈ gapN D i, r i k = ∑ j ∈ outN D i, w j * γ j := fun i => by
    dsimp only [r]
    rw [sum_comm]
    exact sum_congr rfl fun j hj => hf_row i j hj
  -- Step 1: 4-cycle reciprocal bound `∑_i w_i ∑_k r i k * Q_{ki} ≤ ∑_j w_j γ_j * w(gapN D j)`:
  have hprod_le : (∑ i : V, w i * ∑ k ∈ gapN D i, r i k * arcQuote D h k i) ≤
      ∑ j : V, w j * γ j * ∑ k ∈ gapN D j, w k := by
    have hrow : ∀ i : V, (∑ k ∈ gapN D i, r i k * arcQuote D h k i) ≤
        ∑ j ∈ outN D i, w j * γ j * g j i := fun i => by
      dsimp only [r]
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hpt : ∀ k ∈ gapN D i, f i j k * arcQuote D h k i ≤ f i j k * g j i := fun k _ => by
        by_cases h0 : f i j k = 0
        · simp [h0]
        · have hjk : D j k := (hf_supp i j k h0).2.2
          have hq := reciprocal_four_cycle C.hf C.hw_pos hH hG (mem_outN.mp hj) hjk
          exact mul_le_mul_of_nonneg_left hq (hf_nn i j k)
      refine (sum_le_sum hpt).trans ?_
      rw [← sum_mul, hf_row i j hj]
    have hsum1 := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hrow i) (C.hw_pos i).le
    have hswap : (∑ i : V, w i * ∑ j ∈ outN D i, w j * γ j * g j i) =
        ∑ j : V, w j * γ j * ∑ i ∈ inN D j, w i * g j i := by
      have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * γ j * g j i =
          ∑ j : V, if D i j then w i * (w j * γ j * g j i) else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]
      have hb : ∀ j : V, w j * γ j * ∑ i ∈ inN D j, w i * g j i =
          ∑ i : V, if D i j then w i * (w j * γ j * g j i) else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    refine hsum1.trans ?_
    rw [hswap]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [(hG j).total, hrevReach_full j]
  -- Step 2: Exact quote sum `∑_i w_i ∑_k w_k Q_{ki} = ∑_i w_i * w(outN D i)`:
  have hQ_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
      ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
    have hswap : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
        ∑ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i := by
      have ha : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i =
          ∑ k : V, if k ∈ gapN D i then w k * (w i * arcQuote D h k i) else 0 := fun i => by
        rw [mul_sum, ← sum_filter]; refine sum_congr (by ext k; simp) fun k _ => by ring
      have hb : ∀ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i =
          ∑ i : V, if i ∈ gapN D k then w k * (w i * arcQuote D h k i) else 0 := fun k => by
        rw [mul_sum, ← sum_filter]; refine sum_congr (by ext i; simp) fun i _ => rfl
      simp_rw [ha, hb]; rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
        by_cases hki : k ∈ gapN D i
        · simp [hki, gapN_symm.mp hki]
        · simp [hki, mt gapN_symm.mpr hki]
    rw [hswap]
    exact sum_congr rfl fun k _ => by rw [rowRates_quote_sum_eq C hH k]
  -- Step 3: Pointwise elementary bound `(r - w) * (1 - Q) ≤ (r - w)_+ (1 - Q)_+ + (w - r)_+ (Q - 1)_+`:
  have hpt_cost : ∀ a b : ℝ, a * b ≤ max 0 a * max 0 b + max 0 (-a) * max 0 (-b) := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonpos.mpr ha), zero_mul, add_zero]
    · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonpos.mpr ha), mul_zero, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ha hb
    · rw [max_eq_left ha, max_eq_right hb, max_eq_left (neg_nonpos.mpr hb), zero_mul, mul_zero, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg ha hb
    · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonneg.mpr ha),
        max_eq_right (neg_nonneg.mpr hb), zero_mul, zero_add]
      linarith
  have hcost_ge : (∑ i : V, w i * ∑ k ∈ gapN D i, (r i k - w k) * (1 - arcQuote D h k i)) ≤
      ∑ i : V, w i * ∑ k ∈ gapN D i,
        (max (0 : ℝ) (r i k - w k) * max (0 : ℝ) (1 - arcQuote D h k i) +
         max (0 : ℝ) (w k - r i k) * max (0 : ℝ) (arcQuote D h k i - 1)) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (C.hw_pos i).le
    have h1 := hpt_cost (r i k - w k) (1 - arcQuote D h k i)
    rwa [show -(r i k - w k) = w k - r i k by ring,
      show -(1 - arcQuote D h k i) = arcQuote D h k i - 1 by ring] at h1
  -- Step 4: Expand `∑ w_i ∑ (r i k - w k) * (1 - Q_{ki})` and finish!
  have hexpand : (∑ i : V, w i * ∑ k ∈ gapN D i, (r i k - w k) * (1 - arcQuote D h k i)) =
      (∑ i : V, w i * ∑ k ∈ gapN D i, r i k) -
      (∑ i : V, w i * ∑ k ∈ gapN D i, r i k * arcQuote D h k i) -
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k) +
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) := by
    have hpt : ∀ i : V,
        w i * ∑ k ∈ gapN D i, (r i k - w k) * (1 - arcQuote D h k i) =
          w i * (∑ k ∈ gapN D i, r i k) -
          w i * (∑ k ∈ gapN D i, r i k * arcQuote D h k i) -
          w i * (∑ k ∈ gapN D i, w k) +
          w i * (∑ k ∈ gapN D i, w k * arcQuote D h k i) := fun i => by
      have hin : ∑ k ∈ gapN D i, (r i k - w k) * (1 - arcQuote D h k i) =
          (∑ k ∈ gapN D i, r i k) - (∑ k ∈ gapN D i, r i k * arcQuote D h k i) -
          (∑ k ∈ gapN D i, w k) + (∑ k ∈ gapN D i, w k * arcQuote D h k i) := by
        have h1 : ∀ k, (r i k - w k) * (1 - arcQuote D h k i) =
            ((r i k - r i k * arcQuote D h k i) - w k) + w k * arcQuote D h k i := fun _ => by ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib]
      rw [hin]; ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib]
  have hAr_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, r i k) = ∑ j : V, w j * γ j * ∑ i ∈ inN D j, w i := by
    simp_rw [hr_sum]
    have ha : ∀ i : V, w i * ∑ j ∈ outN D i, w j * γ j =
        ∑ j : V, if D i j then w i * (w j * γ j) else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]
    have hb : ∀ j : V, w j * γ j * ∑ i ∈ inN D j, w i =
        ∑ i : V, if D i j then w i * (w j * γ j) else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  have hcomb : (∑ j : V, w j * γ j * ∑ i ∈ inN D j, w i) -
      (∑ j : V, w j * γ j * ∑ k ∈ gapN D j, w k) =
      ∑ j : V, w j * γ j * (2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h4 := four_way_sum hf2 w j
    have heq := C.heq j
    have hlin : (∑ i ∈ inN D j, w i) - (∑ k ∈ gapN D j, w k) =
        2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1 := by linarith
    calc w j * γ j * (∑ i ∈ inN D j, w i) - w j * γ j * (∑ k ∈ gapN D j, w k)
        = w j * γ j * ((∑ i ∈ inN D j, w i) - (∑ k ∈ gapN D j, w k)) := by ring
      _ = w j * γ j * (2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1) := by rw [hlin]
  have hquad := shiftCore_quadratic_gap C
  have _ := hγ_nn
  linarith

/-- **Explicit Unnormalized `BoxGapHead` Dual Witness on Every `ShiftCore`:**
On EVERY `ShiftCore D w` with `RowRates` `h`, the explicit box corner `t*(i, k) := 1 - Q_{ki}`
simultaneously satisfies:
- Box bounds: `min 0 (1 - Q_{ki}) ≤ t*(i, k) ≤ max 0 (1 - Q_{ki})`,
- `(I)`: `∀ j, 2 D_j + 1 ≤ ∑ i ∈ inN D j, w i * z*(i, j)` (with `z*(i, j) ≤ t*(i, k)` on all `2`-paths),
- `(II)`: `∑ i, w i * ∑ k ∈ gapN D i, w k * t*(i, k) = -W ≤ -W`.
Hence refuting `(I) + (II)` immediately refutes `ShiftCore` without any minimax step! -/
theorem shiftCore_exists_unnormalized_gap_witness {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) :
    ∃ (t z : V → V → ℝ),
      (∀ i, ∀ k ∈ gapN D i, min (0 : ℝ) (1 - arcQuote D h k i) ≤ t i k ∧
        t i k ≤ max (0 : ℝ) (1 - arcQuote D h k i)) ∧
      (∀ i, ∀ j ∈ outN D i, ∀ k ∈ gapN D i, D j k → z i j ≤ t i k) ∧
      (∀ j : V, 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1 ≤
        ∑ i ∈ inN D j, w i * z i j) ∧
      (∑ i : V, w i * ∑ k ∈ gapN D i, w k * t i k) ≤ -(∑ v : V, w v) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hg_ex : ∀ j : V, ∃ g_j, RowRates (fun S => ∑ y ∈ revReachGap D j S, w y) w (inN D j) g_j := fun j =>
    exists_rowRates _ (by
      have : revReachGap D j ∅ = ∅ := by ext k; simp [mem_revReachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hkx⟩ := mem_revReachGap.mp hk
        exact mem_revReachGap.mpr ⟨kg, x, hAB hx, hkx⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (inN D j)
  choose g hG using hg_ex
  have hrevReach_full : ∀ j : V, revReachGap D j (inN D j) = gapN D j := fun j => by
    ext k
    constructor
    · intro hk; exact (mem_revReachGap.mp hk).1
    · intro hk
      refine mem_revReachGap.mpr ⟨hk, ?_⟩
      have hkj : j ∈ secondOutN D k := by
        rw [← gapN_eq_secondOutN C.hB k, gapN_symm]; exact hk
      obtain ⟨_, _, i, hki, hij⟩ := mem_secondOutN.mp hkj
      exact ⟨i, mem_inN.mpr hij, hki⟩
  refine ⟨fun i k => 1 - arcQuote D h k i, fun i j => 1 - g j i, ?_, ?_, ?_, ?_⟩
  · intro i k _
    exact ⟨min_le_right 0 _, le_max_right 0 _⟩
  · intro i j hj k _ hjk
    have hq := reciprocal_four_cycle C.hf C.hw_pos hH hG (mem_outN.mp hj) hjk
    linarith
  · intro j
    have hlhs : (∑ i ∈ inN D j, w i * (1 - g j i)) =
        (∑ i ∈ inN D j, w i) - ∑ k ∈ gapN D j, w k := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, (hG j).total, hrevReach_full j]
    have h4 := four_way_sum hf2 w j
    have heq := C.heq j
    linarith
  · have hQ_eq : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
        ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
      have hswap : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
          ∑ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i := by
        have ha : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i =
            ∑ k : V, if k ∈ gapN D i then w k * (w i * arcQuote D h k i) else 0 := fun i => by
          rw [mul_sum, ← sum_filter]; refine sum_congr (by ext k; simp) fun k _ => by ring
        have hb : ∀ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i =
            ∑ i : V, if i ∈ gapN D k then w k * (w i * arcQuote D h k i) else 0 := fun k => by
          rw [mul_sum, ← sum_filter]; refine sum_congr (by ext i; simp) fun i _ => rfl
        simp_rw [ha, hb]; rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
          by_cases hki : k ∈ gapN D i
          · simp [hki, gapN_symm.mp hki]
          · simp [hki, mt gapN_symm.mpr hki]
      rw [hswap]
      exact sum_congr rfl fun k _ => by rw [rowRates_quote_sum_eq C hH k]
    have hexp : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * (1 - arcQuote D h k i)) =
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k) - ∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sub, sum_sub_distrib]
    have hquad := shiftCore_quadratic_gap C
    linarith

end UnnormalizedBoxGap

/-! ## Section 3: Master Reductions of Full Literal `CH(3)` -/

section MasterBoxGapCH3

/-- Internal helper extracting the full prime-Kirchhoff-conservation package from any literal `CH(3)` counterexample. -/
private theorem exists_full_prime_kirchhoff_core {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 0 < r) (hsize : n ≤ 3 * r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbad : ¬ CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r)) :
    ∃ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) (_ : DecidableRel D)
      (w : Fin m → ℝ) (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
      ShiftCore D w ∧
      IsStronglyConnected D ∧
      (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) ∧
      (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) ∧
      (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) ∧
      (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) ∧
      (∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
        ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)) ∧
      ((∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
        ∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) ∧
      KirchhoffPotential D w g ∧
      (∃ u v : Fin m, g u < g v) ∧
      (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) := by
  have h2 : ¬ n ≤ 2 * r := fun hle => hbad (ch_q_le_two hn hr hloop hdeg hle)
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk hle => ch_noCycle_to_isQFree hloop hbad k hk (hle.trans hq)
  have hfail : ShiftFail3 n := by
    refine ⟨hn, chAdj G n, inferInstance, hfree, fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hdv : (r : ℝ) ≤ ((outN (chAdj G n) i).card : ℝ) := by
      exact_mod_cast ch_minOutdeg_to_finset_card hdeg i
    have hn_le : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hsize
    linarith
  obtain ⟨m, hm, D, _, w, C⟩ := exists_shiftCore_of_shiftFail3 hfail
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hh_ex : ∀ i : Fin m, ∃ h_i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) h_i := fun i =>
    exists_rowRates _ (by
      have : reachGap D i ∅ = ∅ := by ext k; simp [mem_reachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hkx⟩ := mem_reachGap.mp hk
        exact mem_reachGap.mpr ⟨kg, x, hAB hx, hkx⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (outN D i)
  choose h hH using hh_ex
  have hsc : IsStronglyConnected D := shiftCore_stronglyConnected C
  have hprime : ∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False :=
    fun M hmod h2m hlt => shiftCore_isPrime C hmod h2m (by simpa using hlt)
  have hdef := shiftCore_exists_deficit_le_neg_one C
  have hfloor : ∀ i : Fin m, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j :=
    fun i _ hj => shiftCore_rates_gt_two_thirds C i (hH i) hj
  have hpush : ∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
      ∑ j ∈ outN D i, w j * h i j * F (1 / h i j) :=
    fun i F => rowRates_quote_pushforward C hH i F
  have hcorr := shiftCore_quote_product_le C hH
  obtain ⟨g, hK, ⟨u, v, huv⟩⟩ := exists_kirchhoff_potential C
  have hdir_pos : 0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2 := by
    rw [← kirchhoff_dirichlet_energy hK]
    refine kirchhoff_monotone_rhs_pos hsc C.hw_pos hK (φ := fun j => (g j) ^ 2) ?_ ?_
    · intro a b hab
      exact sq_le_sq' (by linarith [hK.pos a, hK.pos b]) hab
    · exact ⟨u, v, sq_lt_sq' (by linarith [hK.pos u, hK.pos v]) huv⟩
  exact ⟨m, hm, D, inferInstance, w, h, g, C, hsc, hprime, hdef, hH, hfloor, hpush, hcorr, hK,
    ⟨u, v, huv⟩, hdir_pos⟩

/-- **Master 1-Line Peak-Overflow Reduction of Full Literal `CH(3)` (Unclipped Collapse of `ArcSavings`):**
Combining `peak_cap` (`∑ i ∈ inN D j, w i * arcPeak D h i j ≤ w(gapN D j)`) with the full
prime-Kirchhoff-conservation package reduces **full literal `CH(3)`** for all `n, r` with `n ≤ 3 * r`
to exhibiting a SINGLE vertex `j` with `w(gapN D j) < ∑ i ∈ inN D j, w i * arcPeak D h i j`! -/
theorem literal_CH3_of_peak_overflow
    (hPeak :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        (∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
          ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)) →
        ((∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
          ∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) →
        KirchhoffPotential D w g →
        (∃ u v : Fin m, g u < g v) →
        (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) →
        ∃ j : Fin m, (∑ k ∈ gapN D j, w k) < ∑ i ∈ inN D j, w i * arcPeak D h i j) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n r G hn hr hsize hloop hdeg
  by_contra hbad
  obtain ⟨m, hm, D, _, w, h, g, C, hsc, hprime, hdef, hH, hfloor, hpush, hcorr, hK, hnc, hdir⟩ :=
    exists_full_prime_kirchhoff_core hn hr hsize hloop hdeg hbad
  obtain ⟨j, hj⟩ := hPeak m hm D w h g C hsc hprime hdef hH hfloor hpush hcorr hK hnc hdir
  linarith [peak_cap C.hf C.hw_pos hH j]

/-- **Master 1-Line Single-Vertex Slope Reduction of Full Literal `CH(3)`:**
If every prime, strongly connected, non-Eulerian, maximal `3`-free `ShiftCore D w` (equipped with
`h > 2 / 3`, quote pushforward conservation, reciprocal quote anti-correlation, and Kirchhoff `g`)
admits a SINGLE vertex `j` with `∑ i ∈ inN D j, w i * arcUpperMin D h i j < 2 D_j + 1`, then
**full literal `CH(3)`** holds for all `n, r` with `n ≤ 3 * r`! -/
theorem literal_CH3_of_slope_umin_lt
    (hSlope :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        (∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
          ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)) →
        ((∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
          ∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) →
        KirchhoffPotential D w g →
        (∃ u v : Fin m, g u < g v) →
        (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) →
        ∃ j : Fin m, (∑ i ∈ inN D j, w i * arcUpperMin D h i j) <
          2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n r G hn hr hsize hloop hdeg
  by_contra hbad
  obtain ⟨m, hm, D, _, w, h, g, C, hsc, hprime, hdef, hH, hfloor, hpush, hcorr, hK, hnc, hdir⟩ :=
    exists_full_prime_kirchhoff_core hn hr hsize hloop hdeg hbad
  obtain ⟨j, hj⟩ := hSlope m hm D w h g C hsc hprime hdef hH hfloor hpush hcorr hK hnc hdir
  linarith [shiftCore_slope_umin_ge C hH j]

/-- **Master Unnormalized `BoxGapHead` Primal Reduction of Full Literal `CH(3)`:**
To prove **full literal `CH(3)`**, it suffices to exhibit ANY nonnegative vertex multiplier `γ ≥ 0`
(no normalization needed!) and valid routing `f i j k ≥ 0` with `P_+(f) < W + ∑ j, w_j γ_j (2 D_j + 1)`. -/
theorem literal_CH3_of_boxGap_primal
    (hPrimal :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        (∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
          ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)) →
        ((∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
          ∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) →
        KirchhoffPotential D w g →
        (∃ u v : Fin m, g u < g v) →
        (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) →
        ∃ (γ : Fin m → ℝ) (f : Fin m → Fin m → Fin m → ℝ),
          (∀ j, 0 ≤ γ j) ∧
          (∀ i j k, 0 ≤ f i j k) ∧
          (∀ i j k, f i j k ≠ 0 → j ∈ outN D i ∧ k ∈ gapN D i ∧ D j k) ∧
          (∀ i, ∀ j ∈ outN D i, (∑ k ∈ gapN D i, f i j k) = w j * γ j) ∧
          (∑ i : Fin m, w i * ∑ k ∈ gapN D i,
            (max (0 : ℝ) ((∑ j ∈ outN D i, f i j k) - w k) * max (0 : ℝ) (1 - arcQuote D h k i) +
             max (0 : ℝ) (w k - (∑ j ∈ outN D i, f i j k)) * max (0 : ℝ) (arcQuote D h k i - 1))) <
          (∑ v : Fin m, w v) +
            ∑ j : Fin m, w j * γ j * (2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1)) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n r G hn hr hsize hloop hdeg
  by_contra hbad
  obtain ⟨m, hm, D, _, w, h, g, C, hsc, hprime, hdef, hH, hfloor, hpush, hcorr, hK, hnc, hdir⟩ :=
    exists_full_prime_kirchhoff_core hn hr hsize hloop hdeg hbad
  obtain ⟨γ, f, hγ_nn, hf_nn, hf_supp, hf_row, hlt⟩ :=
    hPrimal m hm D w h g C hsc hprime hdef hH hfloor hpush hcorr hK hnc hdir
  linarith [shiftCore_boxGap_bound C hH hγ_nn hf_nn hf_supp hf_row]

/-- **Master Unnormalized `BoxGapHead` Dual Reduction `(I) + (II)` of Full Literal `CH(3)`:**
To prove **full literal `CH(3)`** for all `n, r` with `n ≤ 3 * r`, it suffices to refute the 2-line
dual system `(I) + (II)` on every prime, strongly connected, non-Eulerian, maximal `3`-free
`ShiftCore D w` equipped with `h > 2 / 3`, quote pushforward conservation, reciprocal quote
anti-correlation, and Kirchhoff potential `g`. -/
theorem literal_CH3_of_no_unnormalized_gap_witness
    (hNoWitness :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        (∀ i (F : ℝ → ℝ), (∑ k ∈ gapN D i, w k * F (arcQuote D h i k)) =
          ∑ j ∈ outN D i, w j * h i j * F (1 / h i j)) →
        ((∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * arcQuote D h i k * arcQuote D h k i) ≤
          ∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) →
        KirchhoffPotential D w g →
        (∃ u v : Fin m, g u < g v) →
        (0 < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (g j - g i) ^ 2) →
        ∀ (t z : Fin m → Fin m → ℝ),
          (∀ i, ∀ k ∈ gapN D i, min (0 : ℝ) (1 - arcQuote D h k i) ≤ t i k ∧
            t i k ≤ max (0 : ℝ) (1 - arcQuote D h k i)) →
          (∀ i, ∀ j ∈ outN D i, ∀ k ∈ gapN D i, D j k → z i j ≤ t i k) →
          (∀ j : Fin m, 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) + 1 ≤
            ∑ i ∈ inN D j, w i * z i j) →
          (∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k * t i k) ≤ -(∑ v : Fin m, w v) →
          False) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n r G hn hr hsize hloop hdeg
  by_contra hbad
  obtain ⟨m, hm, D, _, w, h, g, C, hsc, hprime, hdef, hH, hfloor, hpush, hcorr, hK, hnc, hdir⟩ :=
    exists_full_prime_kirchhoff_core hn hr hsize hloop hdeg hbad
  obtain ⟨t, z, hbox, hbelow, hI, hII⟩ := shiftCore_exists_unnormalized_gap_witness C hH
  exact hNoWitness m hm D w h g C hsc hprime hdef hH hfloor hpush hcorr hK hnc hdir t z hbox hbelow hI hII

end MasterBoxGapCH3

end

/-! ## Section 4: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.rowRates_lower_level_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rowRates_lower_level_tight

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.rowRates_quote_pushforward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rowRates_quote_pushforward

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.rowRates_quote_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rowRates_quote_sum_eq

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.shiftCore_quote_product_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_quote_product_le

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.shiftCore_slope_umin_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_slope_umin_ge

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.shiftCore_boxGap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_boxGap_bound

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.literal_CH3_of_peak_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_peak_overflow

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.literal_CH3_of_slope_umin_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_slope_umin_lt

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.literal_CH3_of_boxGap_primal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_boxGap_primal

/--
info: 'LeanCH.DirectCapstone.Q3BoxGapCore.literal_CH3_of_no_unnormalized_gap_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_no_unnormalized_gap_witness

end LeanCH.DirectCapstone.Q3BoxGapCore
