import checkpoints.direct_capstone.DirectCH.Q3DualMaximalCore

/-! # Pure Arc-Only Single-Vector & Single-Vertex Closure Reduction for Full Literal `CH(3)`

Fusing the shifted minimal-order reduction (`(I + 3 A) w = (W + 1) 1`), greedy submodular
coverage rates `h i j > 2 / 3`, 4-cycle reciprocal duality (`arcQuote D h k i ≤ g j i`), and
exact continuous Hall row transport (`∑_{j ∈ O_i} w_j h_{ij} z_{ij} ≤ ∑_{k ∈ Z_i} w_k t_{ik}`),
this module **eliminates all gap variables `t_{ik}` and all routing flows `p_{ik}`** from
the signed `HeadTest` reduction of full literal `CH(3)`.

### Main Verified Theorems (Zero `sorry`, Exact `[propext, Classical.choice, Quot.sound]`):
1. **`exists_shifted_maximal_core`:** Any counterexample to full literal `CH(3)` produces a
   minimum-order maximal `3`-free digraph `(Fin m, D)` with strictly positive `w : Fin m → ℝ`
   (`W := ∑ w`), exact shifted equalizer `w i + 3 * w(outN D i) = W + 1` everywhere, and
   full proper-subset shifted minimality.
2. **`exists_hall_transport`:** Exact continuous Hall transport plan `τ ≥ 0` via Sion minimax.
3. **`pure_arc_primal_implies_false` & `pure_arc_dual_implies_primal`:** Proves directly via
   `f i j k = (γ j / h i j) * τ i j k` that the **Pure Arc-Only Primal** (a single vector
   `γ ≥ 0`, `∑ w_j γ_j = W`) is implied by the **Pure Arc-Only Dual** (`∀ z ∈ [L, U], ∃ j, ...`)
   and immediately refutes the minimal shifted core (`2 * W ≤ 0`).
4. **`exists_circulation_argmax_bound`:** Unconditional 4-line circulation-argmax lemma for any
   strictly positive matrix `M : V → V → ℝ`.
5. **`literal_CH3_of_pure_arc_primal` & `literal_CH3_of_pure_arc_dual`:** Master reductions of
   full literal `CH(3)` (`n ≤ 3 * r`, all `r`) directly to the single Pure Arc-Only inequality.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3ArcHeadClosure

open Finset
open scoped Classical Matrix
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3DualMaximalCore

noncomputable section

/-! ## Section 1: Greedy Submodular Coverage Rates, 4-Cycle Reciprocal Bound, & Hall Transport -/

section CoverageAndTransport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-neighbor (gap) set of vertex `i` in `D`: distinct vertices with neither `D i k` nor `D k i`. -/
def gapN (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  univ.filter fun k => k ≠ i ∧ ¬ D i k ∧ ¬ D k i

lemma mem_gapN {D : V → V → Prop} [DecidableRel D] {i k : V} :
    k ∈ gapN D i ↔ k ≠ i ∧ ¬ D i k ∧ ¬ D k i := by
  simp [gapN]

lemma gapN_symm {D : V → V → Prop} [DecidableRel D] {i k : V} :
    k ∈ gapN D i ↔ i ∈ gapN D k := by
  simp [mem_gapN, ne_comm, and_comm]

/-- On a maximal `3`-free digraph, `gapN D i = secondOutN D i`. -/
lemma gapN_eq_secondOutN {D : V → V → Prop} [DecidableRel D]
    (hB : ∀ v : V, secondOutN D v = univ \ insert v (outN D v ∪ inN D v)) (i : V) :
    gapN D i = secondOutN D i := by
  rw [hB i]
  ext k
  simp only [mem_gapN, mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_outN, mem_inN]
  tauto

/-- Four-way partition mass identity on any `2`-free digraph. -/
lemma four_way_sum {D : V → V → Prop} [DecidableRel D] (hf2 : IsQFree D 2)
    (w : V → ℝ) (i : V) :
    w i + (∑ j ∈ outN D i, w j) + (∑ j ∈ inN D i, w j) + (∑ k ∈ gapN D i, w k) = ∑ v : V, w v := by
  have hirr : ¬ D i i := isQFree_irrefl (by omega) hf2 i
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hd1 : Disjoint ({i} : Finset V) (outN D i) := by
    rw [disjoint_singleton_left, mem_outN]; exact hirr
  have hd2 : Disjoint ({i} ∪ outN D i) (inN D i) := by
    rw [disjoint_left]
    intro x hx hxi
    simp only [mem_union, mem_singleton, mem_outN] at hx
    rw [mem_inN] at hxi
    rcases hx with rfl | hox
    · exact hirr hxi
    · exact hasym i x hox hxi
  have hd3 : Disjoint (({i} ∪ outN D i) ∪ inN D i) (gapN D i) := by
    rw [disjoint_left]
    intro x hx hxg
    simp only [mem_union, mem_singleton, mem_outN, mem_inN] at hx
    rw [mem_gapN] at hxg
    rcases hx with (rfl | hox) | hix
    · exact hxg.1 rfl
    · exact hxg.2.1 hox
    · exact hxg.2.2 hix
  have hunion : (({i} ∪ outN D i) ∪ inN D i) ∪ gapN D i = univ := by
    ext x
    simp only [mem_union, mem_singleton, mem_outN, mem_inN, mem_gapN, mem_univ, iff_true]
    by_cases h1 : x = i
    · left; left; left; exact h1
    · by_cases h2 : D i x
      · left; left; right; exact h2
      · by_cases h3 : D x i
        · left; right; exact h3
        · right; exact ⟨h1, h2, h3⟩
  rw [← hunion, sum_union hd3, sum_union hd2, sum_union hd1, sum_singleton]

/-- Targets in `gapN D i` reached in one step from `S ⊆ outN D i`. -/
def reachGap (D : V → V → Prop) [DecidableRel D] (i : V) (S : Finset V) : Finset V :=
  (gapN D i).filter fun k => ∃ j ∈ S, D j k

lemma mem_reachGap {D : V → V → Prop} [DecidableRel D] {i k : V} {S : Finset V} :
    k ∈ reachGap D i S ↔ k ∈ gapN D i ∧ ∃ j ∈ S, D j k := by
  simp [reachGap]

/-- Targets in `gapN D i` reaching `S ⊆ inN D i` in one step (reverse coverage). -/
def revReachGap (D : V → V → Prop) [DecidableRel D] (i : V) (S : Finset V) : Finset V :=
  (gapN D i).filter fun k => ∃ j ∈ S, D k j

lemma mem_revReachGap {D : V → V → Prop} [DecidableRel D] {i k : V} {S : Finset V} :
    k ∈ revReachGap D i S ↔ k ∈ gapN D i ∧ ∃ j ∈ S, D k j := by
  simp [revReachGap]

/-- Greedy rate witness structure. -/
structure RowRates (f : Finset V → ℝ) (w : V → ℝ) (X : Finset V) (h : V → ℝ) : Prop where
  nn : ∀ j, 0 ≤ h j
  total : (∑ j ∈ X, w j * h j) = f X
  witness : ∀ j ∈ X, ∃ P ⊆ X, j ∈ P ∧ ∀ T ⊆ P, f P - f (P \ T) ≤ h j * ∑ x ∈ T, w x

omit [Fintype V] in
theorem exists_rowRates (f : Finset V → ℝ) (hzero : f ∅ = 0) (hmono : Monotone f)
    {w : V → ℝ} (hw : ∀ j, 0 < w j) (X : Finset V) : ∃ h, RowRates f w X h := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simp [hzero], by simp⟩
    let A := X.powerset.filter Finset.Nonempty
    let rate (T : Finset V) : ℝ := (f X - f (X \ T)) / ∑ j ∈ T, w j
    have hmem (T : Finset V) (hsub : T ⊆ X) (ht : T.Nonempty) : T ∈ A :=
      mem_filter.mpr ⟨mem_powerset.mpr hsub, ht⟩
    obtain ⟨T, hT, hmax⟩ := exists_max_image A rate ⟨X, hmem X Subset.rfl hne⟩
    obtain ⟨hTpow, hTne⟩ := mem_filter.mp hT
    have hTsub : T ⊆ X := mem_powerset.mp hTpow
    have hsumpos : ∀ Y : Finset V, Y.Nonempty → 0 < ∑ j ∈ Y, w j :=
      fun Y hY => sum_pos (fun j _ => hw j) hY
    have hnn : 0 ≤ rate T :=
      div_nonneg (sub_nonneg.mpr (hmono sdiff_subset)) (hsumpos T hTne).le
    have hexactT : rate T * ∑ j ∈ T, w j = f X - f (X \ T) :=
      div_mul_cancel₀ _ (hsumpos T hTne).ne'
    obtain ⟨g, hg⟩ := ih (X \ T) (sdiff_ssubset hTsub hTne)
    let h : V → ℝ := fun j => if j ∈ T then rate T else g j
    refine ⟨h, ?_, ?_, ?_⟩
    · intro j; dsimp only [h]; split_ifs; exacts [hnn, hg.nn j]
    · have hold : ∑ j ∈ X \ T, w j * h j = f (X \ T) := by
        refine Eq.trans (sum_congr rfl fun j hj => ?_) hg.total
        simp [h, (mem_sdiff.mp hj).2]
      have hadd : ∑ j ∈ T, w j * h j = rate T * ∑ j ∈ T, w j := by
        rw [mul_sum]; refine sum_congr rfl fun j hj => ?_; simp [h, hj, mul_comm]
      rw [← sum_sdiff hTsub, hold, hadd, hexactT]; ring
    · intro j hj
      by_cases hjT : j ∈ T
      · refine ⟨X, Subset.rfl, hj, fun Y hY => ?_⟩
        rw [show h j = rate T from by simp [h, hjT]]
        rcases Y.eq_empty_or_nonempty with rfl | hYne
        · simp
        · exact (div_le_iff₀ (hsumpos Y hYne)).mp (hmax Y (hmem Y hY hYne))
      · obtain ⟨P, hPsub, hjP, hP⟩ := hg.witness j (mem_sdiff.mpr ⟨hj, hjT⟩)
        rw [show h j = g j from by simp [h, hjT]]
        exact ⟨P, hPsub.trans sdiff_subset, hjP, hP⟩

omit [Fintype V] in
private lemma rowRates_augment {f : Finset V → ℝ} {w h : V → ℝ} {X : Finset V}
    (H : RowRates f w X h) (hsubm : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    {T : Finset V} (hT : T ⊂ X) :
    ∃ j ∈ X \ T, (∀ x ∈ X \ T, h j ≤ h x) ∧
      ∃ B ⊆ X, j ∈ B ∧ f (T ∪ B) - f T ≤ ∑ x ∈ B \ T, w x * h j := by
  obtain ⟨j, hj, hlo⟩ := exists_min_image (X \ T) h (sdiff_nonempty.mpr hT.2)
  obtain ⟨B, hBX, hjB, hpay⟩ := H.witness j (mem_sdiff.mp hj).1
  have hb := hpay (B \ T) sdiff_subset
  rw [show B \ (B \ T) = T ∩ B by ext x; simp; tauto] at hb
  refine ⟨j, hj, hlo, B, hBX, hjB, ?_⟩
  rw [← sum_mul, mul_comm]
  linarith [hb, hsubm T B]

omit [Fintype V] in
theorem rowRates_dominated {f : Finset V → ℝ} {w h : V → ℝ} {X : Finset V}
    (H : RowRates f w X h) (hw : ∀ j, 0 < w j)
    (hsubm : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    {T : Finset V} (hTX : T ⊆ X) : (∑ j ∈ T, w j * h j) ≤ f T := by
  by_contra! hbad
  let K := X.powerset.filter fun U => f U < ∑ j ∈ U, w j * h j
  obtain ⟨U, hUK, hmax⟩ := exists_max_image K Finset.card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr hTX, hbad⟩⟩
  obtain ⟨hUpow, hviol⟩ := mem_filter.mp hUK
  have hUX : U ⊆ X := mem_powerset.mp hUpow
  have hUlt : U ⊂ X := ⟨hUX, fun hXU => by
    rw [Subset.antisymm hUX hXU, H.total] at hviol; exact lt_irrefl _ hviol⟩
  obtain ⟨j, hj, hlo, B, hBX, hjB, hstep⟩ := rowRates_augment H hsubm hUlt
  have hinc : U ⊂ U ∪ B := ⟨subset_union_left, fun hrev =>
    (mem_sdiff.mp hj).2 (hrev (mem_union_right _ hjB))⟩
  have hmemU : U ∪ B ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hUX hBX), ?_⟩
    have hle : ∑ x ∈ B \ U, w x * h j ≤ ∑ x ∈ B \ U, w x * h x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (hlo x (mem_sdiff.mpr ⟨hBX (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)) (hw x).le
    rw [← sum_sdiff hinc.1, show (U ∪ B) \ U = B \ U by ext x; simp; tauto]
    linarith
  exact (card_lt_card hinc).not_ge (hmax (U ∪ B) hmemU)

omit [Fintype V] in
lemma coverage_submodular {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) (R : V → Finset V) :
    ∀ A B : Finset V,
      (∑ k ∈ (A ∪ B).biUnion R, w k) + (∑ k ∈ (A ∩ B).biUnion R, w k) ≤
        (∑ k ∈ A.biUnion R, w k) + (∑ k ∈ B.biUnion R, w k) := by
  intro A B
  rw [union_biUnion]
  have h1 : (∑ k ∈ A.biUnion R ∪ B.biUnion R, w k) + (∑ k ∈ A.biUnion R ∩ B.biUnion R, w k) =
      (∑ k ∈ A.biUnion R, w k) + (∑ k ∈ B.biUnion R, w k) := sum_union_inter
  have hsub : (A ∩ B).biUnion R ⊆ A.biUnion R ∩ B.biUnion R := by
    intro k hk
    obtain ⟨x, hx, hkx⟩ := mem_biUnion.mp hk
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, hkx⟩,
      mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, hkx⟩⟩
  have h2 := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
  linarith

lemma reachGap_eq_biUnion {D : V → V → Prop} [DecidableRel D] (i : V) (S : Finset V) :
    reachGap D i S = S.biUnion (fun j => (gapN D i).filter (D j)) := by
  ext k; simp only [mem_reachGap, mem_biUnion, mem_filter]; tauto

lemma revReachGap_eq_biUnion {D : V → V → Prop} [DecidableRel D] (i : V) (S : Finset V) :
    revReachGap D i S = S.biUnion (fun j => (gapN D i).filter (fun k => D k j)) := by
  ext k; simp only [mem_revReachGap, mem_biUnion, mem_filter]; tauto

/-- Reciprocal price quote `Q_{ik} = max_{i → j → k} (1 / h i j)` on ordered gaps. -/
def arcQuote (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i k : V) : ℝ :=
  if hne : (outN D i ∩ inN D k).Nonempty then
    ((outN D i ∩ inN D k).image (fun j => 1 / h i j)).max' (hne.image _)
  else 0

lemma arcQuote_cases {D : V → V → Prop} [DecidableRel D] (h : V → V → ℝ) (i k : V) :
    arcQuote D h i k = 0 ∨ ∃ j ∈ outN D i, D j k ∧ arcQuote D h i k = 1 / h i j := by
  unfold arcQuote
  split_ifs with hne
  · obtain ⟨j, hj, heq⟩ := mem_image.mp (max'_mem _ (hne.image (fun j => 1 / h i j)))
    exact Or.inr ⟨j, (mem_inter.mp hj).1, mem_inN.mp (mem_inter.mp hj).2, heq.symm⟩
  · exact Or.inl rfl

/-- **4-Cycle Reciprocal Bound (`Q_{ki} ≤ g_{ji}`):**
For every `3`-free digraph, forward rates `h`, reverse rates `g`, and `2`-path `i → j → k`
with `k ∈ gapN D i`, every `2`-step return `k → l → i` satisfies `1 ≤ h k l * g j i`, hence
`arcQuote D h k i ≤ g j i`. -/
theorem reciprocal_four_cycle {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {w : V → ℝ} (hw : ∀ v, 0 < w v) {h g : V → V → ℝ}
    (hH : ∀ u, RowRates (fun S => ∑ y ∈ reachGap D u S, w y) w (outN D u) (h u))
    (hG : ∀ u, RowRates (fun S => ∑ y ∈ revReachGap D u S, w y) w (inN D u) (g u))
    {i j k : V} (hij : D i j) (hjk : D j k) :
    arcQuote D h k i ≤ g j i := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf t ht (by omega)
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ u v x, D u v → D v x → ¬ D x u := fun _ _ _ => isQFree_no_tri hf
  rcases arcQuote_cases (D := D) h k i with h0 | ⟨l, hkl_mem, hli, hq_eq⟩
  · rw [h0]; exact (hG j).nn i
  have hkl : D k l := mem_outN.mp hkl_mem
  obtain ⟨U, hUsub, hlU, hU⟩ := (hH k).witness l hkl_mem
  obtain ⟨W, hWsub, hiW, hW⟩ := (hG j).witness i (mem_inN.mpr hij)
  let X := U.filter fun x => ∃ y ∈ W, D x y
  let Y := W.filter fun y => ∃ x ∈ U, D x y
  have hXne : X.Nonempty := ⟨l, mem_filter.mpr ⟨hlU, i, hiW, hli⟩⟩
  have hXpos : 0 < ∑ x ∈ X, w x := sum_pos (fun x _ => hw x) hXne
  have hclose : ∀ x ∈ U, ∀ y ∈ W, D x y → y ∈ gapN D k ∧ x ∈ gapN D j := by
    intro x hxU y hyW hxy
    have hkx : D k x := mem_outN.mp (hUsub hxU)
    have hyj : D y j := mem_inN.mp (hWsub hyW)
    refine ⟨mem_gapN.mpr ⟨?_, ?_, ?_⟩, mem_gapN.mpr ⟨?_, ?_, ?_⟩⟩
    · rintro rfl; exact hasym j y hjk hyj
    · intro hky; exact hnotri k y j hky hyj hjk
    · intro hyk; exact hnotri k x y hkx hxy hyk
    · rintro rfl; exact hasym x k hjk hkx
    · intro hjx; exact hnotri j x y hjx hxy hyj
    · intro hxj; exact hnotri k x j hkx hxj hjk
  have hXY : ∑ y ∈ Y, w y ≤ h k l * ∑ x ∈ X, w x := by
    refine le_trans ?_ (hU X (filter_subset _ _))
    have hsub1 : reachGap D k (U \ X) ⊆ reachGap D k U := by
      intro z hz; obtain ⟨zg, x, hx, hxz⟩ := mem_reachGap.mp hz
      exact mem_reachGap.mpr ⟨zg, x, (mem_sdiff.mp hx).1, hxz⟩
    rw [← sum_sdiff_eq_sub hsub1]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun z _ _ => (hw z).le)
    obtain ⟨hyW, x, hxU, hxy⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨mem_reachGap.mpr ⟨(hclose x hxU y hyW hxy).1, x, hxU, hxy⟩, ?_⟩
    intro hhit
    obtain ⟨_, x', hx's, hx'y⟩ := mem_reachGap.mp hhit
    exact (mem_sdiff.mp hx's).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx's).1, y, hyW, hx'y⟩)
  have hYX : ∑ x ∈ X, w x ≤ g j i * ∑ y ∈ Y, w y := by
    refine le_trans ?_ (hW Y (filter_subset _ _))
    have hsub2 : revReachGap D j (W \ Y) ⊆ revReachGap D j W := by
      intro z hz; obtain ⟨zg, y, hy, hzy⟩ := mem_revReachGap.mp hz
      exact mem_revReachGap.mpr ⟨zg, y, (mem_sdiff.mp hy).1, hzy⟩
    rw [← sum_sdiff_eq_sub hsub2]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun z _ _ => (hw z).le)
    obtain ⟨hxU, y, hyW, hxy⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_revReachGap.mpr ⟨(hclose x hxU y hyW hxy).2, y, hyW, hxy⟩, ?_⟩
    intro hhit
    obtain ⟨_, y', hy's, hxy'⟩ := mem_revReachGap.mp hhit
    exact (mem_sdiff.mp hy's).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy's).1, x, hxU, hxy'⟩)
  have hprod : 1 ≤ h k l * g j i := by
    apply le_of_mul_le_mul_right _ hXpos
    rw [one_mul, mul_comm (h k l), mul_assoc]
    exact hYX.trans (mul_le_mul_of_nonneg_left hXY ((hG j).nn i))
  have hhpos : 0 < h k l := ((hH k).nn l).lt_of_ne (by
    intro heq0; rw [← heq0, zero_mul] at hprod; norm_num at hprod)
  rw [hq_eq, div_le_iff₀ hhpos, mul_comm]
  exact hprod

omit [Fintype V] in
theorem hall_transfer {A B : Finset V} {a b f u : V → ℝ}
    (ha : ∀ x ∈ A, 0 ≤ a x) (hb : ∀ y ∈ B, 0 ≤ b y)
    (hf : ∀ x ∈ A, 0 ≤ f x) (hu : ∀ y ∈ B, 0 ≤ u y)
    (hcut : ∀ S ⊆ A, ∑ x ∈ S, a x ≤ ∑ y ∈ B.filter (fun y => ∃ x ∈ S, f x ≤ u y), b y) :
    (∑ x ∈ A, a x * f x) ≤ ∑ y ∈ B, b y * u y := by
  induction A using Finset.strongInductionOn generalizing B f u with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty]; exact sum_nonneg fun y hy => mul_nonneg (hb y hy) (hu y hy)
    obtain ⟨x, hx, hlo⟩ := exists_min_image A f hne
    let C := B.filter fun y => ∃ z ∈ A, f z ≤ u y
    have hCB : C ⊆ B := filter_subset _ _
    have hhi : ∀ y ∈ C, f x ≤ u y := fun y hy => by
      obtain ⟨_, z, hz, hle⟩ := mem_filter.mp hy; exact (hlo z hz).trans hle
    have hsm := ih (A.erase x) (erase_ssubset hx) (B := C)
      (f := fun z => f z - f x) (u := fun y => u y - f x)
      (fun z hz => ha z (mem_erase.mp hz).2) (fun y hy => hb y (hCB hy))
      (fun z hz => sub_nonneg.mpr (hlo z (mem_erase.mp hz).2))
      (fun y hy => sub_nonneg.mpr (hhi y hy)) (fun S hS => by
        have hSA := hS.trans (erase_subset x A)
        refine (hcut S hSA).trans (sum_le_sum_of_subset_of_nonneg ?_
          fun y hy _ => hb y (hCB (mem_filter.mp hy).1))
        intro y hy
        obtain ⟨hyB, z, hzS, hle⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyB, z, hSA hzS, hle⟩, z, hzS, sub_le_sub_right hle _⟩)
    have heq : ∑ z ∈ A.erase x, a z * (f z - f x) = ∑ z ∈ A, a z * (f z - f x) := by
      rw [← sum_erase_add _ _ hx]; simp
    rw [heq] at hsm
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hsm
    have hbig : ∑ y ∈ C, b y * u y ≤ ∑ y ∈ B, b y * u y :=
      sum_le_sum_of_subset_of_nonneg hCB fun y hy _ => mul_nonneg (hb y hy) (hu y hy)
    have htot : ∑ z ∈ A, a z ≤ ∑ y ∈ C, b y := hcut A Subset.rfl
    linarith [mul_le_mul_of_nonneg_right htot (hf x hx)]

omit [Fintype V] in
/-- **Exact Continuous Hall Row Transport (via Sion Minimax):**
Given `a` on `A`, `b` on `B`, equal positive total mass `∑_A a = ∑_B b > 0`, and the Hall cut
condition, there exists a nonnegative transport plan `τ : V → V → ℝ` supported on
`{(x, y) ∈ A × B | E x y}` with exact marginals `∑_{y ∈ B} τ x y = a x` and `∑_{x ∈ A} τ x y = b y`. -/
theorem exists_hall_transport {A B : Finset V} {E : V → V → Prop} [DecidableRel E]
    {a b : V → ℝ} (ha : ∀ x ∈ A, 0 ≤ a x) (hb : ∀ y ∈ B, 0 ≤ b y)
    (heq : (∑ x ∈ A, a x) = ∑ y ∈ B, b y) (hpos : 0 < ∑ x ∈ A, a x)
    (hcut : ∀ S ⊆ A, ∑ x ∈ S, a x ≤ ∑ y ∈ B.filter (fun y => ∃ x ∈ S, E x y), b y) :
    ∃ τ : V → V → ℝ,
      (∀ x y, 0 ≤ τ x y) ∧
      (∀ x y, τ x y ≠ 0 → x ∈ A ∧ y ∈ B ∧ E x y) ∧
      (∀ x ∈ A, (∑ y ∈ B, τ x y) = a x) ∧
      (∀ y ∈ B, (∑ x ∈ A, τ x y) = b y) := by
  let S0 : ℝ := ∑ x ∈ A, a x
  let a' : V → ℝ := fun x => a x / S0
  let b' : V → ℝ := fun y => b y / S0
  have ha' : ∀ x ∈ A, 0 ≤ a' x := fun x hx => div_nonneg (ha x hx) hpos.le
  have hb' : ∀ y ∈ B, 0 ≤ b' y := fun y hy => div_nonneg (hb y hy) hpos.le
  have ha'_sum : ∑ x ∈ A, a' x = 1 := by
    simp only [a', ← sum_div]; exact div_self hpos.ne'
  have hb'_sum : ∑ y ∈ B, b' y = 1 := by
    simp only [b', ← sum_div, ← heq]; exact div_self hpos.ne'
  let Epairs : Finset (V × V) := (A ×ˢ B).filter fun e => E e.1 e.2
  have hEp_ne : Epairs.Nonempty := by
    have htot := hcut A Subset.rfl
    have hBne : (B.filter (fun y => ∃ x ∈ A, E x y)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at htot
      linarith
    obtain ⟨y, hy⟩ := hBne
    obtain ⟨hyB, x, hxA, hxy⟩ := mem_filter.mp hy
    exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxA, hyB⟩, hxy⟩⟩
  let _ : Nonempty {e : V × V // e ∈ Epairs} := ⟨⟨hEp_ne.choose, hEp_ne.choose_spec⟩⟩
  let Y : Set (V ⊕ V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hY_ne : Y.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hY_conv : Convex ℝ Y := convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1
  have hY_comp : IsCompact Y := isCompact_univ_pi fun _ => isCompact_Icc
  let Δ := LeanCH.BR.FiniteDual.simplex (V := {e : V × V // e ∈ Epairs})
  have hΔ_ne : Δ.Nonempty := LeanCH.BR.FiniteDual.simplex_nonempty
  have hΔ_conv : Convex ℝ Δ := LeanCH.BR.FiniteDual.simplex_convex
  have hΔ_comp : IsCompact Δ := LeanCH.BR.FiniteDual.simplex_compact
  let L : ({e : V × V // e ∈ Epairs} → ℝ) → (V ⊕ V → ℝ) → ℝ := fun p q =>
    (∑ x ∈ A, a' x * q (Sum.inl x)) - (∑ y ∈ B, b' y * q (Sum.inr y)) +
      ∑ e : {e : V × V // e ∈ Epairs}, p e * (q (Sum.inr e.1.2) - q (Sum.inl e.1.1))
  have hcont_p : ∀ q, Continuous (fun p => L p q) := fun q =>
    continuous_const.add (continuous_finsetSum _ fun e _ =>
      (continuous_apply e).mul continuous_const)
  have hcont_q : ∀ p, Continuous (fun q => L p q) := fun p =>
    ((continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply (Sum.inl x))).sub
      (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_apply (Sum.inr y)))).add
      (continuous_finsetSum _ fun e _ => continuous_const.mul
        ((continuous_apply (Sum.inr e.1.2)).sub (continuous_apply (Sum.inl e.1.1))))
  have hconv_p : ∀ q, ConvexOn ℝ Δ (fun p => L p q) := fun q =>
    ⟨hΔ_conv, fun p1 _ p2 _ c1 c2 _ _ hsum => by
      dsimp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ e : {e : V × V // e ∈ Epairs}, (c1 * p1 e + c2 * p2 e) * (q (Sum.inr e.1.2) - q (Sum.inl e.1.1)) =
          c1 * (∑ e : {e : V × V // e ∈ Epairs}, p1 e * (q (Sum.inr e.1.2) - q (Sum.inl e.1.1))) +
          c2 * (∑ e : {e : V × V // e ∈ Epairs}, p2 e * (q (Sum.inr e.1.2) - q (Sum.inl e.1.1))) := by
        simp_rw [add_mul, sum_add_distrib, mul_sum, mul_assoc]
      rw [h1]
      have hconst : (∑ x ∈ A, a' x * q (Sum.inl x)) - (∑ y ∈ B, b' y * q (Sum.inr y)) =
          (c1 + c2) * ((∑ x ∈ A, a' x * q (Sum.inl x)) - (∑ y ∈ B, b' y * q (Sum.inr y))) := by
        rw [hsum, one_mul]
      linarith⟩
  have hconc_q : ∀ p, ConcaveOn ℝ Y (fun q => L p q) := fun p =>
    ⟨hY_conv, fun q1 _ q2 _ c1 c2 _ _ _ => by
      dsimp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (∑ x ∈ A, a' x * (c1 * q1 (Sum.inl x) + c2 * q2 (Sum.inl x))) =
          c1 * (∑ x ∈ A, a' x * q1 (Sum.inl x)) + c2 * (∑ x ∈ A, a' x * q2 (Sum.inl x)) := by
        simp_rw [mul_add, sum_add_distrib, mul_sum, mul_left_comm]
      have h2 : (∑ y ∈ B, b' y * (c1 * q1 (Sum.inr y) + c2 * q2 (Sum.inr y))) =
          c1 * (∑ y ∈ B, b' y * q1 (Sum.inr y)) + c2 * (∑ y ∈ B, b' y * q2 (Sum.inr y)) := by
        simp_rw [mul_add, sum_add_distrib, mul_sum, mul_left_comm]
      have h3 : (∑ e : {e : V × V // e ∈ Epairs}, p e * ((c1 * q1 (Sum.inr e.1.2) + c2 * q2 (Sum.inr e.1.2)) -
            (c1 * q1 (Sum.inl e.1.1) + c2 * q2 (Sum.inl e.1.1)))) =
          c1 * (∑ e : {e : V × V // e ∈ Epairs}, p e * (q1 (Sum.inr e.1.2) - q1 (Sum.inl e.1.1))) +
          c2 * (∑ e : {e : V × V // e ∈ Epairs}, p e * (q2 (Sum.inr e.1.2) - q2 (Sum.inl e.1.1))) := by
        have hpt : ∀ e : {e : V × V // e ∈ Epairs},
            p e * ((c1 * q1 (Sum.inr e.1.2) + c2 * q2 (Sum.inr e.1.2)) -
              (c1 * q1 (Sum.inl e.1.1) + c2 * q2 (Sum.inl e.1.1))) =
            c1 * (p e * (q1 (Sum.inr e.1.2) - q1 (Sum.inl e.1.1))) +
            c2 * (p e * (q2 (Sum.inr e.1.2) - q2 (Sum.inl e.1.1))) := fun _ => by ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
      rw [h1, h2, h3]; linarith⟩
  obtain ⟨ps, hps, qs, hqs, hsaddle⟩ := Sion.exists_isSaddlePointOn
    (f := L) hΔ_ne hΔ_conv hΔ_comp
    (fun q _ => (hcont_p q).lowerSemicontinuous.lowerSemicontinuousOn Δ)
    (fun q _ => (hconv_p q).quasiconvexOn)
    hY_conv hY_ne hY_comp
    (fun p _ => (hcont_q p).upperSemicontinuous.upperSemicontinuousOn Y)
    (fun p _ => (hconc_q p).quasiconcaveOn)
  have hval_le0 : L ps qs ≤ 0 := by
    obtain ⟨e0, _, he0min⟩ := exists_min_image (univ : Finset {e : V × V // e ∈ Epairs})
      (fun e => qs (Sum.inr e.1.2) - qs (Sum.inl e.1.1)) univ_nonempty
    let p0 : {e : V × V // e ∈ Epairs} → ℝ := fun e => if e = e0 then 1 else 0
    have hp0 : p0 ∈ Δ := ⟨fun e => by dsimp [p0]; split_ifs <;> norm_num, by simp [p0]⟩
    have hle1 : L ps qs ≤ L p0 qs := hsaddle p0 hp0 qs hqs
    let m : ℝ := qs (Sum.inr e0.1.2) - qs (Sum.inl e0.1.1)
    have hLp0 : L p0 qs = (∑ x ∈ A, a' x * (qs (Sum.inl x) + m)) - (∑ y ∈ B, b' y * qs (Sum.inr y)) := by
      dsimp only [L, p0]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      have hadd : ∑ x ∈ A, a' x * (qs (Sum.inl x) + m) = (∑ x ∈ A, a' x * qs (Sum.inl x)) + m := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, ha'_sum, one_mul]
      rw [hadd]; ring
    have hm_ge : (-2 : ℝ) ≤ m := by
      have h1 := (hqs (Sum.inr e0.1.2) trivial).1
      have h2 := (hqs (Sum.inl e0.1.1) trivial).2
      dsimp only [m]; linarith
    have htr : ∑ x ∈ A, a' x * (qs (Sum.inl x) + m + 3) ≤ ∑ y ∈ B, b' y * (qs (Sum.inr y) + 3) := by
      refine hall_transfer ha' hb' (fun x _ => by linarith [(hqs (Sum.inl x) trivial).1])
        (fun y _ => by linarith [(hqs (Sum.inr y) trivial).1]) (fun S hS => ?_)
      have hcut' : ∑ x ∈ S, a' x ≤ ∑ y ∈ B.filter (fun y => ∃ x ∈ S, E x y), b' y := by
        simp only [a', b', ← sum_div]
        exact div_le_div_of_nonneg_right (hcut S hS) hpos.le
      refine hcut'.trans (sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => hb' y (mem_filter.mp hy).1)
      intro y hy
      obtain ⟨hyB, x, hxS, hxy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hyB, x, hxS, ?_⟩
      have he : (x, y) ∈ Epairs := mem_filter.mpr ⟨mem_product.mpr ⟨hS hxS, hyB⟩, hxy⟩
      have hmin := he0min ⟨(x, y), he⟩ (mem_univ _)
      dsimp only [m]; linarith
    have hshift : (∑ x ∈ A, a' x * (qs (Sum.inl x) + m + 3)) - (∑ y ∈ B, b' y * (qs (Sum.inr y) + 3)) =
        (∑ x ∈ A, a' x * (qs (Sum.inl x) + m)) - (∑ y ∈ B, b' y * qs (Sum.inr y)) := by
      have ha3 : ∑ x ∈ A, a' x * (qs (Sum.inl x) + m + 3) =
          (∑ x ∈ A, a' x * (qs (Sum.inl x) + m)) + 3 := by
        have : ∀ x, a' x * (qs (Sum.inl x) + m + 3) = a' x * (qs (Sum.inl x) + m) + a' x * 3 :=
          fun _ => by ring
        simp_rw [this, sum_add_distrib, ← sum_mul, ha'_sum, one_mul]
      have hb3 : ∑ y ∈ B, b' y * (qs (Sum.inr y) + 3) =
          (∑ y ∈ B, b' y * qs (Sum.inr y)) + 3 := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, hb'_sum, one_mul]
      rw [ha3, hb3]; ring
    linarith
  have hL_le0 : ∀ q ∈ Y, L ps q ≤ 0 := fun q hq => (hsaddle ps hps q hq).trans hval_le0
  let pExt : V → V → ℝ := fun x y => if h : (x, y) ∈ Epairs then ps ⟨(x, y), h⟩ else 0
  let τ : V → V → ℝ := fun x y => S0 * pExt x y
  have hsum_left : ∀ x ∈ A,
      (∑ e : {e : V × V // e ∈ Epairs}, if e.1.1 = x then ps e else 0) = ∑ y ∈ B, pExt x y := by
    intro x hx
    rw [← sum_filter (s := univ) (p := fun e : {e : V × V // e ∈ Epairs} => e.1.1 = x)]
    have hBsplit : ∑ y ∈ B, pExt x y = ∑ y ∈ B.filter (fun y => (x, y) ∈ Epairs), pExt x y := by
      symm
      refine sum_subset (filter_subset _ _) fun y hy hnot => ?_
      have hne : (x, y) ∉ Epairs := fun h => hnot (mem_filter.mpr ⟨hy, h⟩)
      simp [pExt, hne]
    rw [hBsplit]
    refine sum_nbij (fun e => e.1.2) ?_ ?_ ?_ ?_
    · intro e he
      have h1 : e.1.1 = x := (mem_filter.mp he).2
      have hmem : (x, e.1.2) ∈ Epairs := h1 ▸ e.2
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hmem).1).2, hmem⟩
    · intro e1 he1 e2 he2 h2eq
      apply Subtype.ext; apply Prod.ext
      · exact (mem_filter.mp he1).2.trans (mem_filter.mp he2).2.symm
      · exact h2eq
    · intro y hy
      obtain ⟨_, hxy⟩ := mem_filter.mp hy
      exact ⟨⟨(x, y), hxy⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · intro e he
      have h1 : e.1.1 = x := (mem_filter.mp he).2
      have hmem : (x, e.1.2) ∈ Epairs := h1 ▸ e.2
      dsimp only [pExt]
      simp only [hmem, ↓reduceDIte]
      congr 1; exact Subtype.ext (Prod.ext h1 rfl)
  have hsum_right : ∀ y ∈ B,
      (∑ e : {e : V × V // e ∈ Epairs}, if e.1.2 = y then ps e else 0) = ∑ x ∈ A, pExt x y := by
    intro y hy
    rw [← sum_filter (s := univ) (p := fun e : {e : V × V // e ∈ Epairs} => e.1.2 = y)]
    have hAsplit : ∑ x ∈ A, pExt x y = ∑ x ∈ A.filter (fun x => (x, y) ∈ Epairs), pExt x y := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx hnot => ?_
      have hne : (x, y) ∉ Epairs := fun h => hnot (mem_filter.mpr ⟨hx, h⟩)
      simp [pExt, hne]
    rw [hAsplit]
    refine sum_nbij (fun e => e.1.1) ?_ ?_ ?_ ?_
    · intro e he
      have h2 : e.1.2 = y := (mem_filter.mp he).2
      have hmem : (e.1.1, y) ∈ Epairs := h2 ▸ e.2
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hmem).1).1, hmem⟩
    · intro e1 he1 e2 he2 h1eq
      apply Subtype.ext; apply Prod.ext
      · exact h1eq
      · exact (mem_filter.mp he1).2.trans (mem_filter.mp he2).2.symm
    · intro x hx
      obtain ⟨_, hxy⟩ := mem_filter.mp hx
      exact ⟨⟨(x, y), hxy⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · intro e he
      have h2 : e.1.2 = y := (mem_filter.mp he).2
      have hmem : (e.1.1, y) ∈ Epairs := h2 ▸ e.2
      dsimp only [pExt]
      simp only [hmem, ↓reduceDIte]
      congr 1; exact Subtype.ext (Prod.ext rfl h2)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only [τ, pExt]; split_ifs with h
    · exact mul_nonneg hpos.le (hps.1 _)
    · rw [mul_zero]
  · intro x y hne
    dsimp only [τ, pExt] at hne
    split_ifs at hne with h
    · obtain ⟨hprod, hE⟩ := mem_filter.mp h
      obtain ⟨hxA, hyB⟩ := mem_product.mp hprod
      exact ⟨hxA, hyB, hE⟩
    · simp at hne
  · intro x hx
    have htest : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s * (a' x - ∑ y ∈ B, pExt x y) ≤ 0 := fun s hs1 hs2 => by
      let q : V ⊕ V → ℝ := fun z => if z = Sum.inl x then s else 0
      have hqY : q ∈ Y := fun z _ => by
        dsimp only [q]; split_ifs; exacts [⟨hs1, hs2⟩, ⟨by norm_num, by norm_num⟩]
      have hle := hL_le0 q hqY
      have h1 : ∑ z ∈ A, a' z * q (Sum.inl z) = a' x * s := by
        dsimp only [q]; simp [hx]
      have h2 : ∑ z ∈ B, b' z * q (Sum.inr z) = 0 := by simp [q]
      have h3 : ∑ e : {e : V × V // e ∈ Epairs}, ps e * (q (Sum.inr e.1.2) - q (Sum.inl e.1.1)) =
          -(s * ∑ y ∈ B, pExt x y) := by
        rw [← hsum_left x hx, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun e _ => ?_
        dsimp only [q]
        by_cases h1e : e.1.1 = x <;> simp [h1e]; ring
      dsimp only [L] at hle
      rw [h1, h2, h3] at hle
      linarith
    have hle1 := htest 1 (by norm_num) (by norm_num)
    have hle2 := htest (-1) (by norm_num) (by norm_num)
    have heq' : ∑ y ∈ B, pExt x y = a' x := by linarith
    dsimp only [τ]
    rw [← mul_sum, heq']
    dsimp only [a']
    exact mul_div_cancel₀ _ hpos.ne'
  · intro y hy
    have htest : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s * ((∑ x ∈ A, pExt x y) - b' y) ≤ 0 := fun s hs1 hs2 => by
      let q : V ⊕ V → ℝ := fun z => if z = Sum.inr y then s else 0
      have hqY : q ∈ Y := fun z _ => by
        dsimp only [q]; split_ifs; exacts [⟨hs1, hs2⟩, ⟨by norm_num, by norm_num⟩]
      have hle := hL_le0 q hqY
      have h1 : ∑ z ∈ A, a' z * q (Sum.inl z) = 0 := by simp [q]
      have h2 : ∑ z ∈ B, b' z * q (Sum.inr z) = b' y * s := by
        dsimp only [q]; simp [hy]
      have h3 : ∑ e : {e : V × V // e ∈ Epairs}, ps e * (q (Sum.inr e.1.2) - q (Sum.inl e.1.1)) =
          s * ∑ x ∈ A, pExt x y := by
        rw [← hsum_right y hy, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        dsimp only [q]
        by_cases h2e : e.1.2 = y <;> simp [h2e]; ring
      dsimp only [L] at hle
      rw [h1, h2, h3] at hle
      linarith
    have hle1 := htest 1 (by norm_num) (by norm_num)
    have hle2 := htest (-1) (by norm_num) (by norm_num)
    have heq' : ∑ x ∈ A, pExt x y = b' y := by linarith
    dsimp only [τ]
    rw [← mul_sum, heq']
    dsimp only [b']
    exact mul_div_cancel₀ _ hpos.ne'

end CoverageAndTransport

/-! ## Section 2: Shifted Minimal Maximal `3`-Free Core `(I + 3 A) w = (W + 1) 1` -/

section ShiftedMaximalCore

/-- A strict shifted `CH(3)` failure on `m` vertices: `3`-free with `w > 0` and
`∑ w < w i + 3 * w(outN D i)` for every `i`. -/
def ShiftFail3 (m : ℕ) : Prop :=
  0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D), IsQFree D 3 ∧
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (∑ j, w j) < w i + 3 * ∑ j ∈ outN D i, w j

/-- Minimal maximal `3`-free shifted core object: exact equalizer `w i + 3 * w(outN D i) = W + 1`
plus full proper-subset shifted minimality. -/
structure ShiftCore {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop where
  hf : IsQFree D 3
  hB : ∀ v : V, secondOutN D v = univ \ insert v (outN D v ∪ inN D v)
  hw_pos : ∀ v : V, 0 < w v
  heq : ∀ v : V, w v + 3 * (∑ u ∈ outN D v, w u) = (∑ x : V, w x) + 1
  hsub : ∀ S : Finset V, S.Nonempty → S ⊂ univ →
    ∀ y : V → ℝ, (∀ v ∈ S, 0 < y v) → ∃ v ∈ S, y v + 3 * (∑ u ∈ outN D v ∩ S, y u) ≤ ∑ x ∈ S, y x

/-- Any counterexample to `ShiftFail3` produces a minimum-order `ShiftCore` on `Fin m`! -/
theorem exists_shiftCore_of_shiftFail3 {m0 : ℕ} (hfail : ShiftFail3 m0) :
    ∃ m : ℕ, 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D) (w : Fin m → ℝ),
      ShiftCore D w := by
  let m := Nat.find (⟨m0, hfail⟩ : ∃ k, ShiftFail3 k)
  have hm_fail : ShiftFail3 m := Nat.find_spec (⟨m0, hfail⟩ : ∃ k, ShiftFail3 k)
  have hm_min : ∀ k < m, ¬ ShiftFail3 k := fun k hk => Nat.find_min (⟨m0, hfail⟩ : ∃ k, ShiftFail3 k) hk
  obtain ⟨hm_pos, D0, _, hf0, w0, hw0_pos, hw0_bad⟩ := hm_fail
  let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨D, _, hDsub, hf, hB, _⟩ := exists_maximal_3free_extension D0 hf0
  have hw0_bad' : ∀ i : Fin m, (∑ j, w0 j) < w0 i + 3 * ∑ j ∈ outN D i, w0 j := fun i => by
    have hsubO : outN D0 i ⊆ outN D i := fun j hj => mem_outN.mpr (hDsub i j (mem_outN.mp hj))
    have hle := sum_le_sum_of_subset_of_nonneg hsubO fun j _ _ => (hw0_pos j).le
    linarith [hw0_bad i]
  -- Proper-subset minimality on `(Fin m, D)`:
  have hsub_min : ∀ S : Finset (Fin m), S.Nonempty → S ⊂ univ →
      ∀ y : Fin m → ℝ, (∀ v ∈ S, 0 < y v) →
        ∃ v ∈ S, y v + 3 * (∑ u ∈ outN D v ∩ S, y u) ≤ ∑ x ∈ S, y x := by
    intro S hSne hSlt y hypos
    by_contra! hbad
    have hcard_lt : S.card < m := by
      have := card_lt_card hSlt
      simpa using this
    let k := Fintype.card S
    have hk_lt : k < m := by simpa [k] using hcard_lt
    have hk_pos : 0 < k := by simpa [k] using hSne.card_pos
    let e : S ≃ Fin k := Fintype.equivFin S
    let DS : Fin k → Fin k → Prop := fun a b => D (e.symm a).1 (e.symm b).1
    have hfreeS : IsQFree DS 3 := isQFree_transport e (isQFree_subtype hf (· ∈ S))
    apply hm_min k hk_lt
    refine ⟨hk_pos, DS, inferInstance, hfreeS, fun a => y (e.symm a).1,
      fun a => hypos (e.symm a).1 (e.symm a).2, fun a => ?_⟩
    have htot : (∑ b : Fin k, y (e.symm b).1) = ∑ x ∈ S, y x := by
      rw [Equiv.sum_comp e.symm (fun x : S => y x.1), sum_coe_sort S y]
    have hout : (∑ b ∈ outN DS a, y (e.symm b).1) = ∑ u ∈ outN D (e.symm a).1 ∩ S, y u := by
      rw [outN, sum_filter, Equiv.sum_comp e.symm (fun x : S => if D (e.symm a).1 x.1 then y x.1 else 0),
        sum_coe_sort S (fun x => if D (e.symm a).1 x then y x else 0), ← sum_filter]
      refine sum_congr (by ext u; simp [mem_outN, and_comm]) fun _ _ => rfl
    rw [htot, hout]
    exact hbad (e.symm a).1 (e.symm a).2
  -- Shifted slack matrix `H = I + 3 A - J`:
  let H : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + (if D i j then 3 else 0) - 1
  have hH_mulVec : ∀ z : Fin m → ℝ, ∀ i : Fin m,
      (H *ᵥ z) i = z i + 3 * (∑ j ∈ outN D i, z j) - ∑ j : Fin m, z j := fun z i => by
    change ∑ j : Fin m, ((if i = j then (1 : ℝ) else 0) + (if D i j then 3 else 0) - 1) * z j = _
    simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
      sum_ite_eq, mem_univ, ↓reduceIte]
    have h3 : (∑ j : Fin m, if D i j then 3 * z j else 0) = 3 * ∑ j ∈ outN D i, z j := by
      rw [mul_sum, outN, sum_filter]
    rw [h3]
  have hboundary : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) → (∃ i, 0 < v i) → (∃ j, v j = 0) →
      ∃ i : Fin m, (H *ᵥ v) i ≤ 0 := by
    intro v hv_nn ⟨i0, hi0⟩ ⟨j0, hj0⟩
    let S := univ.filter fun i : Fin m => 0 < v i
    have hSne : S.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ _, hi0⟩⟩
    have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => by
      have := (mem_filter.mp (h (mem_univ j0))).2; linarith⟩
    obtain ⟨i, hiS, hle⟩ := hsub_min S hSne hSlt v fun u hu => (mem_filter.mp hu).2
    refine ⟨i, ?_⟩
    rw [hH_mulVec]
    have hsum_eq : ∑ j : Fin m, v j = ∑ j ∈ S, v j := by
      symm; refine sum_subset (subset_univ _) fun j _ hjnot => ?_
      exact le_antisymm (le_of_not_gt fun h => hjnot (mem_filter.mpr ⟨mem_univ _, h⟩)) (hv_nn j)
    have hout_eq : ∑ j ∈ outN D i, v j = ∑ j ∈ outN D i ∩ S, v j := by
      symm; refine sum_subset inter_subset_left fun j hj hjnot => ?_
      exact le_antisymm (le_of_not_gt fun h => hjnot (mem_inter.mpr ⟨hj, mem_filter.mpr ⟨mem_univ _, h⟩⟩)) (hv_nn j)
    rw [hsum_eq, hout_eq]; linarith
  -- Signed nonnegativity: `H z ≥ 0 → z ≥ 0`!
  have hsigned : ∀ z : Fin m → ℝ, (∀ i, 0 ≤ (H *ᵥ z) i) → ∀ i, 0 ≤ z i := by
    intro z hz i
    by_contra! hbad
    obtain ⟨j, _, hbest⟩ := exists_max_image univ (fun k : Fin m => -(z k) / w0 k) univ_nonempty
    let t := -(z j) / w0 j
    have ht : 0 < t := (div_pos (neg_pos.mpr hbad) (hw0_pos i)).trans_le (hbest i (mem_univ _))
    let v := z + t • w0
    have hv_nn : ∀ k, 0 ≤ v k := fun k => by
      change 0 ≤ z k + t * w0 k
      have hk := (div_le_iff₀ (hw0_pos k)).mp (hbest k (mem_univ k))
      linarith
    have hvj : v j = 0 := by
      change z j + t * w0 j = 0
      dsimp only [t]; rw [div_mul_cancel₀ _ (hw0_pos j).ne']; ring
    have hv_pos_H : ∀ k, 0 < (H *ᵥ v) k := fun k => by
      rw [show v = z + t • w0 from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hH_mulVec w0 k]
      exact add_pos_of_nonneg_of_pos (hz k) (mul_pos ht (sub_pos.mpr (hw0_bad' k)))
    have hv_ne : ∃ k, 0 < v k := by
      by_contra! h0
      have hv0 : v = 0 := funext fun k => le_antisymm (h0 k) (hv_nn k)
      have hposj := hv_pos_H j
      rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at hposj
      exact lt_irrefl _ hposj
    obtain ⟨k, hk⟩ := hboundary v hv_nn hv_ne ⟨j, hvj⟩
    linarith [hv_pos_H k]
  -- `H` is invertible!
  have hunit : IsUnit H := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have h1 := hsigned (x - y) fun i => by simp [Matrix.mulVec_sub, hxy]
    have h2 := hsigned (y - x) fun i => by simp [Matrix.mulVec_sub, hxy]
    exact funext fun i => le_antisymm (sub_nonneg.mp (h2 i)) (sub_nonneg.mp (h1 i))
  obtain ⟨w, hw_eq⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (fun _ => (1 : ℝ))
  have hw_nn : ∀ i, 0 ≤ w i := hsigned w fun i => by rw [congrFun hw_eq i]; norm_num
  have hw_ne : ∃ i, 0 < w i := by
    by_contra! h0
    have hw0 : w = 0 := funext fun i => le_antisymm (h0 i) (hw_nn i)
    have h1 := congrFun hw_eq ⟨0, hm_pos⟩
    rw [hw0, Matrix.mulVec_zero, Pi.zero_apply] at h1
    norm_num at h1
  have hw_pos : ∀ i, 0 < w i := fun i => by
    apply (hw_nn i).lt_of_ne'
    intro hwi0
    obtain ⟨k, hk⟩ := hboundary w hw_nn hw_ne ⟨i, hwi0⟩
    rw [congrFun hw_eq k] at hk
    norm_num at hk
  refine ⟨m, hm_pos, D, inferInstance, w, ⟨hf, hB, hw_pos, fun i => ?_, hsub_min⟩⟩
  have h1 := congrFun hw_eq i
  rw [hH_mulVec] at h1
  linarith

end ShiftedMaximalCore

/-! ## Section 3: Pure Arc-Only Primal & Dual Closure Theorems -/

section PureArcOnly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper box endpoint on arc `i → j`: `max_{k ∈ B_i({j})} max 0 (1 - Q_{ki})`. -/
def arcUpper (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i j : V) : ℝ :=
  if hne : ((gapN D i).filter (D j)).Nonempty then
    (((gapN D i).filter (D j)).image (fun k => max (0 : ℝ) (1 - arcQuote D h k i))).max' (hne.image _)
  else 0

/-- Lower box endpoint on arc `i → j`: `min_{k ∈ B_i({j})} min 0 (1 - Q_{ki}) ≤ 0`. -/
def arcLower (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i j : V) : ℝ :=
  if hne : ((gapN D i).filter (D j)).Nonempty then
    (((gapN D i).filter (D j)).image (fun k => min (0 : ℝ) (1 - arcQuote D h k i))).min' (hne.image _)
  else 0

lemma arcUpper_nonneg {D : V → V → Prop} [DecidableRel D] (h : V → V → ℝ) (i j : V) :
    0 ≤ arcUpper D h i j := by
  unfold arcUpper
  split_ifs with hne
  · obtain ⟨k, hk⟩ := hne
    exact (le_max_left 0 _).trans (le_max' _ _ (mem_image_of_mem (fun k => max (0 : ℝ) (1 - arcQuote D h k i)) hk))
  · exact le_rfl

lemma arcLower_nonpos {D : V → V → Prop} [DecidableRel D] (h : V → V → ℝ) (i j : V) :
    arcLower D h i j ≤ 0 := by
  unfold arcLower
  split_ifs with hne
  · obtain ⟨k, hk⟩ := hne
    exact (min'_le _ _ (mem_image_of_mem (fun k => min (0 : ℝ) (1 - arcQuote D h k i)) hk)).trans (min_le_left 0 _)
  · exact le_rfl

lemma le_arcUpper {D : V → V → Prop} [DecidableRel D] (h : V → V → ℝ) {i j k : V}
    (hk : k ∈ gapN D i) (hjk : D j k) :
    max (0 : ℝ) (1 - arcQuote D h k i) ≤ arcUpper D h i j := by
  have hmem : k ∈ (gapN D i).filter (D j) := mem_filter.mpr ⟨hk, hjk⟩
  have hne : ((gapN D i).filter (D j)).Nonempty := ⟨k, hmem⟩
  unfold arcUpper
  simp only [hne, ↓reduceDIte]
  exact le_max' _ _ (mem_image_of_mem (fun k => max (0 : ℝ) (1 - arcQuote D h k i)) hmem)

lemma arcLower_le {D : V → V → Prop} [DecidableRel D] (h : V → V → ℝ) {i j k : V}
    (hk : k ∈ gapN D i) (hjk : D j k) :
    arcLower D h i j ≤ min (0 : ℝ) (1 - arcQuote D h k i) := by
  have hmem : k ∈ (gapN D i).filter (D j) := mem_filter.mpr ⟨hk, hjk⟩
  have hne : ((gapN D i).filter (D j)).Nonempty := ⟨k, hmem⟩
  unfold arcLower
  simp only [hne, ↓reduceDIte]
  exact min'_le _ _ (mem_image_of_mem (fun k => min (0 : ℝ) (1 - arcQuote D h k i)) hmem)

/-- On a `ShiftCore`, every nonempty subset `S ⊆ outN D i` satisfies
`3 * w(reachGap D i S) ≥ 2 * w(S) + w i > 2 * w(S)`, hence `h i j > 2 / 3` on every arc! -/
theorem shiftCore_coverage_floor {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (C : ShiftCore D w) (i : V) {S : Finset V} (hSne : S.Nonempty) (hSO : S ⊆ outN D i) :
    w i + 2 * (∑ j ∈ S, w j) ≤ 3 * (∑ k ∈ reachGap D i S, w k) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ u v x, D u v → D v x → ¬ D x u := fun _ _ _ => isQFree_no_tri C.hf
  have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => by
    have hiS : i ∈ S := h (mem_univ i)
    exact hirr i (mem_outN.mp (hSO hiS))⟩
  obtain ⟨l, hlS, hl_le⟩ := C.hsub S hSne hSlt w (fun v _ => C.hw_pos v)
  have hil : D i l := mem_outN.mp (hSO hlS)
  have hsub_out : outN D l \ S ⊆ (outN D i \ S) ∪ reachGap D i S := by
    intro x hx
    obtain ⟨hxl, hxnotS⟩ := mem_sdiff.mp hx
    have hlx : D l x := mem_outN.mp hxl
    by_cases hix : D i x
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_outN.mpr hix, hxnotS⟩)
    · refine mem_union_right _ (mem_reachGap.mpr ⟨mem_gapN.mpr ⟨?_, hix, ?_⟩, l, hlS, hlx⟩)
      · rintro rfl; exact hasym x l hil hlx
      · intro hxi; exact hnotri i l x hil hlx hxi
  have hdisj_or : Disjoint (outN D i \ S) (reachGap D i S) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_gapN.mp (mem_reachGap.mp hx2).1).2.1 (mem_outN.mp (mem_sdiff.mp hx1).1)
  have hsum_le : ∑ x ∈ outN D l \ S, w x ≤ (∑ x ∈ outN D i \ S, w x) + ∑ k ∈ reachGap D i S, w k := by
    rw [← sum_union hdisj_or]
    exact sum_le_sum_of_subset_of_nonneg hsub_out fun x _ _ => (C.hw_pos x).le
  have hsplit_l : (∑ x ∈ outN D l \ S, w x) + (∑ x ∈ outN D l ∩ S, w x) = ∑ x ∈ outN D l, w x := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hsplit_i : (∑ x ∈ outN D i \ S, w x) + (∑ x ∈ S, w x) = ∑ x ∈ outN D i, w x := sum_sdiff hSO
  have heq_l := C.heq l
  have heq_i := C.heq i
  linarith

/-- On a `ShiftCore`, every forward coverage rate strictly exceeds `2 / 3`! -/
theorem shiftCore_rates_gt_two_thirds {D : V → V → Prop} [DecidableRel D] {w h_i : V → ℝ}
    (C : ShiftCore D w) (i : V)
    (hH : RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) h_i)
    {j : V} (hj : j ∈ outN D i) : (2 : ℝ) / 3 < h_i j := by
  obtain ⟨P, hPO, hjP, hP⟩ := hH.witness j hj
  have hPne : P.Nonempty := ⟨j, hjP⟩
  have hPpos : 0 < ∑ x ∈ P, w x := sum_pos (fun x _ => C.hw_pos x) hPne
  have h1 := hP P Subset.rfl
  have hempty : reachGap D i ∅ = ∅ := by ext k; simp [mem_reachGap]
  rw [sdiff_self, show (⊥ : Finset V) = ∅ from rfl, hempty, sum_empty, sub_zero] at h1
  have h2 := shiftCore_coverage_floor C i hPne hPO
  have hwi : 0 < w i := C.hw_pos i
  nlinarith

/-- On a `ShiftCore`, `wᵀ(A - E)w = W` (exact quadratic gap!). -/
lemma shiftCore_quadratic_gap {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (C : ShiftCore D w) :
    (∑ i : V, w i * ∑ j ∈ outN D i, w j) - (∑ i : V, w i * ∑ k ∈ gapN D i, w k) = ∑ v : V, w v := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hsym : (∑ i : V, w i * ∑ j ∈ inN D i, w j) = ∑ i : V, w i * ∑ j ∈ outN D i, w j := by
    have h1 : ∀ i : V, w i * ∑ j ∈ inN D i, w j = ∑ j : V, if D j i then w i * w j else 0 := fun i => by
      rw [mul_sum, inN, sum_filter]
    have h2 : ∀ i : V, w i * ∑ j ∈ outN D i, w j = ∑ j : V, if D i j then w i * w j else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]
    simp_rw [h1, h2]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
  have hrow : ∀ i : V,
      w i * (∑ j ∈ outN D i, w j) - w i * (∑ k ∈ gapN D i, w k) =
        w i * ((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + w i := fun i => by
    have h4 := four_way_sum hf2 w i
    have heq := C.heq i
    have hlin : (∑ j ∈ outN D i, w j) - (∑ k ∈ gapN D i, w k) =
        ((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + 1 := by linarith
    calc w i * (∑ j ∈ outN D i, w j) - w i * (∑ k ∈ gapN D i, w k)
        = w i * ((∑ j ∈ outN D i, w j) - (∑ k ∈ gapN D i, w k)) := by ring
      _ = w i * (((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + 1) := by rw [hlin]
      _ = w i * ((∑ j ∈ inN D i, w j) - (∑ j ∈ outN D i, w j)) + w i := by ring
  rw [← sum_sub_distrib]
  simp_rw [hrow, sum_add_distrib, mul_sub, sum_sub_distrib, hsym, sub_self, zero_add]

/-- The Hall comparison before normalizing the head prices. Keeping
their actual mass allows independent choices at different heads. -/
theorem pure_arc_bound [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {γ : V → ℝ} (hγ_nn : ∀ j, 0 ≤ γ j) :
    (∑ i, w i) + (∑ j, w j * γ j) +
        2 * (∑ j, w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) ≤
      ∑ i, w i * ∑ j ∈ outN D i, w j *
          (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
           max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j)) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  -- Construct reverse coverage rates `g` on `revReachGap D j`!
  have hg_ex : ∀ j : V, ∃ g_j, RowRates (fun S => ∑ y ∈ revReachGap D j S, w y) w (inN D j) g_j := fun j =>
    exists_rowRates _ (by
      have : revReachGap D j ∅ = ∅ := by ext k; simp [mem_revReachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hkx⟩ := mem_revReachGap.mp hk
        exact mem_revReachGap.mpr ⟨kg, x, hAB hx, hkx⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (inN D j)
  choose g hG using hg_ex
  -- Maximality gives `reachGap D i (outN D i) = gapN D i` and `revReachGap D j (inN D j) = gapN D j`!
  have hreach_full : ∀ i : V, reachGap D i (outN D i) = gapN D i := fun i => by
    ext k
    constructor
    · intro hk; exact (mem_reachGap.mp hk).1
    · intro hk
      refine mem_reachGap.mpr ⟨hk, ?_⟩
      rw [gapN_eq_secondOutN C.hB i] at hk
      obtain ⟨_, _, j, hij, hjk⟩ := mem_secondOutN.mp hk
      exact ⟨j, mem_outN.mpr hij, hjk⟩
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
  -- For every row `i`, `gapN D i` is nonempty (since `w i + 3 w(outN i) = W + 1` implies `outN i` nonempty,
  -- and `shiftCore_coverage_floor` gives `w(reachGap i (outN i)) > 0`)!
  have hgap_pos : ∀ i : V, 0 < ∑ k ∈ gapN D i, w k := fun i => by
    have hOne : (outN D i).Nonempty := by
      by_contra hempty
      have heqi := C.heq i
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero, add_zero] at heqi
      have hle : w i ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ i)
      linarith
    have hfl := shiftCore_coverage_floor C i hOne Subset.rfl
    rw [hreach_full i] at hfl
    have hOpos : 0 < ∑ j ∈ outN D i, w j := sum_pos (fun j _ => C.hw_pos j) hOne
    linarith [C.hw_pos i]
  -- Construct exact nonnegative row transport `τ i` for every row `i`!
  have hτ_ex : ∀ i : V, ∃ τ_i : V → V → ℝ,
      (∀ j k, 0 ≤ τ_i j k) ∧
      (∀ j k, τ_i j k ≠ 0 → j ∈ outN D i ∧ k ∈ gapN D i ∧ D j k) ∧
      (∀ j ∈ outN D i, (∑ k ∈ gapN D i, τ_i j k) = w j * h i j) ∧
      (∀ k ∈ gapN D i, (∑ j ∈ outN D i, τ_i j k) = w k) := fun i => by
    have htot : (∑ j ∈ outN D i, w j * h i j) = ∑ k ∈ gapN D i, w k := by
      rw [(hH i).total, hreach_full i]
    refine exists_hall_transport (A := outN D i) (B := gapN D i) (E := D)
      (fun j _ => mul_nonneg (C.hw_pos j).le ((hH i).nn j)) (fun k _ => (C.hw_pos k).le)
      htot (by rw [htot]; exact hgap_pos i) (fun S hSO => ?_)
    have hsubm : ∀ A B : Finset V,
        (∑ k ∈ reachGap D i (A ∪ B), w k) + (∑ k ∈ reachGap D i (A ∩ B), w k) ≤
          (∑ k ∈ reachGap D i A, w k) + (∑ k ∈ reachGap D i B, w k) := fun A B => by
      simp_rw [reachGap_eq_biUnion]
      exact coverage_submodular (fun k => (C.hw_pos k).le) _ A B
    exact rowRates_dominated (hH i) C.hw_pos hsubm hSO
  choose τ hτ_nn hτ_supp hτ_out hτ_gap using hτ_ex
  -- Define routed mass `r i k := ∑ j ∈ outN D i, (γ j / h i j) * τ i j k` on `k ∈ gapN D i`!
  let r : V → V → ℝ := fun i k => ∑ j ∈ outN D i, (γ j / h i j) * τ i j k
  -- Fact 1: Row mass conservation `∑_{k ∈ gapN D i} r i k = ∑_{j ∈ outN D i} w j * γ j`!
  have hr_sum : ∀ i : V, ∑ k ∈ gapN D i, r i k = ∑ j ∈ outN D i, w j * γ j := fun i => by
    dsimp only [r]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, hτ_out i j hj]
    have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
    field_simp
  -- Fact 2: 4-cycle reciprocal product bound `∑_i w_i ∑_{k ∈ gapN D i} r i k * Q k i ≤ ∑_j w_j γ_j * w(gapN D j)`!
  have hprod_le :
      (∑ i : V, w i * ∑ k ∈ gapN D i, r i k * arcQuote D h k i) ≤
        ∑ j : V, w j * γ j * ∑ k ∈ gapN D j, w k := by
    have hrow : ∀ i : V,
        (∑ k ∈ gapN D i, r i k * arcQuote D h k i) ≤ ∑ j ∈ outN D i, w j * γ j * g j i := fun i => by
      dsimp only [r]
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
      have hterm : ∀ k ∈ gapN D i, (γ j / h i j) * τ i j k * arcQuote D h k i ≤
          (γ j / h i j) * τ i j k * g j i := fun k _ => by
        by_cases h0 : τ i j k = 0
        · simp [h0]
        · have hjk : D j k := (hτ_supp i j k h0).2.2
          have hq := reciprocal_four_cycle C.hf C.hw_pos hH hG (mem_outN.mp hj) hjk
          exact mul_le_mul_of_nonneg_left hq (mul_nonneg (div_nonneg (hγ_nn j) hhpos.le) (hτ_nn i j k))
      refine (sum_le_sum hterm).trans ?_
      rw [← sum_mul, ← mul_sum, hτ_out i j hj]
      have hsimp : γ j / h i j * (w j * h i j) * g j i = w j * γ j * g j i := by field_simp
      rw [hsimp]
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
  -- Fact 3: Cost lower bound `∑_i w_i ∑_{k ∈ gapN D i} (w_k - r i k) * (1 - Q k i) ≥ -PureArcCost`!
  have hcost_bound :
      -(∑ i : V, w i * ∑ j ∈ outN D i, w j *
          (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
           max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j))) ≤
        ∑ i : V, w i * ∑ k ∈ gapN D i, (w k - r i k) * (1 - arcQuote D h k i) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (C.hw_pos i).le
    have hrow_c :
        ∑ k ∈ gapN D i, (r i k - w k) * (1 - arcQuote D h k i) ≤
          ∑ j ∈ outN D i, w j *
            (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
             max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j)) := by
      have hdecomp : ∀ k ∈ gapN D i,
          (r i k - w k) * (1 - arcQuote D h k i) =
            ∑ j ∈ outN D i, (τ i j k / h i j) * ((γ j - h i j) * (1 - arcQuote D h k i)) := fun k hk => by
        dsimp only [r]
        rw [← hτ_gap i k hk, ← sum_sub_distrib, sum_mul]
        refine sum_congr rfl fun j hj => ?_
        have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
        field_simp
      rw [sum_congr rfl hdecomp, sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hhpos : 0 < h i j := by linarith [shiftCore_rates_gt_two_thirds C i (hH i) hj]
      have hpt : ∀ k ∈ gapN D i,
          (τ i j k / h i j) * ((γ j - h i j) * (1 - arcQuote D h k i)) ≤
            (τ i j k / h i j) *
              (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
               max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j)) := fun k hk => by
        by_cases h0 : τ i j k = 0
        · simp [h0]
        · have hjk : D j k := (hτ_supp i j k h0).2.2
          have hnn : 0 ≤ τ i j k / h i j := div_nonneg (hτ_nn i j k) hhpos.le
          refine mul_le_mul_of_nonneg_left ?_ hnn
          have hU := le_arcUpper (D := D) h hk hjk
          have hL := arcLower_le (D := D) h hk hjk
          rcases le_total (h i j) (γ j) with hle | hle
          · have h1 : max (0 : ℝ) (γ j - h i j) = γ j - h i j := max_eq_right (sub_nonneg.mpr hle)
            have h2 : max (0 : ℝ) (h i j - γ j) = 0 := max_eq_left (sub_nonpos.mpr hle)
            rw [h1, h2, zero_mul, add_zero]
            exact mul_le_mul_of_nonneg_left ((le_max_right 0 _).trans hU) (sub_nonneg.mpr hle)
          · have h1 : max (0 : ℝ) (γ j - h i j) = 0 := max_eq_left (sub_nonpos.mpr hle)
            have h2 : max (0 : ℝ) (h i j - γ j) = h i j - γ j := max_eq_right (sub_nonneg.mpr hle)
            rw [h1, h2, zero_mul, zero_add]
            have hneg : -(1 - arcQuote D h k i) ≤ -arcLower D h i j :=
              neg_le_neg (hL.trans (min_le_right 0 _))
            have hmul := mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr hle)
            linarith
      refine (sum_le_sum hpt).trans ?_
      rw [← sum_mul, ← sum_div, hτ_out i j hj]
      have hsimp : (w j * h i j) / h i j = w j := by field_simp
      rw [hsimp]
    have hneg : ∑ k ∈ gapN D i, (w k - r i k) * (1 - arcQuote D h k i) =
        -(∑ k ∈ gapN D i, (r i k - w k) * (1 - arcQuote D h k i)) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ => by ring
    linarith
  -- Fact 4: Lower bound `∑_i w_i * w(outN D i) ≤ ∑_i w_i ∑_{k ∈ gapN D i} w_k * Q k i` (4 lines via `τ`!)
  have hQ_ge : (∑ i : V, w i * ∑ j ∈ outN D i, w j) ≤
      ∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i := by
    have hswap : (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) =
        ∑ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i := by
      have ha' : ∀ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i =
          ∑ k : V, if k ∈ gapN D i then w k * (w i * arcQuote D h k i) else 0 := fun i => by
        rw [mul_sum, ← sum_filter]; refine sum_congr (by ext k; simp) fun k _ => by ring
      have hb' : ∀ k : V, w k * ∑ i ∈ gapN D k, w i * arcQuote D h k i =
          ∑ i : V, if i ∈ gapN D k then w k * (w i * arcQuote D h k i) else 0 := fun k => by
        rw [mul_sum, ← sum_filter]; refine sum_congr (by ext i; simp) fun i _ => rfl
      simp_rw [ha', hb']; rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
        by_cases h : k ∈ gapN D i
        · simp [h, gapN_symm.mp h]
        · simp [h, mt gapN_symm.mpr h]
    rw [hswap]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (C.hw_pos k).le
    have hlow : ∀ i ∈ gapN D k, (∑ j ∈ outN D k, τ k j i * (1 / h k j)) ≤ w i * arcQuote D h k i := fun i hi => by
      rw [← hτ_gap k i hi, sum_mul]
      refine sum_le_sum fun j hj => ?_
      by_cases h0 : τ k j i = 0
      · simp [h0]
      · have hji : D j i := (hτ_supp k j i h0).2.2
        have hmem : j ∈ outN D k ∩ inN D i := mem_inter.mpr ⟨hj, mem_inN.mpr hji⟩
        have hqle : 1 / h k j ≤ arcQuote D h k i := by
          have hne : (outN D k ∩ inN D i).Nonempty := ⟨j, hmem⟩
          unfold arcQuote
          simp only [hne, ↓reduceDIte]
          exact le_max' _ _ (mem_image_of_mem (fun j => 1 / h k j) hmem)
        exact mul_le_mul_of_nonneg_left hqle (hτ_nn k j i)
    refine le_trans ?_ (sum_le_sum hlow)
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun j hj => ?_)
    rw [← sum_mul, hτ_out k j hj]
    have hhpos : 0 < h k j := by linarith [shiftCore_rates_gt_two_thirds C k (hH k) hj]
    field_simp
  -- Fact 5: Expand `∑_i w_i ∑_{k ∈ gapN D i} (w_k - r i k) * (1 - Q k i)` and conclude `2 * W ≤ 0`!
  have hexpand :
      (∑ i : V, w i * ∑ k ∈ gapN D i, (w k - r i k) * (1 - arcQuote D h k i)) =
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k) -
        (∑ i : V, w i * ∑ k ∈ gapN D i, w k * arcQuote D h k i) -
        (∑ i : V, w i * ∑ k ∈ gapN D i, r i k) +
        (∑ i : V, w i * ∑ k ∈ gapN D i, r i k * arcQuote D h k i) := by
    have hpt : ∀ i : V,
        w i * ∑ k ∈ gapN D i, (w k - r i k) * (1 - arcQuote D h k i) =
          w i * (∑ k ∈ gapN D i, w k) -
          w i * (∑ k ∈ gapN D i, w k * arcQuote D h k i) -
          w i * (∑ k ∈ gapN D i, r i k) +
          w i * (∑ k ∈ gapN D i, r i k * arcQuote D h k i) := fun i => by
      have hinner : ∑ k ∈ gapN D i, (w k - r i k) * (1 - arcQuote D h k i) =
          (∑ k ∈ gapN D i, w k) - (∑ k ∈ gapN D i, w k * arcQuote D h k i) -
          (∑ k ∈ gapN D i, r i k) + (∑ k ∈ gapN D i, r i k * arcQuote D h k i) := by
        have h1 : ∀ k, (w k - r i k) * (1 - arcQuote D h k i) =
            ((w k - w k * arcQuote D h k i) - r i k) + r i k * arcQuote D h k i := fun _ => by ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib]
      rw [hinner]; ring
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
  have hgap_in_id : ∀ j : V,
      (∑ k ∈ gapN D j, w k) - (∑ i ∈ inN D j, w i) =
        -2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) - 1 := fun j => by
    have h4 := four_way_sum hf2 w j
    have heq := C.heq j
    linarith
  have hcomb_gamma :
      (∑ j : V, w j * γ j * ∑ k ∈ gapN D j, w k) - (∑ j : V, w j * γ j * ∑ i ∈ inN D j, w i) =
        -2 * (∑ j : V, w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) - ∑ j : V, w j * γ j := by
    rw [← sum_sub_distrib]
    have hpt : ∀ j : V,
        w j * γ j * (∑ k ∈ gapN D j, w k) - w j * γ j * (∑ i ∈ inN D j, w i) =
          -2 * (w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) - w j * γ j := fun j => by
      have h1 := hgap_in_id j
      calc w j * γ j * (∑ k ∈ gapN D j, w k) - w j * γ j * (∑ i ∈ inN D j, w i)
          = w j * γ j * ((∑ k ∈ gapN D j, w k) - (∑ i ∈ inN D j, w i)) := by ring
        _ = w j * γ j * (-2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) - 1) := by rw [h1]
        _ = -2 * (w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) - w j * γ j := by ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  have hquad := shiftCore_quadratic_gap C
  linarith

/-- **Pure Arc-Only Primal Implies `False` on `ShiftCore`:**
Given ANY `ShiftCore D w` and coverage rates `h` (`RowRates` on `reachGap D i`), if there exists
a single nonnegative vector `γ : V → ℝ` with `∑ j, w j * γ j = ∑ j, w j` satisfying
$$\sum_{i \to j} w_i w_j \Bigl[\max(0, \gamma_j - h_{ij}) \cdot U_{ij} + \max(0, h_{ij} - \gamma_j) \cdot (-L_{ij})\Bigr] \le 2 \sum_j w_j \gamma_j D_j,$$
then `False` (yielding `2 * ∑ w ≤ 0`)! -/
theorem pure_arc_primal_implies_false [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {h : V → V → ℝ}
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {γ : V → ℝ} (hγ_nn : ∀ j, 0 ≤ γ j) (hγ_mass : (∑ j : V, w j * γ j) = ∑ j : V, w j)
    (hprimal :
      (∑ i : V, w i * ∑ j ∈ outN D i, w j *
          (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
           max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j))) ≤
        2 * ∑ j : V, w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) :
    False := by
  have hWpos : 0 < ∑ v : V, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
  linarith only [pure_arc_bound C hH hγ_nn, hγ_mass, hprimal, hWpos]

/-- **Pure Arc-Only Dual Implies Pure Arc-Only Primal (via Sion Minimax on `Δ(V) × ∏ [L, U]`):**
If for every arc charge `z : V → V → ℝ` in `[arcLower D h i j, arcUpper D h i j]` there is a
vertex `j` with `W * (∑_{i ∈ inN D j} w_i z_{ij} - 2 D_j) ≤ ∑_{i→k} w_i w_k h_{ik} z_{ik}`,
then there exists `γ ≥ 0` with `∑ w_j γ_j = W` satisfying the Pure Arc-Only Primal inequality! -/
theorem pure_arc_dual_implies_primal [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) {h : V → V → ℝ}
    (hdual : ∀ z : V → V → ℝ,
      (∀ i j, D i j → arcLower D h i j ≤ z i j ∧ z i j ≤ arcUpper D h i j) →
      ∃ j : V, (∑ v : V, w v) *
          ((∑ i ∈ inN D j, w i * z i j) - 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) ≤
        ∑ i : V, w i * ∑ k ∈ outN D i, w k * h i k * z i k) :
    ∃ γ : V → ℝ, (∀ j, 0 ≤ γ j) ∧ (∑ j : V, w j * γ j) = (∑ j : V, w j) ∧
      (∑ i : V, w i * ∑ j ∈ outN D i, w j *
          (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
           max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j))) ≤
        2 * ∑ j : V, w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k) := by
  let W : ℝ := ∑ v : V, w v
  have hWpos : 0 < W := sum_pos (fun v _ => hw v) univ_nonempty
  let Δ := LeanCH.BR.FiniteDual.simplex (V := V)
  have hΔ_ne : Δ.Nonempty := LeanCH.BR.FiniteDual.simplex_nonempty
  have hΔ_conv : Convex ℝ Δ := LeanCH.BR.FiniteDual.simplex_convex
  have hΔ_comp : IsCompact Δ := LeanCH.BR.FiniteDual.simplex_compact
  let Box : Set (V × V → ℝ) := Set.pi Set.univ fun e => Set.Icc (arcLower D h e.1 e.2) (arcUpper D h e.1 e.2)
  have hLU : ∀ e : V × V, arcLower D h e.1 e.2 ≤ arcUpper D h e.1 e.2 := fun e =>
    (arcLower_nonpos h e.1 e.2).trans (arcUpper_nonneg h e.1 e.2)
  have hBox_ne : Box.Nonempty := ⟨fun e => arcLower D h e.1 e.2, fun e _ => Set.left_mem_Icc.mpr (hLU e)⟩
  have hBox_conv : Convex ℝ Box := convex_pi fun e _ => convex_Icc _ _
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun e => isCompact_Icc
  -- Payoff `F(p, z) = ∑_j p j * (W * (∑_{i ∈ inN D j} w_i z(i,j) - 2 D_j)) - ∑_i w_i ∑_{k ∈ outN D i} w_k h_{ik} z(i,k)`.
  let Dbal : V → ℝ := fun j => (∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k
  let F : (V → ℝ) → (V × V → ℝ) → ℝ := fun p z =>
    (∑ j : V, p j * (W * ((∑ i ∈ inN D j, w i * z (i, j)) - 2 * Dbal j))) -
      ∑ i : V, w i * ∑ k ∈ outN D i, w k * h i k * z (i, k)
  have hcont_p : ∀ z, Continuous (fun p => F p z) := fun z =>
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).sub continuous_const
  have hcont_z : ∀ p, Continuous (fun z => F p z) := fun p =>
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.mul
      ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply (i, j))).sub
        continuous_const))).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply (i, k))))
  have hconv_p : ∀ z, ConvexOn ℝ Δ (fun p => F p z) := fun z =>
    ⟨hΔ_conv, fun p1 _ p2 _ c1 c2 _ _ hsum => by
      dsimp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (∑ j : V, (c1 * p1 j + c2 * p2 j) * (W * ((∑ i ∈ inN D j, w i * z (i, j)) - 2 * Dbal j))) =
          c1 * (∑ j : V, p1 j * (W * ((∑ i ∈ inN D j, w i * z (i, j)) - 2 * Dbal j))) +
          c2 * (∑ j : V, p2 j * (W * ((∑ i ∈ inN D j, w i * z (i, j)) - 2 * Dbal j))) := by
        simp_rw [add_mul, sum_add_distrib, mul_sum, mul_assoc]
      rw [h1]
      have h2 : ∑ i : V, w i * ∑ k ∈ outN D i, w k * h i k * z (i, k) =
          (c1 + c2) * ∑ i : V, w i * ∑ k ∈ outN D i, w k * h i k * z (i, k) := by rw [hsum, one_mul]
      linarith⟩
  have hconc_z : ∀ p, ConcaveOn ℝ Box (fun z => F p z) := fun p =>
    ⟨hBox_conv, fun z1 _ z2 _ c1 c2 _ _ hsum => by
      dsimp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hpt1 : ∀ j : V,
          p j * (W * ((∑ i ∈ inN D j, w i * (c1 * z1 (i, j) + c2 * z2 (i, j))) - 2 * Dbal j)) =
            c1 * (p j * (W * ((∑ i ∈ inN D j, w i * z1 (i, j)) - 2 * Dbal j))) +
            c2 * (p j * (W * ((∑ i ∈ inN D j, w i * z2 (i, j)) - 2 * Dbal j))) := fun j => by
        have hin : ∑ i ∈ inN D j, w i * (c1 * z1 (i, j) + c2 * z2 (i, j)) =
            c1 * (∑ i ∈ inN D j, w i * z1 (i, j)) + c2 * (∑ i ∈ inN D j, w i * z2 (i, j)) := by
          simp_rw [mul_add, sum_add_distrib, mul_sum, mul_left_comm]
        rw [hin]
        have h2d : (2 : ℝ) * Dbal j = (c1 + c2) * (2 * Dbal j) := by rw [hsum, one_mul]
        calc p j * (W * (c1 * (∑ i ∈ inN D j, w i * z1 (i, j)) + c2 * (∑ i ∈ inN D j, w i * z2 (i, j)) - 2 * Dbal j))
            = p j * (W * (c1 * (∑ i ∈ inN D j, w i * z1 (i, j)) + c2 * (∑ i ∈ inN D j, w i * z2 (i, j)) - (c1 + c2) * (2 * Dbal j))) := by rw [← h2d]
          _ = c1 * (p j * (W * ((∑ i ∈ inN D j, w i * z1 (i, j)) - 2 * Dbal j))) +
              c2 * (p j * (W * ((∑ i ∈ inN D j, w i * z2 (i, j)) - 2 * Dbal j))) := by ring
      have hpt2 : ∀ i : V,
          w i * ∑ k ∈ outN D i, w k * h i k * (c1 * z1 (i, k) + c2 * z2 (i, k)) =
            c1 * (w i * ∑ k ∈ outN D i, w k * h i k * z1 (i, k)) +
            c2 * (w i * ∑ k ∈ outN D i, w k * h i k * z2 (i, k)) := fun i => by
        have hin : ∑ k ∈ outN D i, w k * h i k * (c1 * z1 (i, k) + c2 * z2 (i, k)) =
            c1 * (∑ k ∈ outN D i, w k * h i k * z1 (i, k)) +
            c2 * (∑ k ∈ outN D i, w k * h i k * z2 (i, k)) := by
          have ha : ∀ k, w k * h i k * (c1 * z1 (i, k) + c2 * z2 (i, k)) =
              c1 * (w k * h i k * z1 (i, k)) + c2 * (w k * h i k * z2 (i, k)) := fun _ => by ring
          simp_rw [ha, sum_add_distrib, ← mul_sum]
        rw [hin]; ring
      simp_rw [hpt1, hpt2, sum_add_distrib, ← mul_sum]; linarith⟩
  obtain ⟨ps, hps, zs, hzs, hsaddle⟩ := Sion.exists_isSaddlePointOn
    (f := F) hΔ_ne hΔ_conv hΔ_comp
    (fun z _ => (hcont_p z).lowerSemicontinuous.lowerSemicontinuousOn Δ)
    (fun z _ => (hconv_p z).quasiconvexOn)
    hBox_conv hBox_ne hBox_comp
    (fun p _ => (hcont_z p).upperSemicontinuous.upperSemicontinuousOn Box)
    (fun p _ => (hconc_z p).quasiconcaveOn)
  -- By `hdual`, `F ps zs ≤ 0`!
  have hval_le0 : F ps zs ≤ 0 := by
    obtain ⟨j0, hj0⟩ := hdual (fun i j => zs (i, j)) fun i j _ => hzs (i, j) trivial
    let p0 : V → ℝ := fun j => if j = j0 then 1 else 0
    have hp0 : p0 ∈ Δ := ⟨fun j => by dsimp [p0]; split_ifs <;> norm_num, by simp [p0]⟩
    have hle := hsaddle p0 hp0 zs hzs
    have hFp0 : F p0 zs = W * ((∑ i ∈ inN D j0, w i * zs (i, j0)) - 2 * Dbal j0) -
        ∑ i : V, w i * ∑ k ∈ outN D i, w k * h i k * zs (i, k) := by
      dsimp only [F, p0]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    linarith
  -- Set `γ j := W * ps j / w j ≥ 0`, and test `F ps z_adv ≤ 0` at the adverse box corner `z_adv`!
  let γ : V → ℝ := fun j => W * ps j / w j
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j => div_nonneg (mul_nonneg hWpos.le (hps.1 j)) (hw j).le
  have hγ_mass : ∑ j : V, w j * γ j = W := by
    have hpt : ∀ j : V, w j * γ j = W * ps j := fun j => by
      dsimp only [γ]; exact mul_div_cancel₀ _ (hw j).ne'
    simp_rw [hpt, ← mul_sum, hps.2, mul_one]
  let zAdv : V × V → ℝ := fun e =>
    if h e.1 e.2 ≤ γ e.2 then arcUpper D h e.1 e.2 else arcLower D h e.1 e.2
  have hzAdv_box : zAdv ∈ Box := fun e _ => by
    dsimp only [zAdv]; split_ifs
    · exact Set.right_mem_Icc.mpr (hLU e)
    · exact Set.left_mem_Icc.mpr (hLU e)
  have hle_adv : F ps zAdv ≤ 0 := (hsaddle ps hps zAdv hzAdv_box).trans hval_le0
  -- Rewrite `F ps zAdv` directly as `PureArcCost - 2 * ∑ w_j γ_j D_j`!
  have hF_eq : F ps zAdv =
      (∑ i : V, w i * ∑ j ∈ outN D i, w j *
          (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
           max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j))) -
        2 * ∑ j : V, w j * γ j * Dbal j := by
    have hterm1 : (∑ j : V, ps j * (W * ((∑ i ∈ inN D j, w i * zAdv (i, j)) - 2 * Dbal j))) =
        (∑ i : V, w i * ∑ j ∈ outN D i, w j * γ j * zAdv (i, j)) - 2 * ∑ j : V, w j * γ j * Dbal j := by
      have h1 : ∀ j : V, ps j * (W * ((∑ i ∈ inN D j, w i * zAdv (i, j)) - 2 * Dbal j)) =
          w j * γ j * (∑ i ∈ inN D j, w i * zAdv (i, j)) - 2 * (w j * γ j * Dbal j) := fun j => by
        have hwγ : w j * γ j = W * ps j := by dsimp only [γ]; exact mul_div_cancel₀ _ (hw j).ne'
        rw [hwγ]; ring
      simp_rw [h1, sum_sub_distrib, ← mul_sum]
      congr 1
      have ha : ∀ j : V, w j * γ j * ∑ i ∈ inN D j, w i * zAdv (i, j) =
          ∑ i : V, if D i j then w i * (w j * γ j * zAdv (i, j)) else 0 := fun j => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
      have hb : ∀ i : V, w i * ∑ j ∈ outN D i, w j * γ j * zAdv (i, j) =
          ∑ j : V, if D i j then w i * (w j * γ j * zAdv (i, j)) else 0 := fun i => by
        rw [mul_sum, outN, sum_filter]
      simp_rw [ha, hb]; rw [sum_comm]
    dsimp only [F]
    rw [hterm1]
    have hdiff : (∑ i : V, w i * ∑ j ∈ outN D i, w j * γ j * zAdv (i, j)) -
        (∑ i : V, w i * ∑ k ∈ outN D i, w k * h i k * zAdv (i, k)) =
        ∑ i : V, w i * ∑ j ∈ outN D i, w j *
          (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
           max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      dsimp only [zAdv]
      by_cases hle : h i j ≤ γ j
      · simp only [hle, ↓reduceIte, max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]
        ring
      · push Not at hle
        simp only [hle.not_ge, ↓reduceIte, max_eq_left (sub_nonpos.mpr hle.le), max_eq_right (sub_nonneg.mpr hle.le)]
        ring
    linarith
  exact ⟨γ, hγ_nn, hγ_mass, by linarith⟩

end PureArcOnly

/-! ## Section 4: Unconditional 4-Line Circulation-Argmax Lemma -/

section CirculationArgmax

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Circulation-Argmax Lemma:**
For ANY strictly positive weight matrix `M : V → V → ℝ` (`∀ i j, 0 < M i j`) on finite nonempty `V`,
there exists a strictly positive circulation scaling `x : V → ℝ` (`∀ j, ∑ i, x i * M i j = x j * ∑ k, M j k`)
and a maximizing vertex `jStar : V` (`∀ i, x i ≤ x jStar`) such that
$$\sum_k M(j^*, k) = \sum_i M(i, j^*) - \frac{1}{x(j^*)} \sum_i (x(j^*) - x(i)) M(i, j^*) \le \sum_i M(i, j^*).$$ -/
theorem exists_circulation_argmax_bound [Nonempty V] (M : V → V → ℝ) (hM : ∀ i j, 0 < M i j) :
    ∃ (x : V → ℝ) (jStar : V),
      (∀ i, 0 < x i) ∧
      (∀ i, x i ≤ x jStar) ∧
      (∀ j, (∑ i : V, x i * M i j) = x j * ∑ k : V, M j k) ∧
      (∑ k : V, M jStar k) =
        (∑ i : V, M i jStar) - (∑ i : V, (x jStar - x i) * M i jStar) / x jStar ∧
      (∑ k : V, M jStar k) ≤ ∑ i : V, M i jStar := by
  let r : V → ℝ := fun i => ∑ k : V, M i k
  have hr_pos : ∀ i : V, 0 < r i := fun i => sum_pos (fun k _ => hM i k) univ_nonempty
  let P : V → V → ℝ := fun i j => M i j / r i
  have hP_pos : ∀ i j, 0 < P i j := fun i j => div_pos (hM i j) (hr_pos i)
  have hP_row : ∀ i, ∑ j : V, P i j = 1 := fun i => by
    simp only [P, ← sum_div]; exact div_self (hr_pos i).ne'
  -- Existence of stationary distribution `β` via `fair_of_no_bad`:
  let Q : V → V → ℝ := fun i j => P i j - if i = j then 1 else 0
  have hno_bad : ¬ ∃ y ∈ LeanCH.BR.FiniteDual.simplex (V := V),
      ∀ u : V, LeanCH.BR.FiniteDual.row Q y u < 0 := by
    rintro ⟨y, _, hy⟩
    obtain ⟨uMin, _, hmin⟩ := exists_min_image univ y univ_nonempty
    have hge : 0 ≤ LeanCH.BR.FiniteDual.row Q y uMin := by
      unfold LeanCH.BR.FiniteDual.row Q
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      have hle : y uMin ≤ ∑ v : V, P uMin v * y v := by
        calc y uMin = (∑ v : V, P uMin v) * y uMin := by rw [hP_row uMin, one_mul]
          _ = ∑ v : V, P uMin v * y uMin := sum_mul _ _ _
          _ ≤ ∑ v : V, P uMin v * y v := sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hmin v (mem_univ v)) (hP_pos uMin v).le
      linarith
    linarith [hy uMin]
  obtain ⟨β, ⟨hβ_nn, hβ_sum⟩, hcol_nn⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad Q hno_bad
  have hcol_eq : ∀ j : V, LeanCH.BR.FiniteDual.col Q β j = (∑ i : V, β i * P i j) - β j := fun j => by
    unfold LeanCH.BR.FiniteDual.col Q
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hsum_col : ∑ j : V, LeanCH.BR.FiniteDual.col Q β j = 0 := by
    simp_rw [hcol_eq, sum_sub_distrib, hβ_sum]
    rw [sum_comm]
    simp_rw [← mul_sum, hP_row, mul_one, hβ_sum, sub_self]
  have hβ_stat : ∀ j : V, ∑ i : V, β i * P i j = β j := fun j => by
    have h0 : LeanCH.BR.FiniteDual.col Q β j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ => hcol_nn k).mp hsum_col j (mem_univ j)
    rw [hcol_eq] at h0; linarith
  have hβ_pos : ∀ j : V, 0 < β j := fun j => by
    obtain ⟨i0, hi0⟩ : ∃ i0 : V, 0 < β i0 := by
      by_contra! h0
      have hle : ∑ i : V, β i ≤ 0 := sum_nonpos fun i _ => h0 i
      linarith
    rw [← hβ_stat j]
    exact lt_of_lt_of_le (mul_pos hi0 (hP_pos i0 j))
      (single_le_sum (fun i _ => mul_nonneg (hβ_nn i) (hP_pos i j).le) (mem_univ i0))
  let x : V → ℝ := fun i => β i / r i
  have hx_pos : ∀ i, 0 < x i := fun i => div_pos (hβ_pos i) (hr_pos i)
  have hx_circ : ∀ j, ∑ i : V, x i * M i j = x j * r j := fun j => by
    have h1 : ∀ i : V, x i * M i j = β i * P i j := fun i => by
      dsimp only [x, P]; ring
    simp_rw [h1, hβ_stat j]
    dsimp only [x]
    exact (div_mul_cancel₀ _ (hr_pos j).ne').symm
  obtain ⟨jStar, _, hjmax⟩ := exists_max_image univ x univ_nonempty
  have hmax : ∀ i, x i ≤ x jStar := fun i => hjmax i (mem_univ i)
  have hxStar_pos : 0 < x jStar := hx_pos jStar
  have hid : r jStar = (∑ i : V, M i jStar) - (∑ i : V, (x jStar - x i) * M i jStar) / x jStar := by
    have hsub : ∑ i : V, (x jStar - x i) * M i jStar = x jStar * (∑ i : V, M i jStar) - x jStar * r jStar := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hx_circ jStar]
    rw [hsub]
    field_simp
    ring
  have hgap_nn : 0 ≤ (∑ i : V, (x jStar - x i) * M i jStar) / x jStar :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hmax i)) (hM i jStar).le) hxStar_pos.le
  exact ⟨x, jStar, hx_pos, hmax, hx_circ, hid, by linarith⟩

end CirculationArgmax

/-! ## Section 5: Master Reductions of Full Literal `CH(3)` to the Pure Arc-Only Inequality -/

section MasterCH3

/-- **Master Pure Arc-Only Primal Reduction of Full Literal `CH(3)`:**
If every minimal maximal `3`-free `ShiftCore D w` (with greedy coverage rates `h` satisfying
`2 / 3 < h i j` on all arcs) admits a single nonnegative vector `γ : Fin m → ℝ` with
`∑ w_j γ_j = ∑ w_j` satisfying the Pure Arc-Only Primal inequality, then **full literal `CH(3)`**
holds for all `n, r` with `n ≤ 3 * r`! -/
theorem literal_CH3_of_pure_arc_primal
    (hArcPrimal :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ),
        ShiftCore D w →
        ∀ h : Fin m → Fin m → ℝ,
          (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
          (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
          ∃ γ : Fin m → ℝ, (∀ j, 0 ≤ γ j) ∧ (∑ j : Fin m, w j * γ j) = (∑ j : Fin m, w j) ∧
            (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j *
                (max (0 : ℝ) (γ j - h i j) * arcUpper D h i j +
                 max (0 : ℝ) (h i j - γ j) * (-arcLower D h i j))) ≤
              2 * ∑ j : Fin m, w j * γ j * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n r G hn hr hsize hloop hdeg
  by_cases h2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hdeg h2
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra hbad
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop hbad k hk (h.trans hq)
  have hfail : ShiftFail3 n := by
    refine ⟨hn, chAdj G n, inferInstance, hfree, fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hdv : (r : ℝ) ≤ ((outN (chAdj G n) i).card : ℝ) := by
      exact_mod_cast ch_minOutdeg_to_finset_card hdeg i
    have hn_le : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hsize
    linarith
  obtain ⟨m, hm_pos, D, _, w, C⟩ := exists_shiftCore_of_shiftFail3 hfail
  let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hh_ex : ∀ i : Fin m, ∃ h_i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) h_i := fun i =>
    exists_rowRates _ (by
      have : reachGap D i ∅ = ∅ := by ext k; simp [mem_reachGap]
      simp [this]) (fun A B hAB => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg, x, hx, hxk⟩ := mem_reachGap.mp hk
        exact mem_reachGap.mpr ⟨kg, x, hAB hx, hxk⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (outN D i)
  choose h hH using hh_ex
  have hfloor : ∀ i : Fin m, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j :=
    fun i _ hj => shiftCore_rates_gt_two_thirds C i (hH i) hj
  obtain ⟨γ, hγ_nn, hγ_mass, hprimal⟩ := hArcPrimal m hm_pos D w C h hH hfloor
  exact pure_arc_primal_implies_false C hH hγ_nn hγ_mass hprimal

/-- **Master Pure Arc-Only Dual Reduction of Full Literal `CH(3)`:**
If on every minimal maximal `3`-free `ShiftCore D w` (with greedy coverage rates `h` satisfying
`2 / 3 < h i j` on all arcs), every arc-charge array `z` in `[arcLower D h i j, arcUpper D h i j]`
admits a single vertex `j` satisfying
`W * (∑_{i ∈ inN D j} w_i z_{ij} - 2 D_j) ≤ ∑_{i→k} w_i w_k h_{ik} z_{ik}`,
then **full literal `CH(3)`** holds for all `n, r` with `n ≤ 3 * r`! -/
theorem literal_CH3_of_pure_arc_dual
    (hArcDual :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ),
        ShiftCore D w →
        ∀ h : Fin m → Fin m → ℝ,
          (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
          (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
          ∀ z : Fin m → Fin m → ℝ,
            (∀ i j, D i j → arcLower D h i j ≤ z i j ∧ z i j ≤ arcUpper D h i j) →
            ∃ j : Fin m, (∑ v : Fin m, w v) *
                ((∑ i ∈ inN D j, w i * z i j) - 2 * ((∑ i ∈ inN D j, w i) - ∑ k ∈ outN D j, w k)) ≤
              ∑ i : Fin m, w i * ∑ k ∈ outN D i, w k * h i k * z i k) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_pure_arc_primal fun m hm D _ w C h hH hfloor => ?_
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact pure_arc_dual_implies_primal C.hw_pos (hArcDual m hm D w C h hH hfloor)

end MasterCH3

end

/-! ## Section 6: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.exists_hall_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hall_transport

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.exists_shiftCore_of_shiftFail3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_shiftCore_of_shiftFail3

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.pure_arc_primal_implies_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pure_arc_primal_implies_false

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.pure_arc_dual_implies_primal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pure_arc_dual_implies_primal

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.exists_circulation_argmax_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_circulation_argmax_bound

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.literal_CH3_of_pure_arc_primal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_pure_arc_primal

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.literal_CH3_of_pure_arc_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_pure_arc_dual

end LeanCH.DirectCapstone.Q3ArcHeadClosure

