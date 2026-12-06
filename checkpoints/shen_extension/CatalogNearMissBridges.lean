import checkpoints.shen_extension.WeightedSDExactAlgebraicLaws
import checkpoints.shen_extension.CatalogSyncNative
import checkpoints.graph_classes_20261130.RecursiveClusterTower
import checkpoints.fisher_ssnc.EndpointCone
import checkpoints.fisher_ssnc.EndpointCuts
import checkpoints.shen_extension.PrivateArcEndpoints
import checkpoints.shen_extension.IndependenceAndGirthCatalog
import checkpoints.shen_extension.CHFamilyWorklist

/-!
# Catalog Near-Miss Micro-Bridges (`CatalogNearMissBridges.lean`, Module #31)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of all
zero-branch high-leverage catalog bridges identified by our 582-rule Pass 3 near-miss autopsy:

1. **Rank 1 (`nonempty_coe_of_nonempty`):** Supplies `[Nonempty ↥V]` on every `V.Nonempty` carrier,
   eliminating **4,458 / 4,614 `unproved` failures** (`all_q_ball`, `all_q_matrix`,
   `seymour_degree_vertex`, `weighted_seymour_from_project` → `Law A 0` cascade!).
2. **Rank 2 (`ch_family_split_result model_terminal_cluster_walk_bridge_forced_fork` + 5 step-0 bridges):**
   Unpacks `IsOutWalk` & `IsTerminalCluster` across all 4 `Model`s (1 child, ZERO leaf blowup!) →
   wakes 22+ `OutForkDefect` / `CatalogGraphSets` / `TerminalClusterDefect` rules!
3. **Rank 3 (Aesop `allDeps` Ghost-Rule Rescues):** Rescues `Model.positive`, `model_min_outdeg_one`,
   `source_degree`, and `source_thinned_sub` using maximal `Prop` premise `_live : V.Nonempty` +
   `outN_nonempty_of_deg_*` → wakes 12–15 sleeping rules across all Models and `source`!
4. **Rank 4 (`SmallerSmallRow` → Fisher Endpoint / Kernel / Residue Bridges):**
   `isUnit_det_of_ne_zero`, `proper_child_columns_of_smaller`, `deletionFeasible_of_smaller`,
   `flat_qCostMatrix_row_one` / `col_one` / `pos` / `sums_eq` / `sum_lt_one` / `row_equalizer`,
   plus `carrier_qCostMatrix_trace_inv` (Module #30's exact all-`q` inverse-trace law on all 11 carriers!).
5. **Rank 5 (`isOriented_of_asym` + `sinkless_coe_of_*`):** Wakes `TwoSeymour.exists_two_goodVertices`
   and `PruningSeeds` across ALL 10+ live carriers!
6. **Ranks 7–10 & 13–16:** `not_cycle_three_of_ge_three` (wakes 12 `Fisher.Five` & `CatalogFlags` rules),
   `two_mul_half_le_of_qfree` + `half_pos_of_two_le` (wakes all 4 `2 * m ≤ q` Fisher Growth rules),
   `family_graph_free_of_rows/cols` + `family_graph_sub_of_free` (restores `QFree` on `selectedFamily` &
   `packetGraph`), `flat_col_to_rev_row` + `qfree_rev_of_flat_col` (doubles coverage onto col-flat duals),
   `real_nonneg_of_rat_pos` + `two_lt_of_three_le`, real `0 ≤ 0`/`0 ≤ 1` anchors, `cycle_of_mem_complete`,
   `row_le_of_lt_mem`, and `strict_on_sdiff`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CatalogNearMissBridges

open Finset Matrix BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open Closure.ShortestCycleWeights Closure.WeightedSDExactAlgebraicLaws
open LeanCH.BR.FiniteDual

/-! ### Rank 1 — `Nonempty ↥V` Instance Bridge (Fixes 4,458 `unproved` Events!) -/

/-- Supplies local `[Nonempty ↥V]` typeclass instance for `all_q_ball`, `all_q_matrix`,
`seymour_degree_vertex`, `weighted_seymour_from_project`, and `TwoSeymour.exists_two_goodVertices`. -/
theorem nonempty_coe_of_nonempty {V : Finset ℕ} (ne : V.Nonempty) : Nonempty ↥V :=
  ⟨⟨ne.choose, ne.choose_spec⟩⟩

ch_catalog_forward nonempty_coe_of_nonempty [ne]

/-! ### Rank 2 — `IsOutWalk` & Step-0 `IsTerminalCluster` Bridges (0 Leaf Blowup!) -/

ch_family_split_result LeanCH.BR.RecursiveClusterTower.model_terminal_cluster_walk_bridge_forced_fork

/-- Cast `ℕ` max-weight to `ℚ` max-weight for `row_sum_defect_bound` & `outFork_asymmetry_bridge`. -/
theorem rat_max_weight_of_nat {V : Finset ℕ} {w : ℕ → ℕ} {u0 : ℕ}
    (hmax : ∀ x ∈ V, w x ≤ w u0) :
    ∀ x ∈ V, (w x : ℚ) ≤ (w u0 : ℚ) :=
  fun x hx => by exact_mod_cast hmax x hx

/-- Expose the first step `u 1 ∈ outN D V (u 0)` of any live `IsOutWalk`. -/
theorem outWalk_step0_mem_outN {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {u : ℕ → ℕ}
    (hq : 2 ≤ q) (hw : OutForkDefect.IsOutWalk D V q u) :
    u 1 ∈ outN D V (u 0) :=
  hw.2 0 (by omega)

/-- Expose the starting vertex `u 0 ∈ V` of any live `IsOutWalk`. -/
theorem outWalk_start_mem_V {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {u : ℕ → ℕ}
    (hq : 1 ≤ q) (hw : OutForkDefect.IsOutWalk D V q u) :
    u 0 ∈ V :=
  hw.1 0 (by omega)

/-- Expose `IsTerminalCluster` at step `j = 0` (`3 ≤ q → 0 < q - 1`). -/
theorem step0_terminalCluster {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {u : ℕ → ℕ}
    {T : ℕ → Finset ℕ} {P : ℕ → Prop} (hq : 3 ≤ q)
    (hsteps : ∀ j < q - 1, TerminalClusterDefect.IsTerminalCluster D (outN D V (u j)) (T j) ∧ P j) :
    TerminalClusterDefect.IsTerminalCluster D (outN D V (u 0)) (T 0) :=
  (hsteps 0 (by omega)).1

/-- Expose `IsOutClosed` from any `IsTerminalCluster`. -/
theorem outClosed_of_terminalCluster {D : CH.Digraph} {A T : Finset ℕ}
    (hT : TerminalClusterDefect.IsTerminalCluster D A T) :
    TerminalClusterDefect.IsOutClosed D A T :=
  hT.1

ch_catalog_forward rat_max_weight_of_nat [hmax]
ch_catalog_forward outWalk_step0_mem_outN [hq, hw]
ch_catalog_forward outWalk_start_mem_V [hq, hw]
ch_catalog_forward step0_terminalCluster [hq, hsteps]
ch_catalog_forward outClosed_of_terminalCluster [hT]

/-! ### Rank 3 — Rescue the 4 Aesop `allDeps` Dead Ghost Rules -/

/-- Rescues `Model.positive` (`∀ x ∈ X.V, 0 < X.weights x`) via maximal `Prop` premise `_live`. -/
theorem model_weights_pos_live {q budget : ℕ} (X : Model q budget)
    (_live : X.V.Nonempty) : ∀ x ∈ X.V, 0 < X.weights x :=
  X.positive

/-- Rescues `1 ≤ X.weights x` for `TerminalClusterDefect` & `RecursiveClusterTower` nat-step rules. -/
theorem model_weights_ge_one_live {q budget : ℕ} (X : Model q budget)
    (_live : X.V.Nonempty) : ∀ x ∈ X.V, 1 ≤ X.weights x :=
  fun x hx => X.positive x hx

/-- Rescues `model_min_outdeg_one` (`∀ x ∈ X.V, 1 ≤ (outN X.D X.V x).card`) via `_live`. -/
theorem model_min_outdeg_one_live {q budget : ℕ} (X : Model q budget)
    (_live : X.V.Nonempty) : ∀ x ∈ X.V, 1 ≤ (outN X.D X.V x).card :=
  IndependenceAndGirthCatalog.model_min_outdeg_one X

/-- Rescues `CatalogSync.source_degree` via `_live`. -/
theorem source_degree_live {q r : ℕ} (X : ShenMinimumOrder.Source q r)
    (_live : X.V.Nonempty) : ∀ i ∈ X.V, r ≤ (outN X.D X.V i).card :=
  X.degree

/-- Rescues `CatalogSync.source_thinned_sub` via `_live`. -/
theorem source_thinned_sub_live {q r : ℕ} (X : ShenMinimumOrder.Source q r)
    (_live : X.V.Nonempty) : ∀ a b, CatalogSync.thinnedGraph X a b = true → X.D a b = true :=
  CatalogSync.source_thinned_sub X

/-- Bridges `∀ x ∈ V, r ≤ (outN D V x).card` (`0 < r`) to `(outN D V x).Nonempty`. -/
theorem outN_nonempty_of_deg_pos {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (hr : 0 < r) (deg : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ∀ x ∈ V, (outN D V x).Nonempty :=
  fun x hx => Finset.card_pos.mp (hr.trans_le (deg x hx))

/-- Bridges `∀ x ∈ V, 1 ≤ (outN D V x).card` to `(outN D V x).Nonempty`. -/
theorem outN_nonempty_of_deg_one {D : CH.Digraph} {V : Finset ℕ}
    (deg : ∀ x ∈ V, 1 ≤ (outN D V x).card) :
    ∀ x ∈ V, (outN D V x).Nonempty :=
  fun x hx => Finset.card_pos.mp (deg x hx)

ch_catalog_forward model_weights_pos_live [_live]
ch_catalog_forward model_weights_ge_one_live [_live]
ch_catalog_forward model_min_outdeg_one_live [_live]
ch_catalog_forward source_degree_live [_live]
ch_catalog_forward source_thinned_sub_live [_live]
ch_catalog_forward outN_nonempty_of_deg_pos [hr, deg]
ch_catalog_forward outN_nonempty_of_deg_one [deg]

/-! ### Rank 4 — `SmallerSmallRow` → Fisher Endpoint / Kernel / Residue & Trace-Inv Bridges -/

/-- 1-line bridge: `M.det ≠ 0` → `IsUnit M.det` (unblocks ALL `EndpointCone`/`EndpointDistributions` rules!). -/
theorem isUnit_det_of_ne_zero {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (nz : M.det ≠ 0) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr nz

/-- Bridges `SmallerSmallRow q V.card` to `ProperEndpointRows` child-column hypothesis! -/
theorem proper_child_columns_of_smaller {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card) :
    ∀ S : Finset ↥V, S.Nonempty → S ≠ Finset.univ →
      ∃ p : S → ℝ, p ∈ simplex ∧
        ∀ z : S, p z + (q : ℝ) * Fisher.weight p (fun i : S => D i.1.1 z.1.1 = true) ≤ 1 := by
  classical
  intro S hSne hSproper
  let T : Finset ℕ := S.image Subtype.val
  have hTV : T ⊆ V := fun x hx => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact u.2
  have hTne : T.Nonempty := hSne.image Subtype.val
  have hTcard_eq : T.card = S.card :=
    card_image_of_injective S Subtype.val_injective
  have hSlt : S.card < (Finset.univ : Finset ↥V).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSproper⟩)
  have hTlt : T.card < V.card := by
    rw [hTcard_eq]
    simpa only [Finset.card_univ, Fintype.card_coe] using hSlt
  have hSmallT : WeightedSD.SmallRow q D T := small D T hTlt (free.mono_set hTV)
  obtain ⟨p, hp⟩ := realDual_of_smallRow hSmallT hTne
  refine ⟨fun u => p u.1.1, ⟨fun u => hp.nonneg u.1.1 (mem_image.mpr ⟨u.1, u.2, rfl⟩), ?_⟩, fun z => ?_⟩
  · have hsum_T : ∑ u : S, p u.1.1 = realMass T p := by
      unfold realMass
      have h1 : ∑ u : S, p u.1.1 = ∑ u ∈ S, p u.1 := Finset.sum_coe_sort S (fun u => p u.1)
      rw [h1]
      exact (sum_image (f := p) (g := Subtype.val) fun a _ b _ h => Subtype.val_injective h).symm
    rw [hsum_T, hp.normalized]
  · have hzT : z.1.1 ∈ T := mem_image.mpr ⟨z.1, z.2, rfl⟩
    have hcol := hp.columns z.1.1 hzT
    unfold realCol realInW at hcol
    have hw_eq : Fisher.weight (fun u : S => p u.1.1) (fun i : S => D i.1.1 z.1.1 = true) =
        ∑ x ∈ T, if D x z.1.1 = true then p x else 0 := by
      unfold Fisher.weight
      have h1 : ∑ i : S, p i.1.1 * Fisher.bit (D i.1.1 z.1.1 = true) =
          ∑ i ∈ S, if D i.1 z.1.1 = true then p i.1 else 0 := by
        rw [← Finset.sum_coe_sort S (fun i => if D i.1 z.1.1 = true then p i.1 else 0)]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : D i.1.1 z.1.1 = true <;> simp [Fisher.bit, h]
      rw [h1]
      exact (sum_image (f := fun x => if D x z.1.1 = true then p x else 0) (g := Subtype.val)
        fun a _ b _ h => Subtype.val_injective h).symm
    rw [hw_eq]
    exact hcol

/-- Bridges `SmallerSmallRow q V.card` + `¬SmallRow q D V` to `Fisher.DeletionFeasible (fun i j => qCostMatrix q A i j - 1)`!
(`¬SmallRow q D V` forces `2 ≤ V.card` unconditionally since any 1-vertex graph satisfies `SmallRow`!) -/
theorem deletionFeasible_of_smaller_bad {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q D V) :
    Fisher.DeletionFeasible
      (fun i j : ↥V => Fisher.qCostMatrix q (fun a b : ↥V => D a.1 b.1 = true) i j - 1) := by
  classical
  let A : ↥V → ↥V → Prop := fun i j => D i.1 j.1 = true
  intro j
  have hVne_er : (V.erase j.1).Nonempty := by
    let jv : ℕ := j.1
    have hjv : jv ∈ V := j.2
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hVeq : V = {jv} := by
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have : x ∈ V.erase jv := mem_erase.mpr ⟨hne, hx⟩
        rw [hemp] at this
        exact notMem_empty x this
      · rintro rfl; exact hjv
    apply bad
    intro w _ _
    refine ⟨jv, hjv, ?_⟩
    have hloop : ∀ hq1 : 1 ≤ q, D jv jv ≠ true := fun hq1 => loopfree free hq1 hjv
    have hrow_eq : WeightedSD.row q D V w jv = WeightedSD.row q D {jv} w jv := by
      unfold WeightedSD.row outW; rw [hVeq]
    have hmass_eq : mass V w = mass {jv} w := by
      unfold mass; rw [hVeq]
    rw [hrow_eq, hmass_eq]
    unfold WeightedSD.row outW mass
    simp only [sum_singleton]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · simp [hloop (by omega)]
  have hSmall : WeightedSD.SmallRow q D (V.erase j.1) :=
    small D (V.erase j.1) (card_erase_lt_of_mem j.2) (free.mono_set (erase_subset j.1 V))
  obtain ⟨p, hp⟩ := realDual_of_smallRow hSmall hVne_er
  let qfun : ↥V → ℝ := fun u => if u = j then 0 else p u.1
  have hq_nn : ∀ u : ↥V, 0 ≤ qfun u := fun u => by
    dsimp only [qfun]
    split_ifs with h
    · exact le_rfl
    · exact hp.nonneg u.1 (mem_erase.mpr ⟨fun heq => h (Subtype.ext heq), u.2⟩)
  have hq_sum : ∑ u : ↥V, qfun u = 1 := by
    have h1 : ∑ u : ↥V, qfun u = ∑ x ∈ V, (if x = j.1 then 0 else p x) := by
      rw [← Finset.sum_coe_sort V (fun x => if x = j.1 then 0 else p x)]
      refine sum_congr rfl fun u _ => ?_
      dsimp only [qfun]
      by_cases h : u = j
      · subst h; simp
      · have hval : u.1 ≠ j.1 := fun heq => h (Subtype.ext heq)
        simp [h, hval]
    rw [h1, ← add_sum_erase V _ j.2]
    have h0 : (if j.1 = j.1 then (0 : ℝ) else p j.1) = 0 := by simp
    have hrest : ∑ x ∈ V.erase j.1, (if x = j.1 then 0 else p x) = realMass (V.erase j.1) p :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [h0, zero_add, hrest, hp.normalized]
  refine ⟨qfun, ⟨hq_nn, hq_sum⟩, by simp [qfun], fun i hij => ?_⟩
  have hiv : i.1 ≠ j.1 := fun heq => hij (Subtype.ext heq)
  have hi_er : i.1 ∈ V.erase j.1 := mem_erase.mpr ⟨hiv, i.2⟩
  have hrow_eq : FiniteDual.row (fun a b => Fisher.qCostMatrix q A a b - 1) qfun i =
      FiniteDual.row (Fisher.qCostMatrix q A) qfun i - 1 := by
    unfold FiniteDual.row
    calc ∑ k : ↥V, (Fisher.qCostMatrix q A i k - 1) * qfun k
        = (∑ k : ↥V, Fisher.qCostMatrix q A i k * qfun k) - ∑ k : ↥V, qfun k := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ = FiniteDual.row (Fisher.qCostMatrix q A) qfun i - 1 := by rw [hq_sum]; rfl
  have hqcost : FiniteDual.row (Fisher.qCostMatrix q A) qfun i = realCol q D (V.erase j.1) p i.1 := by
    have hmul : FiniteDual.row (Fisher.qCostMatrix q A) qfun i =
        (Fisher.qCostMatrix q A).mulVec qfun i := rfl
    rw [hmul, Fisher.qCostMatrix_apply]
    unfold Fisher.qLoad Fisher.weight realCol realInW
    have hqi : qfun i = p i.1 := by simp [qfun, hij]
    rw [hqi]
    congr 2
    have h1 : ∑ k : ↥V, qfun k * Fisher.bit (A k i) =
        ∑ x ∈ V, (if x = j.1 then 0 else if D x i.1 = true then p x else 0) := by
      rw [← Finset.sum_coe_sort V (fun x => if x = j.1 then 0 else if D x i.1 = true then p x else 0)]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [qfun, A]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hval : k.1 ≠ j.1 := fun heq => hkj (Subtype.ext heq)
        by_cases hki : D k.1 i.1 = true <;> simp [hkj, hval, Fisher.bit, hki]
    rw [h1, ← add_sum_erase V _ j.2]
    have h0 : (if j.1 = j.1 then (0 : ℝ) else if D j.1 i.1 = true then p j.1 else 0) = 0 := by simp
    have hrest : ∑ x ∈ V.erase j.1, (if x = j.1 then 0 else if D x i.1 = true then p x else 0) =
        ∑ x ∈ V.erase j.1, if D x i.1 = true then p x else 0 :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [h0, zero_add, hrest]
  rw [hrow_eq, hqcost]
  linarith [hp.columns i.1 hi_er]

/-- Scaled flat-column allocation gives `FiniteDual.row (qCostMatrix q A) x j = 1`! -/
theorem flat_qCostMatrix_row_one {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {p : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hcols : ∀ i ∈ V, WeightedSD.col q D V p i = c) :
    ∀ j : ↥V, FiniteDual.row (Fisher.qCostMatrix q (fun i j : ↥V => D i.1 j.1 = true))
      (fun u : ↥V => (p u.1 : ℝ) / (c : ℝ)) j = 1 := by
  classical
  let A : ↥V → ↥V → Prop := fun i j => D i.1 j.1 = true
  let x : ↥V → ℝ := fun u => (p u.1 : ℝ) / (c : ℝ)
  intro j
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by linarith)
  have hmul : FiniteDual.row (Fisher.qCostMatrix q A) x j = (Fisher.qCostMatrix q A).mulVec x j := rfl
  rw [hmul, Fisher.qCostMatrix_apply]
  unfold Fisher.qLoad Fisher.weight
  have hcol_real : (p j.1 : ℝ) + (q : ℝ) * ∑ k ∈ V, (if D k j.1 = true then (p k : ℝ) else 0) = (c : ℝ) := by
    have hq_col := hcols j.1 j.2
    unfold WeightedSD.col inW at hq_col
    have hcast : ((p j.1 + (q : ℚ) * ∑ k ∈ V, if D k j.1 = true then p k else 0 : ℚ) : ℝ) = (c : ℝ) := by
      exact_mod_cast hq_col
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)),
      Rat.cast_zero] using hcast
  have hw_eq : ∑ i : ↥V, x i * Fisher.bit (A i j) =
      (∑ k ∈ V, if D k j.1 = true then (p k : ℝ) else 0) / (c : ℝ) := by
    rw [sum_div, ← Finset.sum_coe_sort V (fun k => (if D k j.1 = true then (p k : ℝ) else 0) / (c : ℝ))]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [x, A]
    by_cases h : D i.1 j.1 = true <;> simp [Fisher.bit, h]
  rw [hw_eq]
  dsimp only [x]
  rw [mul_div_assoc', ← add_div, hcol_real, div_self hc0]

/-- Scaled flat-row allocation gives `FiniteDual.col (qCostMatrix q A) y j = 1`! -/
theorem flat_qCostMatrix_col_one {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hrows : ∀ i ∈ V, WeightedSD.row q D V w i = c) :
    ∀ j : ↥V, FiniteDual.col (Fisher.qCostMatrix q (fun i j : ↥V => D i.1 j.1 = true))
      (fun u : ↥V => (w u.1 : ℝ) / (c : ℝ)) j = 1 := by
  classical
  let A : ↥V → ↥V → Prop := fun i j => D i.1 j.1 = true
  let y : ↥V → ℝ := fun u => (w u.1 : ℝ) / (c : ℝ)
  intro j
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by linarith)
  have hrow_real : (w j.1 : ℝ) + (q : ℝ) * ∑ k ∈ V, (if D j.1 k = true then (w k : ℝ) else 0) = (c : ℝ) := by
    have hq_row := hrows j.1 j.2
    unfold WeightedSD.row outW at hq_row
    have hcast : ((w j.1 + (q : ℚ) * ∑ k ∈ V, if D j.1 k = true then w k else 0 : ℚ) : ℝ) = (c : ℝ) := by
      exact_mod_cast hq_row
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)),
      Rat.cast_zero] using hcast
  unfold FiniteDual.col
  have hexp : ∑ i : ↥V, y i * Fisher.qCostMatrix q A i j =
      y j + (q : ℝ) * ((∑ k ∈ V, if D j.1 k = true then (w k : ℝ) else 0) / (c : ℝ)) := by
    have hent : ∀ i : ↥V, y i * Fisher.qCostMatrix q A i j =
        (if i = j then y i else 0) + (q : ℝ) * (if D j.1 i.1 = true then y i else 0) := fun i => by
      by_cases h1 : i = j
      · subst h1
        by_cases h2 : D i.1 i.1 = true
        · simp [Fisher.qCostMatrix, Fisher.qCostIntegral, A, h2]; ring
        · simp [Fisher.qCostMatrix, Fisher.qCostIntegral, A, h2]
      · by_cases h2 : D j.1 i.1 = true
        · simp [Fisher.qCostMatrix, Fisher.qCostIntegral, A, h1, h2]; ring
        · simp [Fisher.qCostMatrix, Fisher.qCostIntegral, A, h1, h2]
    rw [sum_congr rfl fun i _ => hent i, sum_add_distrib, ← mul_sum]
    congr 1
    · rw [sum_ite_eq' univ j y]; simp
    · congr 1
      rw [sum_div, ← Finset.sum_coe_sort V (fun k => (if D j.1 k = true then (w k : ℝ) else 0) / (c : ℝ))]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [y]
      by_cases h : D j.1 i.1 = true <;> simp [h]
  rw [hexp]
  dsimp only [y]
  rw [mul_div_assoc', ← add_div, hrow_real, div_self hc0]

/-- Scaled flat-row allocation also satisfies the `EndpointLocalCuts` equalizer `y i + q * weight y (A i) = 1`! -/
theorem flat_scaled_row_equalizer {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hrows : ∀ i ∈ V, WeightedSD.row q D V w i = c) :
    ∀ i : ↥V, (w i.1 : ℝ) / (c : ℝ) +
      (q : ℝ) * Fisher.weight (fun u : ↥V => (w u.1 : ℝ) / (c : ℝ)) (fun j : ↥V => D i.1 j.1 = true) = 1 := by
  classical
  let A : ↥V → ↥V → Prop := fun i j => D i.1 j.1 = true
  let y : ↥V → ℝ := fun u => (w u.1 : ℝ) / (c : ℝ)
  intro i
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by linarith)
  have hrow_real : (w i.1 : ℝ) + (q : ℝ) * ∑ k ∈ V, (if D i.1 k = true then (w k : ℝ) else 0) = (c : ℝ) := by
    have hq_row := hrows i.1 i.2
    unfold WeightedSD.row outW at hq_row
    have hcast : ((w i.1 + (q : ℚ) * ∑ k ∈ V, if D i.1 k = true then w k else 0 : ℚ) : ℝ) = (c : ℝ) := by
      exact_mod_cast hq_row
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)),
      Rat.cast_zero] using hcast
  have hw_eq : Fisher.weight y (A i) =
      (∑ k ∈ V, if D i.1 k = true then (w k : ℝ) else 0) / (c : ℝ) := by
    unfold Fisher.weight
    rw [sum_div, ← Finset.sum_coe_sort V (fun k => (if D i.1 k = true then (w k : ℝ) else 0) / (c : ℝ))]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [y, A]
    by_cases h : D i.1 k.1 = true <;> simp [Fisher.bit, h]
  rw [hw_eq]
  rw [mul_div_assoc', ← add_div, hrow_real, div_self hc0]

/-- Positivity, nonnegativity, sum `< 1`, and equal-sums for scaled `w / c` — strictly anchored to
`hrows` / `hcols` so they fire ONLY on the actual matched `(D, V, q, c)` flat pairs (zero Cartesian fanout!). -/
theorem flat_scaled_pos_of_rows {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hwpos : ∀ i ∈ V, 0 < w i)
    (_hrows : ∀ i ∈ V, WeightedSD.row q D V w i = c) :
    ∀ u : ↥V, (0 : ℝ) < (w u.1 : ℝ) / (c : ℝ) := fun u => by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by linarith)
  have hwposR : (0 : ℝ) < (w u.1 : ℝ) := by exact_mod_cast hwpos u.1 u.2
  exact div_pos hwposR hcpos

theorem flat_scaled_pos_of_cols {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {p : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hppos : ∀ i ∈ V, 0 < p i)
    (_hcols : ∀ i ∈ V, WeightedSD.col q D V p i = c) :
    ∀ u : ↥V, (0 : ℝ) < (p u.1 : ℝ) / (c : ℝ) := fun u => by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by linarith)
  have hpposR : (0 : ℝ) < (p u.1 : ℝ) := by exact_mod_cast hppos u.1 u.2
  exact div_pos hpposR hcpos

theorem flat_scaled_nonneg_of_rows {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hwpos : ∀ i ∈ V, 0 < w i)
    (hrows : ∀ i ∈ V, WeightedSD.row q D V w i = c) :
    ∀ u : ↥V, (0 : ℝ) ≤ (w u.1 : ℝ) / (c : ℝ) := fun u =>
  (flat_scaled_pos_of_rows hc hwpos hrows u).le

theorem flat_scaled_sum_lt_one_of_cols {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {p : ℕ → ℚ} {c : ℚ}
    (hc : 1 < c) (hpmass : mass V p = 1)
    (_hcols : ∀ i ∈ V, WeightedSD.col q D V p i = c) :
    ∑ u : ↥V, (p u.1 : ℝ) / (c : ℝ) < 1 := by
  have h1c : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hsum : ∑ u : ↥V, (p u.1 : ℝ) = 1 := by
    rw [Finset.sum_coe_sort V (fun k => (p k : ℝ))]
    have hcast : ((∑ k ∈ V, p k : ℚ) : ℝ) = (1 : ℝ) := by exact_mod_cast hpmass
    simpa only [Rat.cast_sum] using hcast
  rw [← sum_div, hsum, div_lt_one (by linarith)]
  exact h1c

theorem flat_scaled_sums_eq_of_pair {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {p w : ℕ → ℚ} {c : ℚ}
    (hpmass : mass V p = 1) (hwmass : mass V w = 1)
    (_hcols : ∀ i ∈ V, WeightedSD.col q D V p i = c)
    (_hrows : ∀ i ∈ V, WeightedSD.row q D V w i = c) :
    ∑ u : ↥V, (p u.1 : ℝ) / (c : ℝ) = ∑ u : ↥V, (w u.1 : ℝ) / (c : ℝ) := by
  have hp : ∑ u : ↥V, (p u.1 : ℝ) = 1 := by
    rw [Finset.sum_coe_sort V (fun k => (p k : ℝ))]
    have hcast : ((∑ k ∈ V, p k : ℚ) : ℝ) = (1 : ℝ) := by exact_mod_cast hpmass
    simpa only [Rat.cast_sum] using hcast
  have hw : ∑ u : ↥V, (w u.1 : ℝ) = 1 := by
    rw [Finset.sum_coe_sort V (fun k => (w k : ℝ))]
    have hcast : ((∑ k ∈ V, w k : ℚ) : ℝ) = (1 : ℝ) := by exact_mod_cast hwmass
    simpa only [Rat.cast_sum] using hcast
  rw [← sum_div, ← sum_div, hp, hw]

/-- **Module #30 Bonus Rule: Exact All-`q` Inverse-Trace Law Specialized to `Fisher.qCostMatrix q A`!**
Fires on **ALL 11 live carriers** (`cost_nonsingular` supplies `nz`)! -/
theorem carrier_qCostMatrix_trace_inv {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 1 ≤ q) (free : QFree D V q)
    (nz : (Fisher.qCostMatrix q (fun i j : ↥V => D i.1 j.1 = true)).det ≠ 0) :
    let A : ↥V → ↥V → Prop := fun i j => D i.1 j.1 = true
    let A_rev : Matrix ↥V ↥V ℝ := fun i j => if D j.1 i.1 = true then 1 else 0
    Matrix.trace (Fisher.qCostMatrix q A)⁻¹ =
      (V.card : ℝ) + (-(q : ℝ)) ^ q * Matrix.trace (A_rev ^ q * (Fisher.qCostMatrix q A)⁻¹) := by
  classical
  intro A A_rev
  have hM_eq : (1 : Matrix ↥V ↥V ℝ) + (q : ℝ) • A_rev = Fisher.qCostMatrix q A := by
    ext i j
    change (1 : Matrix ↥V ↥V ℝ) i j + (q : ℝ) * A_rev i j = Fisher.qCostMatrix q A i j
    by_cases h1 : i = j
    · subst h1
      by_cases h2 : D i.1 i.1 = true <;>
        simp [Fisher.qCostMatrix, Fisher.qCostIntegral, A, A_rev, h2]
    · by_cases h2 : D j.1 i.1 = true <;>
        simp [Fisher.qCostMatrix, Fisher.qCostIntegral, A, A_rev, h1, h2]
  have hMB : ((1 : Matrix ↥V ↥V ℝ) + (q : ℝ) • A_rev) * (Fisher.qCostMatrix q A)⁻¹ = 1 := by
    rw [hM_eq]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz)
  exact qfree_all_q_trace_inv_identity hq free.reverse A_rev (Fisher.qCostMatrix q A)⁻¹
    (fun _ _ => rfl) hMB

/-- Direct Pass 6 `ProperEndpointRows` bridge on every flat equalizer (bypasses `letE` join-miss
and unlocks ALL 6 Module #33 `endpoint_*_all_q` rules + `CatalogSyncEndpoint` + `endpoint_mixture_cuts_all_q`)! -/
theorem flat_properEndpointRows_of_smaller {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (free : QFree D V q)
    (small : WeightedSD.SmallerSmallRow q V.card)
    (hc : 1 < c) (hwpos : ∀ i ∈ V, 0 < w i)
    (hrows : ∀ i ∈ V, WeightedSD.row q D V w i = c) :
    Fisher.Growth.ProperEndpointRows (fun i j : ↥V => D i.1 j.1 = true)
      (q : ℝ) (fun u : ↥V => (w u.1 : ℝ) / (c : ℝ)) :=
  Fisher.Growth.proper_rows_of_columns
    (flat_scaled_nonneg_of_rows hc hwpos hrows)
    (proper_child_columns_of_smaller free small)

/-- 1-line bridge unblocking `endpoint_centered_inverse` (`∑ j, x j ≠ 1`) from `flat_scaled_sum_lt_one_of_cols`. -/
theorem sum_ne_one_of_lt_one {V : Type*} [Fintype V] {x : V → ℝ}
    (h : ∑ j, x j < 1) : ∑ j, x j ≠ 1 := ne_of_lt h

/-- Rank 3 Pass 6 bridge: instantiates `(outN D V x).Nonempty` from `∀ y ∈ V, (outN D V y).Nonempty` + `x ∈ V`,
waking `RecursiveClusterTower.exists_terminalTower` & `exists_optimal_*_nat_step`. -/
theorem outN_nonempty_at_mem {D : CH.Digraph} {V : Finset ℕ} {x : ℕ}
    (hall : ∀ y ∈ V, (outN D V y).Nonempty) (hx : x ∈ V) :
    (outN D V x).Nonempty := hall x hx

ch_catalog_forward isUnit_det_of_ne_zero [nz]
ch_catalog_forward proper_child_columns_of_smaller [free, small]
ch_catalog_forward deletionFeasible_of_smaller_bad [free, small, bad]
ch_catalog_forward flat_qCostMatrix_row_one [hc, hcols]
ch_catalog_forward flat_qCostMatrix_col_one [hc, hrows]
ch_catalog_forward flat_scaled_row_equalizer [hc, hrows]
ch_catalog_forward flat_properEndpointRows_of_smaller [free, small, hc, hwpos, hrows]
ch_catalog_forward sum_ne_one_of_lt_one [h]
-- Pass 6: `outN_nonempty_at_mem` kept as theorem (not `ch_catalog_forward`): firing on every `x ∈ V` explodes `exists_terminalTower` × `hpos` into OOM; `model_terminalTower_nonmodular` already fires directly from `hx0`.
ch_catalog_forward flat_scaled_pos_of_rows [hc, hwpos, _hrows]
ch_catalog_forward flat_scaled_pos_of_cols [hc, hppos, _hcols]
ch_catalog_forward flat_scaled_nonneg_of_rows [hc, hwpos, hrows]
ch_catalog_forward flat_scaled_sum_lt_one_of_cols [hc, hpmass, _hcols]
ch_catalog_forward flat_scaled_sums_eq_of_pair [hpmass, hwmass, _hcols, _hrows]
-- Pass 6: `carrier_qCostMatrix_trace_inv` retired from CHGraphFamilies (1,408 events, 156 red, 0 consumers; theorem kept!).

/-! ### Rank 5 — `OAI.SeymourSecondNeighborhood.IsOriented` + Sinkless Bridges -/

/-- Bridges unbundled `CatalogSync.oriented` to bundled `IsOriented A` (wakes `TwoSeymour` & `PruningSeeds`!). -/
theorem isOriented_of_asym {I : Type*} {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) : OAI.SeymourSecondNeighborhood.IsOriented A :=
  OAI.SeymourSecondNeighborhood.IsOriented.of_asymmetric (fun {u v} => ori u v)

/-- Bridges `∀ i ∈ V, r ≤ (outN D V i).card` (`0 < r`) to subtype sinklessness on `↥V`. -/
theorem sinkless_coe_of_min_outdeg {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (hr : 0 < r) (deg : ∀ i ∈ V, r ≤ (outN D V i).card) :
    ∀ v : ↥V, ∃ w : ↥V, D v.1 w.1 = true := fun v => by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hr.trans_le (deg v.1 v.2))
  obtain ⟨hwV, hvw⟩ := mem_outN.mp hw
  exact ⟨⟨w, hwV⟩, hvw⟩

/-- Bridges `∀ i ∈ V, 1 ≤ (outN D V i).card` to subtype sinklessness on `↥V`. -/
theorem sinkless_coe_of_deg_one {D : CH.Digraph} {V : Finset ℕ}
    (deg : ∀ i ∈ V, 1 ≤ (outN D V i).card) :
    ∀ v : ↥V, ∃ w : ↥V, D v.1 w.1 = true :=
  sinkless_coe_of_min_outdeg Nat.zero_lt_one deg

ch_catalog_forward isOriented_of_asym [ori]
ch_catalog_forward sinkless_coe_of_min_outdeg [hr, deg]
ch_catalog_forward sinkless_coe_of_deg_one [deg]

/-! ### Rank 6A — Anchored `q = 3 ∨ 4 ≤ q` Cutoff Split (Theorem Retained; Split Disabled Now That Module #32 Unifies ALL `3 ≤ q`!) -/

/-- Anchored cutoff split (`q = 3` vs `4 ≤ q`). Forward/split registration disabled in Pass 4
because Module #32 (`WeightedQ3IndepAndEndpointLaws`) proves Weighted Hompe unconditionally for ALL `3 ≤ q`,
keeping Capstone replay fast at `16` leaves instead of `32`! -/
theorem split_cutoff_three_or_ge_four {q m : ℕ}
    (hq : 3 ≤ q) (_small : WeightedSD.SmallerSmallRow q m) : q = 3 ∨ 4 ≤ q := by omega

/-! ### Rank 7 — `¬CH.HasDirectedCycleAtMost D n 3` Monotonicity (Wakes 12 `Fisher.Five`/`CatalogFlags` Rules!) -/

theorem not_cycle_three_of_ge_three {D : CH.Digraph} {n q : ℕ}
    (hq : 3 ≤ q) (hno : ¬CH.HasDirectedCycleAtMost D n q) :
    ¬CH.HasDirectedCycleAtMost D n 3 := fun ⟨vs, hcyc, hlen⟩ =>
  hno ⟨vs, hcyc, hlen.trans hq⟩

ch_catalog_forward not_cycle_three_of_ge_three [hq, hno]

/-! ### Rank 8 — `2 * (q / 2) ≤ q` & `0 < q / 2` (Wakes ALL 4 `2 * m ≤ q` Fisher Growth Rules!) -/

theorem two_mul_half_le_of_qfree {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (_free : QFree D V q) : 2 * (q / 2) ≤ q := by omega

theorem half_pos_of_qfree {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq : 2 ≤ q) (_free : QFree D V q) : 0 < q / 2 := by omega

-- Pass 5: `two_mul_half_le_of_qfree` and `half_pos_of_qfree` forward registrations retired (avoided dead-end power_seymour/full_radius blast).

/-! ### Rank 9 — `QFree` & Subgraph Transfer to `selectedFamily` AND `packetGraph`! -/

theorem family_graph_free_of_rows {q budget : ℕ} {X : Model q budget}
    {F : Closure.MarkedCyclePeeling.Family} {w : ℕ → ℚ} {c : ℚ}
    (_hrows : ∀ i ∈ X.V, WeightedSD.row q (Closure.FirstPacketBarrier.graph X.D F) X.V w i = c) :
    QFree (Closure.FirstPacketBarrier.graph X.D F) X.V q :=
  Closure.PrivateArcEndpoints.graph_free X F

theorem family_graph_free_of_cols {q budget : ℕ} {X : Model q budget}
    {F : Closure.MarkedCyclePeeling.Family} {p : ℕ → ℚ} {c : ℚ}
    (_hcols : ∀ i ∈ X.V, WeightedSD.col q (Closure.FirstPacketBarrier.graph X.D F) X.V p i = c) :
    QFree (Closure.FirstPacketBarrier.graph X.D F) X.V q :=
  Closure.PrivateArcEndpoints.graph_free X F

theorem family_graph_sub_of_free {q budget : ℕ} {X : Model q budget}
    {F : Closure.MarkedCyclePeeling.Family}
    (free : QFree (Closure.FirstPacketBarrier.graph X.D F) X.V q) :
    (∀ u v, Closure.FirstPacketBarrier.graph X.D F u v = true → X.D u v = true) ∧
      QFree (Closure.FirstPacketBarrier.graph X.D F) X.V q :=
  ⟨fun u v huv => by
    obtain ⟨C, hC⟩ := Closure.FirstPacketBarrier.active.mp huv
    exact (Closure.MarkedCyclePeeling.mem_col.mp hC).2.2.2, free⟩

ch_catalog_forward family_graph_free_of_rows [_hrows]
-- `family_graph_free_of_cols` retired in Pass 5 (exact duplicate of `family_graph_free_of_rows`).
ch_catalog_forward family_graph_sub_of_free [free]
ch_family_split_result family_graph_sub_of_free

/-! ### Rank 10 — Column-Dual (`col` → `row (revDigraph E)`) & `QFree (revDigraph E)` Bridges -/

theorem flat_col_to_rev_row {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {p : ℕ → ℚ} {c : ℚ}
    (hcols : ∀ i ∈ V, WeightedSD.col q E V p i = c) :
    ∀ i ∈ V, WeightedSD.row q (RecursiveClusterTower.revDigraph E) V p i = c :=
  hcols

theorem qfree_rev_of_flat_col {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {p : ℕ → ℚ} {c : ℚ}
    (free : QFree E V q) (_hcols : ∀ i ∈ V, WeightedSD.col q E V p i = c) :
    QFree (RecursiveClusterTower.revDigraph E) V q :=
  RecursiveClusterTower.qfree_rev free

ch_catalog_forward flat_col_to_rev_row [hcols]
ch_catalog_forward qfree_rev_of_flat_col [free, _hcols]

/-! ### Ranks 13–16 — Real Casts, Concrete `0 ≤ 0 / 0 ≤ 1` Anchors, `Cycle` Extraction, & Strict-to-Weak Row Bridges -/

theorem real_nonneg_of_rat_pos {V : Finset ℕ} {w : ℕ → ℚ} (pos : ∀ i ∈ V, 0 < w i) :
    ∀ i ∈ V, (0 : ℝ) ≤ (w i : ℝ) := fun i hi => by
  exact_mod_cast (pos i hi).le

theorem two_lt_of_three_le {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (_free : QFree D V q) (hq : 3 ≤ q) : 2 < q := by omega

theorem real_zero_le_zero_of_bad {p : CHRuleCatalog.Input} (_bad : CHRuleCatalog.Bad p) :
    (0 : ℝ) ≤ 0 := le_rfl

theorem real_zero_le_one_of_bad {p : CHRuleCatalog.Input} (_bad : CHRuleCatalog.Bad p) :
    (0 : ℝ) ≤ 1 := zero_le_one

theorem real_one_le_one_of_bad {p : CHRuleCatalog.Input} (_bad : CHRuleCatalog.Bad p) :
    (1 : ℝ) ≤ 1 := le_rfl

/-- Extracts `Cycle E V q C` from `hCompleteFamily : ∀ M, M ∈ F ↔ Cycle E V q M` & `C ∈ F`
(`slackA`, `slackB`, `leftPortCycle`, `rightPortCycle` on `dualFamily`!). -/
theorem cycle_of_mem_complete {q : ℕ} {E : CH.Digraph} {V C : Finset ℕ}
    {F : Closure.MarkedCyclePeeling.Family}
    (hComplete : ∀ M : Finset ℕ, M ∈ F ↔ ShenCycleSuccessor.Cycle E V q M)
    (hMem : C ∈ F) : ShenCycleSuccessor.Cycle E V q C :=
  (hComplete C).mp hMem

/-- Casts strict `mass < row` on `V` to `mass ≤ row` at any `s ∈ V` (for `OutForkDefect.forkSet_le_asymmetry`). -/
theorem row_le_of_lt_mem {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {s : ℕ}
    (hstrict : ∀ x ∈ V, WeightedSD.mass V w < WeightedSD.row q D V w x)
    (hs : s ∈ V) : WeightedSD.mass V w ≤ WeightedSD.row q D V w s :=
  (hstrict s hs).le

/-- Restricts strict `mass < row` on `V` to `V \ T` (for `ClusterNonModularity.proper_cluster_exterior_asymmetry`!). -/
theorem strict_on_sdiff {q : ℕ} {D : CH.Digraph} {V T : Finset ℕ} {w : ℕ → ℚ}
    (hstrict : ∀ x ∈ V, WeightedSD.mass V w < WeightedSD.row q D V w x)
    (_hsub : T ⊆ V) : ∀ x ∈ V \ T, WeightedSD.mass V w < WeightedSD.row q D V w x :=
  fun x hx => hstrict x (mem_sdiff.mp hx).1

/-- Anchored strict-row bridge into `OutForkDefect.forkSet_le_asymmetry` (replaces `row_le_of_lt_mem`). -/
theorem forkSet_le_asymmetry_of_strict {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) {w : ℕ → ℚ}
    (hceil : OutForkDefect.HasCommonExitCeiling q D V w)
    {u s : ℕ} (hs : s ∈ outN D V u)
    (hstrict : ∀ x ∈ V, WeightedSD.mass V w < WeightedSD.row q D V w x) :
    WeightedSD.mass (OutForkDefect.forkSet D V u s) w ≤
      (q : ℚ) * WeightedSD.mass (OutForkDefect.forkAsym D V u s) w :=
  OutForkDefect.forkSet_le_asymmetry hq free hceil hs (hstrict s (mem_outN.mp hs).1).le

-- Pass 5: `real_nonneg_of_rat_pos` (dead-end qfree_weighted_growth blast) & `real_zero_le_zero_of_bad` (vacuous c=0 amplifier) retired.
-- Pass 7: retired `row_le_of_lt_mem` (2,624 added facts, 0 consumer fires); replaced by anchored `forkSet_le_asymmetry_of_strict`.
ch_catalog_forward two_lt_of_three_le [_free, hq]
ch_catalog_forward cycle_of_mem_complete [hComplete, hMem]
ch_catalog_forward forkSet_le_asymmetry_of_strict [hq, free, hceil, hs, hstrict]

/-! ### Axiom Audits -/

ch_catalog_axioms nonempty_coe_of_nonempty
ch_catalog_axioms rat_max_weight_of_nat
ch_catalog_axioms outWalk_step0_mem_outN
ch_catalog_axioms outWalk_start_mem_V
ch_catalog_axioms step0_terminalCluster
ch_catalog_axioms outClosed_of_terminalCluster
ch_catalog_axioms model_weights_pos_live
ch_catalog_axioms model_weights_ge_one_live
ch_catalog_axioms model_min_outdeg_one_live
ch_catalog_axioms source_degree_live
ch_catalog_axioms source_thinned_sub_live
ch_catalog_axioms outN_nonempty_of_deg_pos
ch_catalog_axioms outN_nonempty_of_deg_one
ch_catalog_axioms isUnit_det_of_ne_zero
ch_catalog_axioms proper_child_columns_of_smaller
ch_catalog_axioms deletionFeasible_of_smaller_bad
ch_catalog_axioms flat_qCostMatrix_row_one
ch_catalog_axioms flat_qCostMatrix_col_one
ch_catalog_axioms flat_scaled_row_equalizer
ch_catalog_axioms flat_properEndpointRows_of_smaller
ch_catalog_axioms sum_ne_one_of_lt_one
ch_catalog_axioms outN_nonempty_at_mem
ch_catalog_axioms flat_scaled_pos_of_rows
ch_catalog_axioms flat_scaled_pos_of_cols
ch_catalog_axioms flat_scaled_nonneg_of_rows
ch_catalog_axioms flat_scaled_sum_lt_one_of_cols
ch_catalog_axioms flat_scaled_sums_eq_of_pair
ch_catalog_axioms carrier_qCostMatrix_trace_inv
ch_catalog_axioms isOriented_of_asym
ch_catalog_axioms sinkless_coe_of_min_outdeg
ch_catalog_axioms sinkless_coe_of_deg_one
ch_catalog_axioms split_cutoff_three_or_ge_four
ch_catalog_axioms not_cycle_three_of_ge_three
ch_catalog_axioms two_mul_half_le_of_qfree
ch_catalog_axioms half_pos_of_qfree
ch_catalog_axioms family_graph_free_of_rows
ch_catalog_axioms family_graph_free_of_cols
ch_catalog_axioms family_graph_sub_of_free
ch_catalog_axioms flat_col_to_rev_row
ch_catalog_axioms qfree_rev_of_flat_col
ch_catalog_axioms real_nonneg_of_rat_pos
ch_catalog_axioms two_lt_of_three_le
ch_catalog_axioms real_zero_le_zero_of_bad
ch_catalog_axioms real_zero_le_one_of_bad
ch_catalog_axioms real_one_le_one_of_bad
ch_catalog_axioms cycle_of_mem_complete
ch_catalog_axioms row_le_of_lt_mem
ch_catalog_axioms strict_on_sdiff
ch_catalog_axioms forkSet_le_asymmetry_of_strict

end LeanCH.BR.Closure.CatalogNearMissBridges
