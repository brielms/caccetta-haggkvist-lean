import checkpoints.shen_extension.TwinSelectorDual
import checkpoints.shen_extension.ThreePetalPressure
import checkpoints.shen_extension.OffsetOrbitSqueeze
import checkpoints.shen_extension.ThreePetalExteriorBalance
import checkpoints.shen_extension.SeriesBridgeAndLiveAfterTwo
import checkpoints.shen_extension.ThreePetalAsymmetry
import checkpoints.shen_extension.Factor3aPowerAndJensen
import checkpoints.shen_extension.Factor3aCorePack
import checkpoints.shen_extension.ThreePetalNativeMerge
import checkpoints.shen_extension.ThreePetalFromPackets
import checkpoints.shen_extension.UniversalNoModule
import checkpoints.shen_extension.Factor2aUnifiedNativeMerge
import checkpoints.shen_extension.PetalShiftedSqueeze
import checkpoints.shen_extension.PetalDualMixingAndEntryClosure
import checkpoints.shen_extension.AllOddQPetalAndOffsetOrbitClosure
import checkpoints.shen_extension.PetalLayerContraction
import checkpoints.shen_extension.CapstoneDivisibilityAndQ6IsoClosure
import checkpoints.shen_extension.CapstoneTradeAndQ3SatClosure
import checkpoints.shen_extension.KempermanShellBound
import checkpoints.shen_extension.IndependenceAndGirthCatalog
import checkpoints.shen_extension.CapstoneQ3AllIsoAndTradeClosure
import checkpoints.shen_extension.HompeAndKernelShellBridge
import checkpoints.shen_extension.HompeAllQIndependenceClosure
import checkpoints.shen_extension.FlatLawAndQ3ClosureExtension
import checkpoints.shen_extension.WeightedHompeAndLichiardopolClosure
import checkpoints.shen_extension.Strike11FlatAndQ3Closure
import checkpoints.shen_extension.WeightedSDExactAlgebraicLaws
import checkpoints.shen_extension.CatalogNearMissBridges
import checkpoints.shen_extension.WeightedQ3IndepAndEndpointLaws
import checkpoints.shen_extension.AllQEndpointAndQ3Lifts
import checkpoints.shen_extension.Factor3aLinearHeadCapAndQ3Records
import checkpoints.shen_extension.AllQIntervalSignLaw
import checkpoints.shen_extension.BalancedOffsetAndRatioClosure
import checkpoints.shen_extension.Factor3aExpansionAndBonusClosure
import checkpoints.shen_extension.ThreeBlockShiftAndExteriorCoverClosure
import checkpoints.shen_extension.Flag4RationalSOSClosure
import checkpoints.graph_classes_20261130.EntryAndSlackDefect
import checkpoints.shen_extension.DiscreteQAdicAndQ3TripleClosure
import checkpoints.shen_extension.Flag5RationalSOSClosure
import checkpoints.shen_extension.DualGateAndAllQM2Closure
import checkpoints.shen_extension.GraphRuzsaAllQPairCoverClosure
import checkpoints.shen_extension.BankRefinementReplay
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Capstone Super-Recursive Generic Rule Wiring — Pass 3 (`CHClosureCapstoneRules.lean`)

Exposes ALL generic carrier, model, subgraph, `QFree 3`, tight-regular (`k`-fold `minParents`),
`AtTriangle`, `UniversalNoModule` (`NativeMergePays` / short detour / one-sided module /
dominated-pair), Kemperman/Cayley shell, Lichiardopol `q = 3, 4`, Patrick Hompe all-`q`
independence (`∀ q ≥ 3 → α ≥ ⌊(q + 1)/2⌋ + 1`), exact-girth cycle + exterior independent vertex,
`ShenRootedKernel.Terminal` (`kernelHost`), `FlatLaw` / high-flat weighted-degree identities,
`Marked`-orbit, `Trade`-saturation, `IsoOrbit`, and `BalancedOffsetOrbit` laws from all 27 verified
CH-closure modules individually into `CHGraphFamilies` via `ch_catalog_forward`, plus complete
Factor 2a Capstone hooks across all 16 leaves.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.CHClosureCapstoneRules

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor BypassRepair BypassBankReplay
open JointShortcutReplay BankRefinementReplay Factor3aPowerAndJensen Factor3aCorePack
open Closure FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation UniversalNoModule
open CapstoneIsoOrbitBridge CapstoneIsoOrbitBridge.IsoOrbit
open CapstoneAllIsoSatAndEvenQClosure CapstoneEvenQAndQ4IsoClosure
open CapstoneDivisibilityAndQ6IsoClosure CapstoneTradeAndQ3SatClosure
open CapstoneQ3AllIsoAndTradeClosure KempermanShellBound
open IndependenceAndGirthCatalog HompeAndKernelShellBridge
open HompeAllQIndependenceClosure FlatLawAndQ3ClosureExtension

/-! ### 1. Universal `¬SmallRow`, `UniversalNoModule`, & Unit-Out-Pair Laws (ALL 16 Leaves) -/

/-- Generic bridge: every `ShortestCycleWeights.Model` violates `WeightedSD.SmallRow`. -/
theorem model_not_smallRow {q budget : ℕ} (X : ShortestCycleWeights.Model q budget) :
    ¬WeightedSD.SmallRow q X.D X.V := by
  intro hsr
  obtain ⟨i, hiV, hle⟩ := hsr (fun v => (X.weights v : ℚ)) (fun _ _ => Nat.cast_nonneg _) X.live
  exact (X.strict i hiV).not_ge hle

/-- Generic bridge: any positive normalized flat row allocation with `1 < c` violates `SmallRow`. -/
theorem flat_high_not_smallRow {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {x : ℕ → ℚ} {c : ℚ}
    (ne : V.Nonempty) (hpos : ∀ i ∈ V, 0 < x i) (hmass : WeightedSD.mass V x = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V x i = c) (hhigh : 1 < c) :
    ¬WeightedSD.SmallRow q E V := by
  intro hsr
  obtain ⟨i, hiV, hle⟩ := hsr x (fun j hj => (hpos j hj).le) ne
  rw [hrows i hiV, hmass] at hle
  exact hhigh.not_ge hle

/-- On every minimal `Model` with `SmallerSmallRow`, every proper subset `M ⊂ V` (`2 ≤ |M| < |V|`)
admits a `(V \ M)`-internal directed detour of length `2 ≤ L ≤ q` between two distinct vertices. -/
theorem model_every_subset_has_short_detour {q budget : ℕ}
    (X : ShortestCycleWeights.Model q budget) (small : WeightedSD.SmallerSmallRow q X.V.card)
    (hq : 2 ≤ q) :
    ∀ M ⊆ X.V, 2 ≤ M.card → M.card < X.V.card →
      ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ∃ u ∈ X.V \ M, ∃ v ∈ X.V \ M, ∃ l < q - 1,
        X.D x u = true ∧ Walk X.D (X.V \ M) u v l ∧ X.D v y = true :=
  fun _ hMsub hM2 hMlt =>
    exists_short_detour_between_subset hq (fun _ _ h => h) X.free small (model_not_smallRow X)
      hMsub hM2 hMlt

/-- On every minimal `Model` with `SmallerSmallRow`, no proper subset `M ⊂ V` (`2 ≤ |M| < |V|`)
can have uniform outgoing contacts into `V \ M` (strengthens two-sided `X.prime` to one-sided!). -/
theorem model_no_out_uniform_subset {q budget : ℕ}
    (X : ShortestCycleWeights.Model q budget) (small : WeightedSD.SmallerSmallRow q X.V.card)
    (hq : 2 ≤ q) :
    ∀ M ⊆ X.V, 2 ≤ M.card → M.card < X.V.card →
      ¬(∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ X.V \ M, X.D x u = X.D y u) :=
  fun _ hMsub hM2 hMlt huni =>
    no_out_uniform_subset hq (fun _ _ h => h) X.free small (model_not_smallRow X)
      hMsub hM2 hMlt huni

/-- On every minimal `Model` with `SmallerSmallRow`, no proper subset `M ⊂ V` (`2 ≤ |M| < |V|`)
can have uniform incoming contacts from `V \ M`. -/
theorem model_no_in_uniform_subset {q budget : ℕ}
    (X : ShortestCycleWeights.Model q budget) (small : WeightedSD.SmallerSmallRow q X.V.card)
    (hq : 2 ≤ q) :
    ∀ M ⊆ X.V, 2 ≤ M.card → M.card < X.V.card →
      ¬(∀ x ∈ M, ∀ y ∈ M, ∀ v ∈ X.V \ M, X.D v x = X.D v y) :=
  fun _ hMsub hM2 hMlt huni =>
    no_in_uniform_subset hq (fun _ _ h => h) X.free small (model_not_smallRow X)
      hMsub hM2 hMlt huni

/-- On every minimal `Model` with `SmallerSmallRow`, no distinct pair `x ≠ y ∈ V` (`3 ≤ |V|`)
can satisfy two-sided exterior domination (`N^+_{V\{x,y}}(x) ⊆ N^+(y)` and `N^-_{V\{x,y}}(x) ⊆ N^-(y)`). -/
theorem model_no_W_dominated_pair {q budget : ℕ}
    (X : ShortestCycleWeights.Model q budget) (small : WeightedSD.SmallerSmallRow q X.V.card)
    (hq : 2 ≤ q) :
    3 ≤ X.V.card → ∀ x ∈ X.V, ∀ y ∈ X.V, x ≠ y →
      ¬((∀ u ∈ X.V \ {x, y}, X.D x u = true → X.D y u = true) ∧
        (∀ v ∈ X.V \ {x, y}, X.D v x = true → X.D v y = true)) :=
  fun hV3 _ hxV _ hyV hxy hdom =>
    no_W_dominated_pair hq (fun _ _ h => h) X.free small (model_not_smallRow X)
      hxV hyV hxy hV3 hdom.1 hdom.2

/-- Generic subgraph short-detour law: applies to ANY `E ⊆ D` with `¬SmallRow q E V`
(including `FirstPacketBarrier.graph dualSource.D dualFamily`!). -/
theorem subgraph_every_subset_has_short_detour {q : ℕ} {D E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q E V) :
    ∀ M ⊆ V, 2 ≤ M.card → M.card < V.card →
      ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ∃ u ∈ V \ M, ∃ v ∈ V \ M, ∃ l < q - 1,
        E x u = true ∧ Walk E (V \ M) u v l ∧ E v y = true :=
  fun _ hMsub hM2 hMlt =>
    exists_short_detour_between_subset hq hsub freeD small bad hMsub hM2 hMlt

/-- Generic subgraph right-module elimination (`E ⊆ D`, `¬SmallRow q E V`). -/
theorem subgraph_no_out_uniform_subset {q : ℕ} {D E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q E V) :
    ∀ M ⊆ V, 2 ≤ M.card → M.card < V.card →
      ¬(∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ V \ M, E x u = E y u) :=
  fun _ hMsub hM2 hMlt huni =>
    no_out_uniform_subset hq hsub freeD small bad hMsub hM2 hMlt huni

/-- Generic subgraph left-module elimination (`E ⊆ D`, `¬SmallRow q E V`). -/
theorem subgraph_no_in_uniform_subset {q : ℕ} {D E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q E V) :
    ∀ M ⊆ V, 2 ≤ M.card → M.card < V.card →
      ¬(∀ x ∈ M, ∀ y ∈ M, ∀ v ∈ V \ M, E v x = E v y) :=
  fun _ hMsub hM2 hMlt huni =>
    no_in_uniform_subset hq hsub freeD small bad hMsub hM2 hMlt huni

/-- Generic subgraph two-sided exterior domination elimination (`E ⊆ D`, `¬SmallRow q E V`). -/
theorem subgraph_no_W_dominated_pair {q : ℕ} {D E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q E V) :
    3 ≤ V.card → ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
      ¬((∀ u ∈ V \ {x, y}, E x u = true → E y u = true) ∧
        (∀ v ∈ V \ {x, y}, E v x = true → E v y = true)) :=
  fun hV3 _ hxV _ hyV hxy hdom =>
    no_W_dominated_pair hq hsub freeD small bad hxV hyV hxy hV3 hdom.1 hdom.2

/-- Universal disjoint unit-out-pair obstruction (Module #21): no host violating `SmallRow q D V`
can contain `d ≥ q` disjoint pairs `(a t, b t)` where each `a t` has out-neighborhood `⊆ {b t}`. -/
theorem carrier_no_disjoint_unit_out_pairs {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 1 ≤ q) (bad : ¬WeightedSD.SmallRow q D V) :
    ∀ d, q ≤ d → ∀ a b : ℕ → ℕ,
      (∀ t < d, a t ∈ V) → (∀ t < d, b t ∈ V) →
      (∀ s < d, ∀ t < d, a s = a t → s = t) →
      (∀ s < d, ∀ t < d, b s = b t → s = t) →
      (∀ s < d, ∀ t < d, a s ≠ b t) →
      ¬(∀ t < d, ∀ u ∈ V, D (a t) u = true → u = b t) :=
  fun _ hd _ _ haV hbV haI hbI hab hout =>
    bad (smallRow_of_disjoint_unit_out_pairs hq hd haV hbV haI hbI hab hout)

ch_catalog_forward model_not_smallRow [X]
ch_catalog_forward flat_high_not_smallRow [ne, hpos, hmass, hrows, hhigh]
ch_catalog_forward model_every_subset_has_short_detour [X, small, hq]
ch_catalog_forward model_no_out_uniform_subset [X, small, hq]
ch_catalog_forward model_no_in_uniform_subset [X, small, hq]
ch_catalog_forward model_no_W_dominated_pair [X, small, hq]
ch_catalog_forward subgraph_every_subset_has_short_detour [hq, hsub, freeD, small, bad]
ch_catalog_forward subgraph_no_out_uniform_subset [hq, hsub, freeD, small, bad]
ch_catalog_forward subgraph_no_in_uniform_subset [hq, hsub, freeD, small, bad]
ch_catalog_forward subgraph_no_W_dominated_pair [hq, hsub, freeD, small, bad]
ch_catalog_forward carrier_no_disjoint_unit_out_pairs [hq, bad]

/-! ### 1b. Carrier Range-Cover, Hompe Cycle-Exterior, & Flat Weighted-Degree Bridges -/

/-- Bridges `Bad p` to `(range p.n).card ≤ cutoff p * p.s` so every carrier Hompe/Lichiardopol/girth
rule fires automatically on `original` (`Finset.range original.n`)! -/
theorem bad_range_cover {p : CHRuleCatalog.Input} (bad : CHRuleCatalog.Bad p) :
    (range p.n).card ≤ CHRuleCatalog.cutoff p * p.s := by
  rw [card_range]
  exact (CHRuleCatalog.input_bounds p bad).2.2

/-- Bridges `n ≤ q * r` to `(range n).card ≤ q * r` on any `QFree D (range n) q` carrier
so every carrier Hompe/Lichiardopol/girth rule fires automatically on `(D, Finset.range n)`! -/
theorem range_card_cover {D : CH.Digraph} {n q r : ℕ}
    (_free : QFree D (range n) q) (hcover : n ≤ q * r) :
    (range n).card ≤ q * r := by
  rw [card_range]
  exact hcover

/-- Feeds any unpacked Hompe independent set `I` (`(q + 1) / 2 + 1 ≤ I.card`) directly into EVERY
shortest `(q + 1)`-cycle `Cycle D V q C` on the same carrier to produce an exterior vertex `x ∈ I ∩ (V \ C)`. -/
theorem cycle_exterior_of_indep {D : CH.Digraph} {V C I : Finset ℕ} {q : ℕ}
    (hC : Cycle D V q C) (hIV : I ⊆ V) (hind : ∀ x ∈ I, ∀ y ∈ I, D x y = false)
    (hbig : (q + 1) / 2 + 1 ≤ I.card) :
    ∃ x ∈ I, x ∈ V \ C ∧ ∀ y ∈ I, D x y = false ∧ D y x = false :=
  cycle_exists_exterior_indep_vertex hC hIV hind hbig

/-- **Universal Weighted-Degree Identities & Strictly Positive Out/In-Degree Floors on EVERY
Constant-Row / Constant-Column Allocation with `1 < c` (ALL 16 Leaves on `selectedFamily` & `dualFamily`!):**
matches `hDualXPos`, `hDualPPos`, `hDualXMass`, `hDualPMass`, `hDualRows`, `hDualColumns`, `hDualHigh`
directly without bundling `w` and `p`! -/
theorem flat_high_weighted_degree_identities {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w p : ℕ → ℚ} {c : ℚ}
    (hq : 1 ≤ q) (free : QFree E V q) (hV : V.Nonempty)
    (hwpos : ∀ i ∈ V, 0 < w i) (hppos : ∀ i ∈ V, 0 < p i)
    (hwm : WeightedSD.mass V w = 1) (hpm : WeightedSD.mass V p = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V w i = c)
    (hcols : ∀ i ∈ V, WeightedSD.col q E V p i = c)
    (hhigh : 1 < c) :
    (q : ℚ) * (∑ j ∈ V, ((inN E V j).card : ℚ) * w j) = (V.card : ℚ) * c - 1 ∧
    (q : ℚ) * (∑ i ∈ V, ((outN E V i).card : ℚ) * p i) = (V.card : ℚ) * c - 1 ∧
    2 ≤ V.card ∧
    (∀ i ∈ V, 1 ≤ (outN E V i).card) ∧
    (∀ i ∈ V, 1 ≤ (inN E V i).card) := by
  have hsum_rows : (q : ℚ) * (∑ j ∈ V, ((inN E V j).card : ℚ) * w j) = (V.card : ℚ) * c - 1 := by
    have h1 : ∑ i ∈ V, WeightedSD.row q E V w i = (V.card : ℚ) * c := by
      rw [sum_congr rfl fun i hi => hrows i hi, sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ V, WeightedSD.row q E V w i =
        WeightedSD.mass V w + (q : ℚ) * ∑ j ∈ V, ((inN E V j).card : ℚ) * w j := by
      simp only [WeightedSD.row, WeightedSD.outW, sum_add_distrib, ← mul_sum]
      congr 1; congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    rw [h2, hwm] at h1
    linarith
  have hsum_cols : (q : ℚ) * (∑ i ∈ V, ((outN E V i).card : ℚ) * p i) = (V.card : ℚ) * c - 1 := by
    have h1 : ∑ j ∈ V, WeightedSD.col q E V p j = (V.card : ℚ) * c := by
      rw [sum_congr rfl fun j hj => hcols j hj, sum_const, nsmul_eq_mul]
    have h2 : ∑ j ∈ V, WeightedSD.col q E V p j =
        WeightedSD.mass V p + (q : ℚ) * ∑ i ∈ V, ((outN E V i).card : ℚ) * p i := by
      simp only [WeightedSD.col, WeightedSD.inW, sum_add_distrib, ← mul_sum]
      congr 1; congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    rw [h2, hpm] at h1
    linarith
  have hout : ∀ i ∈ V, 1 ≤ (outN E V i).card := by
    intro i hiV
    by_contra h0
    have hout0 : outN E V i = ∅ := card_eq_zero.mp (by omega)
    have hzw : WeightedSD.outW E V w i = 0 := by
      unfold WeightedSD.outW
      refine sum_eq_zero fun v hv => ?_
      have hf : E i v = false := by
        cases h : E i v
        · rfl
        · have hm : v ∈ outN E V i := mem_outN.mpr ⟨hv, h⟩
          rw [hout0] at hm
          exact (notMem_empty v hm).elim
      simp [hf]
    have hr := hrows i hiV
    unfold WeightedSD.row at hr
    rw [hzw, mul_zero, add_zero] at hr
    have hwi_le : w i ≤ WeightedSD.mass V w :=
      single_le_sum (fun k hk => (hwpos k hk).le) hiV
    rw [hwm] at hwi_le
    linarith
  have hin : ∀ i ∈ V, 1 ≤ (inN E V i).card := by
    intro i hiV
    by_contra h0
    have hin0 : inN E V i = ∅ := card_eq_zero.mp (by omega)
    have hzp : WeightedSD.inW E V p i = 0 := by
      unfold WeightedSD.inW
      refine sum_eq_zero fun v hv => ?_
      have hf : E v i = false := by
        cases h : E v i
        · rfl
        · have hm : v ∈ inN E V i := mem_inN.mpr ⟨hv, h⟩
          rw [hin0] at hm
          exact (notMem_empty v hm).elim
      simp [hf]
    have hc := hcols i hiV
    unfold WeightedSD.col at hc
    rw [hzp, mul_zero, add_zero] at hc
    have hpi_le : p i ≤ WeightedSD.mass V p :=
      single_le_sum (fun k hk => (hppos k hk).le) hiV
    rw [hpm] at hpi_le
    linarith
  have hV2 : 2 ≤ V.card := by
    obtain ⟨u, huV⟩ := hV
    obtain ⟨v, hv⟩ := card_pos.mp (hout u huV)
    obtain ⟨hvV, huv⟩ := mem_outN.mp hv
    have hne : u ≠ v := fun heq => loopfree free hq huV (heq ▸ huv)
    have hc := card_le_card (insert_subset huV (singleton_subset_iff.mpr hvV))
    rw [card_insert_of_notMem (by simp [hne]), card_singleton] at hc
    exact hc
  exact ⟨hsum_rows, hsum_cols, hV2, hout, hin⟩

/-- Direct unbundled out-degree floor (`∀ i ∈ V, 1 ≤ (outN E V i).card`) on high flat rows. -/
theorem flat_high_min_out_degree {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} (hwpos : ∀ i ∈ V, 0 < w i) (hwm : WeightedSD.mass V w = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V w i = c) (hhigh : 1 < c) :
    ∀ i ∈ V, 1 ≤ (outN E V i).card := by
  intro i hiV
  by_contra h0
  have hout0 : outN E V i = ∅ := card_eq_zero.mp (by omega)
  have hzw : WeightedSD.outW E V w i = 0 := by
    unfold WeightedSD.outW
    refine sum_eq_zero fun v hv => ?_
    have hf : E i v = false := by
      cases h : E i v
      · rfl
      · have hm : v ∈ outN E V i := mem_outN.mpr ⟨hv, h⟩
        rw [hout0] at hm
        exact (notMem_empty v hm).elim
    simp [hf]
  have hr := hrows i hiV
  unfold WeightedSD.row at hr
  rw [hzw, mul_zero, add_zero] at hr
  have hwi_le : w i ≤ WeightedSD.mass V w := single_le_sum (fun k hk => (hwpos k hk).le) hiV
  rw [hwm] at hwi_le
  linarith

/-- Direct unbundled in-degree floor (`∀ i ∈ V, 1 ≤ (inN E V i).card`) on high flat columns. -/
theorem flat_high_min_in_degree {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {p : ℕ → ℚ} {c : ℚ} (hppos : ∀ i ∈ V, 0 < p i) (hpm : WeightedSD.mass V p = 1)
    (hcols : ∀ i ∈ V, WeightedSD.col q E V p i = c) (hhigh : 1 < c) :
    ∀ i ∈ V, 1 ≤ (inN E V i).card := by
  intro i hiV
  by_contra h0
  have hin0 : inN E V i = ∅ := card_eq_zero.mp (by omega)
  have hzp : WeightedSD.inW E V p i = 0 := by
    unfold WeightedSD.inW
    refine sum_eq_zero fun v hv => ?_
    have hf : E v i = false := by
      cases h : E v i
      · rfl
      · have hm : v ∈ inN E V i := mem_inN.mpr ⟨hv, h⟩
        rw [hin0] at hm
        exact (notMem_empty v hm).elim
    simp [hf]
  have hc := hcols i hiV
  unfold WeightedSD.col at hc
  rw [hzp, mul_zero, add_zero] at hc
  have hpi_le : p i ≤ WeightedSD.mass V p := single_le_sum (fun k hk => (hppos k hk).le) hiV
  rw [hpm] at hpi_le
  linarith

ch_catalog_forward bad_range_cover [bad]
ch_catalog_forward range_card_cover [_free, hcover]
ch_catalog_forward cycle_exterior_of_indep [hC, hIV, hind, hbig]
ch_catalog_forward flat_high_weighted_degree_identities [hq, free, hV, hwpos, hppos, hwm, hpm, hrows, hcols, hhigh]
ch_catalog_forward flat_high_min_out_degree [hwpos, hwm, hrows, hhigh]
ch_catalog_forward flat_high_min_in_degree [hppos, hpm, hcols, hhigh]
ch_catalog_forward flat_unit_card_mod_q [hmass, hrows]
ch_catalog_forward flat_unit_weighted_degree_identities [hpos, hwm, hpm, hrows, hcols]
ch_catalog_forward diam_addable_induced_q_path_and_card_gt_q_plus_one [hq, free, hdiam, hunsat, hmindeg]
ch_catalog_forward q2_diam_addable_card_ge_six [free, hdiam, hunsat]
ch_catalog_forward exact_parent_card_mod_and_ge_two_q_plus_one [hq, small, step, least, inv, charge, ab, bb, ed, off, threshold]

/-! ### 2. Universal `QFree 3` Shortest-Cycle Non-Adjacent Diagonal Savings (ALL 16 Leaves) -/

/-- On EVERY `3`-free carrier `(D, V)`, every nonempty subset `A ⊆ V` with internal min-indegree ≥ 1
saves at least `4` ordered off-diagonal pairs (`2 * ∑_{u ∈ A} d^-_A(u) + 4 ≤ |A|(|A| - 1)`). -/
theorem carrier_shortest_cycle_nonadj_savings {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V 3) :
    ∀ A ⊆ V, A.Nonempty → (∀ u ∈ A, 1 ≤ (inN D A u).card) →
      2 * (∑ u ∈ A, (inN D A u).card) + 4 ≤ A.card * (A.card - 1) :=
  fun _ hAV hne hmin => shortest_cycle_nonadj_savings (free.mono_set hAV) hne hmin

-- Pass 5: `carrier_shortest_cycle_nonadj_savings` retired (superseded by Module #33 all-`3 ≤ q` `carrier_shortest_cycle_nonadj_savings_all_q`).

/-! ### 3. Generic Tight Regular Carrier (`V.card = q * (s - 1) + 2`) Super-Recursive Chain -/

/-- Bridge rule: exposes `X.V.card = q * (s - 1) + 2` from `SelectedParentOrder` + `SharedParent`
so EVERY generic tight-regular carrier rule below chains automatically! -/
theorem selected_shared_order_eq {q s : ℕ} {X : ShenMinimumOrder.Source q s} {m : Cell}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent) :
    X.V.card = q * (s - 1) + 2 :=
  certificate.shared.mp common

/-- Generic all-`q` `k`-fold cover on any tight `s`-out-regular carrier with lower `NoHost`. -/
theorem carrier_k_fold_cover {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ S ⊆ V, 2 ≤ S.card → S.card < V.card →
      ∃ w ∈ V, (S.card - 2) / q + 2 ≤ (outN D S w).card :=
  fun _ hSV h2 hlt => k_fold_cover hq hs free reg order (fun t _ hts => lower t hts) hSV h2 hlt

/-- Generic all-`q` greedy `minParents` parent cover. -/
theorem carrier_greedy_parent_cover {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ S ⊆ V, S.card < V.card →
      ∃ P ⊆ V, P.card ≤ minParents q S.card ∧ ∀ a ∈ S, ∃ w ∈ P, D w a = true :=
  fun _ hSV hlt => greedy_parent_cover hq hs free reg order (fun t _ hts => lower t hts) hSV hlt

/-- Generic all-`q` `d`-step common ancestor whenever `(minParents q)^[d] |S| ≤ 1`. -/
theorem carrier_multi_step_ancestor {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ d, ∀ S ⊆ V, S.card < V.card → (minParents q)^[d] S.card ≤ 1 →
      ∃ w ∈ V, ∀ a ∈ S, Walk D V w a d :=
  fun d _ hSV hlt hsmall =>
    multi_step_ancestor hq hs free reg order (fun t _ hts => lower t hts) d hSV hlt hsmall

/-- Generic all-`q` `k`-fold per-vertex in-degree lower bound. -/
theorem carrier_indegree_k_fold_lower {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ u ∈ V, 1 < (minParents q)^[q - 1] (inN D V u).card :=
  fun _ huV => indegree_k_fold_lower hq hs free reg order (fun t _ hts => lower t hts) huV

/-- Generic all-`q` `k`-fold degree lower bound (`1 < (minParents q)^[q - 1] s`). -/
theorem carrier_degree_k_fold_lower {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    1 < (minParents q)^[q - 1] s :=
  degree_k_fold_lower hq hs free reg order (fun t _ hts => lower t hts)

/-- Generic all-`q` `k`-fold power-domination upgrade. -/
theorem carrier_power_domination_k_fold {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ t, 0 < t → t < V.card → (minParents q)^[q / 2] t ≤ 1 →
      (t + 2) * 2 ^ (t - 1) ≤ q * (s - 1) + 3 :=
  fun _ ht0 htl htc =>
    power_domination_k_fold hq hs free reg order (fun t' _ hts => lower t' hts) ht0 htl htc

/-- Generic all-`q` common-in-head compression cap. -/
theorem carrier_common_in_head_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ p ∈ V, ∀ w ∈ V,
      1 < (minParents q)^[q - 2]
        (1 + minParents q ((inN D V p).card - (outN D (inN D V p) w).card)) :=
  fun _ pv _ wv =>
    common_in_head_cap hq hs free reg order (fun t _ hts => lower t hts) pv wv

/-- Generic all-`q` generalized `k`-fold near-parent packing (`pack D T P`). -/
theorem carrier_k_fold_near_parents {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hq : 2 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ k, 1 ≤ k → k < s → ∀ T P : Finset ℕ,
      T ⊆ V → P ⊆ V → s - k ≤ P.card → q * (k - 1) + 3 ≤ T.card →
      (∀ a ∈ T, ∀ b ∈ P, D a b = true) →
      k + 1 ≤ (nearParents D V T ((q - 1) * (k - 1))).card :=
  fun _ hk1 hks _ _ tv pv hP hT core =>
    k_fold_near_parents hq hs hk1 hks free reg order (fun t _ hts => lower t hts) tv pv hP hT core

/-- Unbundled `q = 3` degree floor (`AtTriangle q (11 ≤ s)` — auto-unpacks via `at_triangle`!). -/
theorem carrier_q3_gt_ten_at_triangle {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AtTriangle q (11 ≤ s) :=
  ⟨fun hq3 => by
    subst hq3
    exact shared_parent_q3_gt_ten hs free reg order (fun t _ hts => lower t hts)⟩

/-- Unbundled `q = 4` degree floor (`q = 4 → 17 ≤ s`). -/
theorem carrier_q4_gt_sixteen {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 4 → 17 ≤ s := by
  intro hq4; subst hq4
  exact shared_parent_q4_gt_sixteen hs free reg order (fun t _ hts => lower t hts)

/-- Unbundled `q = 5` degree floor (`q = 5 → 67 ≤ s`). -/
theorem carrier_q5_gt_66 {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 5 → 67 ≤ s := by
  intro hq5; subst hq5
  exact shared_parent_q5_gt_66 hs free reg order (fun t _ hts => lower t hts)

/-- Unbundled `q = 6` degree floor (`q = 6 → 4491 ≤ s`). -/
theorem carrier_q6_gt_4490 {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 6 → 4491 ≤ s := by
  intro hq6; subst hq6
  exact shared_parent_q6_gt_4490 hs free reg order (fun t _ hts => lower t hts)

/-- Unbundled `q = 3` in-head cap (`AtTriangle`). -/
theorem carrier_q3_in_head_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AtTriangle q (∀ p ∈ V, ∀ w ∈ V, (outN D (inN D V p) w).card + 3 ≤ (inN D V p).card) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ pv _ wv => q3_in_head_cap hs free reg order (fun t _ hts => lower t hts) pv wv⟩

/-- Unbundled `q = 4` in-head cap (`+ 8`). -/
theorem carrier_q4_in_head_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 4 → ∀ p ∈ V, ∀ w ∈ V, (outN D (inN D V p) w).card + 8 ≤ (inN D V p).card := by
  intro hq4; subst hq4
  exact fun _ pv _ wv => q4_in_head_cap hs free reg order (fun t _ hts => lower t hts) pv wv

/-- Unbundled `q = 3` generalized `k`-fold biclique cap (`AtTriangle`). -/
theorem carrier_q3_biclique_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AtTriangle q (∀ k, 1 ≤ k → k < s → ∀ T P : Finset ℕ,
      T ⊆ V → P ⊆ V → s - k ≤ P.card → 3 * (k - 1) + 3 ≤ T.card →
      (∀ a ∈ T, ∀ b ∈ P, D a b = true) →
      3 * T.card + 2 * P.card + 3 * k + 7 ≤ 6 * s) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ hk1 hks _ _ tv pv hP hT core =>
      k_fold_q3_biclique_cap hs hk1 hks free reg order (fun t _ hts => lower t hts) tv pv hP hT core⟩

/-- Unbundled `q = 3` sharp `O`-head cap from `PairCover` alone (`AtTriangle`). -/
theorem carrier_q3_in_O_head_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (none : NoHost q (s - 1)) :
    AtTriangle q (∀ p ∈ V, ∀ x ∈ outN D V p, (inN D (outN D V p) x).card + 4 ≤ (inN D V x).card) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ pv _ hxO => q3_in_O_head_cap hs free reg order none pv hxO⟩

/-- Unbundled `q = 3` sharp `H, I, M` joint cap from `PairCover` alone (`AtTriangle`). -/
theorem carrier_q3_him_cap {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (none : NoHost q (s - 1)) :
    AtTriangle q (∀ p ∈ V, ∀ w ∈ V,
      2 * (outN D (inN D V p) w).card + (inN D (inN D V p) w).card + 4 ≤ 2 * (inN D V p).card) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ pv _ wv => q3_him_cap hs free reg order none pv wv⟩

ch_catalog_forward selected_shared_order_eq [certificate, common]
ch_catalog_forward carrier_k_fold_cover [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_greedy_parent_cover [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_multi_step_ancestor [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_indegree_k_fold_lower [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_degree_k_fold_lower [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_power_domination_k_fold [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_common_in_head_cap [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_k_fold_near_parents [free, reg, order, hq, hs, lower]
ch_catalog_forward carrier_q3_gt_ten_at_triangle [free, reg, order, hs, lower]
ch_catalog_forward carrier_q4_gt_sixteen [free, reg, order, hs, lower]
ch_catalog_forward carrier_q5_gt_66 [free, reg, order, hs, lower]
ch_catalog_forward carrier_q6_gt_4490 [free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_in_head_cap [free, reg, order, hs, lower]
ch_catalog_forward carrier_q4_in_head_cap [free, reg, order, hs, lower]
-- Pass 5: `carrier_q3_{biclique_cap,in_O_head_cap,him_cap}` retired (superseded by Module #33 zero-split all-`3 ≤ q` versions!).

/-! ### 4. Universal Factor 2a (`Marked` / `Trade` / `IsoOrbit`) Forward Rules & Capstone Hooks -/

/-- Unconditional `3 ≤ Function.minimalPeriod go a.val` on EVERY periodic orbit of `go`
with `join` and `Marked` steps (MIXED `Iso` AND `Trade`, ALL `q ≥ 2`, ALL `m ≥ 1`!). -/
theorem marked_orbit_period_ge_three {F : MarkedCyclePeeling.Family} {E : CH.Digraph}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (hMark : ∀ s, Marked E (PairedFamilyLoop.previous s) (PairedFamilyLoop.current s)
      (PairedFamilyLoop.current (go s))) :
    ∀ a : Function.periodicPts go, 3 ≤ Function.minimalPeriod go a.val :=
  fun a => marked_minimalPeriod_ge_three go join hMark a

/-- Direct `hRepairMark`-aligned `3 ≤ Function.minimalPeriod go a.val` forward rule
(matches Capstone's exact unrolled `hRepairMark` signature across all 16 leaves!). -/
theorem repair_mark_orbit_period_ge_three {q : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ} {x : ℕ → ℚ}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (send : ∀ a : PairedFamilyLoop.State F,
      ↥(PairedFamilyLoop.previous a) ≃ ↥(PairedFamilyLoop.previous (go a)))
    (hRepairMark : ∀ a : PairedFamilyLoop.State F,
      PairedFamilyLoop.previous (go a) = PairedFamilyLoop.current a ∧
        ∃ b, ∃ r : ↥(PairedFamilyLoop.previous a), E b ↑r = false ∧ E b ↑(send a r) = true ∧
          FullFamilySchedule.Mark q E V x a (go a) (send a) b ↑(send a r) ↑r) :
    ∀ a : Function.periodicPts go, 3 ≤ Function.minimalPeriod go a.val :=
  fun a => marked_minimalPeriod_ge_three go (fun s => (hRepairMark s).1)
    (fun s => FlatExchangeTriangle.marked_of_mark (hRepairMark s)) a

-- Pass 5: `repair_mark_orbit_period_ge_three` forward registration retired (0 adds; `hFlatMarkedPeriod3` already in Capstone).

/-- Unconditional `BRsub.Sat q E X.V ∧ E = X.D` on EVERY `m = 1` (`singleton_trade`)
periodic orbit of `repairGo` (ALL `q ≥ 2`, ALL `P ≥ 3`!). -/
theorem flat_singleton_trade_saturated {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (a : Function.periodicPts go)
    (hOneA : (RawRepairAlternative.gone a.val).card = 1)
    (hOneB : (RawRepairAlternative.gone (go a.val)).card = 1) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v :=
  capstone_singleton_trade_saturated X hq go join sat hCycle hMark a hOneA hOneB

/-- Unconditional `BRsub.Sat q E X.V ∧ ∀ u v ∈ X.V, E u v = X.D u v` on EVERY all-`Iso`
periodic orbit of `repairGo` (ALL `q ≥ 2`, ALL `P ≥ 3` including even `P`!). -/
theorem flat_all_iso_saturated {q n m : ℕ} {F : MarkedCyclePeeling.Family}
    (X : ShortestCycleWeights.Model q n)
    (hq : 2 ≤ q) (free : QFree (FirstPacketBarrier.graph X.D F) X.V q)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hStep : ∀ t,
      let E := FirstPacketBarrier.graph X.D F
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E X.V (B \ C) (A \ B))) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  obtain ⟨_, _, O⟩ := isoOrbit_of_capstone hq free go join a hCycle hConst hLarge hStep
  exact capstone_all_iso_saturated X go join sat a O

/-- Kills EVERY `q = 4` all-`Iso` periodic orbit of `repairGo` directly in Capstone. -/
theorem flat_all_iso_q4_false {q m : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ} {x : ℕ → ℚ} {c : ℚ}
    (hq4 : q = 4) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (hV : V.Nonempty) (hpos : ∀ i ∈ V, 0 < x i) (hmass : WeightedSD.mass V x = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V x i = c) (hhigh : 1 < c)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) : False := by
  subst hq4
  exact flat_high_not_smallRow hV hpos hmass hrows hhigh
    (capstone_q4_all_iso_smallRow free small go join a hCycle hConst hLarge hStep)

/-- Kills EVERY `q = 6` all-`Iso` periodic orbit of `repairGo` directly in Capstone. -/
theorem flat_all_iso_q6_false {q m : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ} {x : ℕ → ℚ} {c : ℚ}
    (hq6 : q = 6) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (hV : V.Nonempty) (hpos : ∀ i ∈ V, 0 < x i) (hmass : WeightedSD.mass V x = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V x i = c) (hhigh : 1 < c)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) : False := by
  subst hq6
  exact flat_high_not_smallRow hV hpos hmass hrows hhigh
    (capstone_q6_all_iso_smallRow free small go join a hCycle hConst hLarge hStep)

/-- Kills EVERY even-`q` all-`Iso` periodic orbit with `3 * m < 2 * q + 2 ∨ m = q` in Capstone. -/
theorem flat_all_iso_even_q_large_k_or_k1_false {q m : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ} {x : ℕ → ℚ} {c : ℚ}
    (hq : 2 ≤ q) (heven : Even q) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (hV : V.Nonempty) (hpos : ∀ i ∈ V, 0 < x i) (hmass : WeightedSD.mass V x = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V x i = c) (hhigh : 1 < c)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m) (hCase : 3 * m < 2 * q + 2 ∨ m = q)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) : False :=
  flat_high_not_smallRow hV hpos hmass hrows hhigh
    (capstone_even_q_large_k_or_k1_smallRow hq heven free small go join a hCycle hConst hLarge hCase hStep)

/-- Kills EVERY even-`q` all-`Iso` periodic orbit with step-2 disjoint blocks and no divisor of `m`
in `[q + 1 - m, m)` (including EVERY prime `m` with `2 ≤ q + 1 - m`). -/
theorem flat_all_iso_even_q_no_divisor_false {q m : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (heven : Even q) (free : QFree E V q)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hnodvd : ∀ δ, q + 1 - m ≤ δ → δ < m → ¬ δ ∣ m)
    (hstep2 : ∀ t, Disjoint (RawRepairAlternative.gone (go^[t] a.val))
      (RawRepairAlternative.gone (go^[t + 2] a.val)))
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) : False :=
  capstone_even_q_no_divisor_step_two_disjoint_false hq heven free go join a hCycle hConst hLarge
    hnodvd hstep2 hStep

/-- Kills EVERY `q = 3, (m, k) = (3, 1)` all-`Iso` periodic orbit EXCEPT the exact residual
`d ≥ 3, B (t₀ + d) = B t₀, r ≡ 1` case with simultaneous exterior exit and entry witnesses. -/
theorem flat_all_iso_q3_k1_frontier {q : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ} {x : ℕ → ℚ} {c : ℚ}
    (hq3 : q = 3) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (hV : V.Nonempty) (hpos : ∀ i ∈ V, 0 < x i) (hmass : WeightedSD.mass V x = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V x i = c) (hhigh : 1 < c)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = 3)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) :
    ∃ d ≥ 3,
      (∀ s Δ, 1 ≤ Δ → Δ < d →
        Disjoint (RawRepairAlternative.gone (go^[s] a.val))
          (RawRepairAlternative.gone (go^[s + Δ] a.val))) ∧
      ∃ t₀, RawRepairAlternative.gone (go^[t₀ + d] a.val) =
        RawRepairAlternative.gone (go^[t₀] a.val) := by
  subst hq3
  obtain ⟨f, r, O⟩ := isoOrbit_of_capstone (by omega : 2 ≤ 3) free go join a hCycle hConst (by omega) hStep
  rcases O.q3_k1_frontier small with hsr | ⟨d, hd3, hmin, t₀, hBd, _, _, _⟩
  · exact (flat_high_not_smallRow hV hpos hmass hrows hhigh hsr).elim
  · exact ⟨d, hd3, hmin, t₀, hBd⟩

/-- **All-Odd-`q` Half-Block Exact Period-3 Pinning (`2 * m = q + 1`, ALL odd `q ≥ 3`!):**
every all-`Iso` half-block periodic orbit of `repairGo` has `Function.minimalPeriod go a.val = 3`. -/
theorem flat_half_block_period_three {q m : ℕ} {F : MarkedCyclePeeling.Family}
    {E : CH.Digraph} {V : Finset ℕ} (free : QFree E V q)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go) (hhalf : 2 * m = q + 1)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧ (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧ (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B)))
    (hMark : ∀ t, Marked E (PairedFamilyLoop.previous (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t] a.val)) (PairedFamilyLoop.current (go^[t + 1] a.val))) :
    Function.minimalPeriod go a.val = 3 :=
  capstone_half_block_period_three free go join a hhalf hCycle hConst hStep hMark

/-- **Capstone `q = 3` All-`Iso` Master Dichotomy (Strike 9):**
unites unconditional `BRsub.Sat 3 ∧ E = X.D`, `SmallRow 3`, sharp `m = 3` (`3 ≤ d ≤ 20, θ = 1`,
all 4 exterior classes nonempty), and sharp `m = 2` (`P = 3`, `4 ≤ |W|`, all 4 roles nonempty)! -/
theorem flat_q3_all_iso_master_dichotomy {q n m : ℕ} {F : MarkedCyclePeeling.Family}
    (hq3 : q = 3) (X : ShortestCycleWeights.Model q n) (small : WeightedSD.SmallerSmallRow q X.V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle (FirstPacketBarrier.graph X.D F) X.V q
      (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hStep : ∀ t,
      let E := FirstPacketBarrier.graph X.D F
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧ (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧ (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E X.V (B \ C) (A \ B)))
    (hMark : ∀ t, Marked (FirstPacketBarrier.graph X.D F)
      (PairedFamilyLoop.previous (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t + 1] a.val))) :
    let E := FirstPacketBarrier.graph X.D F
    let B : ℕ → Finset ℕ := fun t => RawRepairAlternative.gone (go^[t] a.val)
    (BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v) ∧
    (WeightedSD.SmallRow q E X.V ∨
      (m = 3 ∧ ∃ (f : ℕ → ℕ → ℕ) (r : ℕ → ℕ), ∃ d : ℕ, 3 ≤ d ∧ d ≤ 20 ∧
        (∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))) ∧
        ∃ t₀, B (t₀ + d) = B t₀ ∧ (∀ s < d, r (s + t₀) = 1) ∧
          (∀ s < d, ∀ t < d, s ≠ t → E (f (s + t₀) 2) (f (t + t₀) 0) = true) ∧
          let W := X.V \ (range d).biUnion (fun s => B (s + t₀))
          (∃ w₁ ∈ W, E (f t₀ 0) w₁ = true) ∧
          (∃ w₂ ∈ W, E (f t₀ 1) w₂ = true) ∧
          (∃ w₃ ∈ W, E w₃ (f t₀ 1) = true) ∧
          (∃ w₄ ∈ W, E w₄ (f t₀ 2) = true)) ∨
      (m = 2 ∧ Function.minimalPeriod go a.val = 3 ∧
        ∃ f, AllOddQPetalAndOffsetOrbitClosure.BalancedOffsetOrbit 3 3 2 2 0 E X.V
            (X.V \ (range 3).biUnion B) B f ∧
          let W := X.V \ (range 3).biUnion B
          (∃ u0 ∈ W, E (f 0 0) u0 = true ∧ E (f 0 1) u0 = false) ∧
          (∃ u1 ∈ W, E (f 0 1) u1 = true) ∧
          (∃ v0 ∈ W, E v0 (f 0 0) = true) ∧
          (∃ v1 ∈ W, E v1 (f 0 1) = true ∧ E v1 (f 0 0) = false) ∧
          4 ≤ W.card)) := by
  subst hq3
  exact capstone_q3_all_iso_master_dichotomy X small go join sat a hCycle hConst hLarge hStep hMark

/-- **Capstone `m = 1` `Trade` Simultaneous Saturation + Period `≥ 3` (Strike 9).** -/
theorem flat_singleton_trade_sat_period_ge_three {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (a : Function.periodicPts go)
    (hOneA : (RawRepairAlternative.gone a.val).card = 1)
    (hOneB : (RawRepairAlternative.gone (go a.val)).card = 1) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ (∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v) ∧
      3 ≤ Function.minimalPeriod go a.val :=
  capstone_singleton_trade_saturated_period_ge_three X hq go join sat hCycle hMark a hOneA hOneB

/-- **Capstone Single-Step `m = 1` Saturation (Strike 10):**
even ONE periodic point `a` with `(gone a.val).card = 1` forces global `BRsub.Sat q ∧ E = X.D`! -/
theorem flat_single_step_singleton_saturated {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (a : Function.periodicPts go)
    (hOneA : (RawRepairAlternative.gone a.val).card = 1) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v :=
  capstone_single_step_singleton_saturated X hq go join sat hCycle hMark a hOneA

/-- **Capstone Unsaturated `Marked`-Orbit Structural Floor (Strike 10):**
if `¬(Sat q ∧ E = X.D)`, every periodic point satisfies `2 ≤ |gone|`, `4 ≤ minimalPeriod`,
`Even minimalPeriod`, and `q + 3 ≤ X.V.card`! -/
theorem flat_marked_unsaturated_orbit_floor {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (hunsat : ¬(BRsub.Sat q (FirstPacketBarrier.graph X.D F) X.V ∧
      ∀ u ∈ X.V, ∀ v ∈ X.V, FirstPacketBarrier.graph X.D F u v = X.D u v))
    (a : Function.periodicPts go) :
    2 ≤ (RawRepairAlternative.gone a.val).card ∧
    4 ≤ Function.minimalPeriod go a.val ∧
    Even (Function.minimalPeriod go a.val) ∧
    q + 3 ≤ X.V.card :=
  marked_unsaturated_orbit_min_gone_and_period X hq go join sat hCycle hMark hunsat a

/-- **Capstone `q = 3, m = 2` Unsaturated Order Floor (`7 ≤ X.V.card`, Strike 10).** -/
theorem flat_q3_m2_unsaturated_card_ge_seven {q n : ℕ} (hq3 : q = 3)
    (X : ShortestCycleWeights.Model q n) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (hunsat : ¬(BRsub.Sat q (FirstPacketBarrier.graph X.D F) X.V ∧
      ∀ u ∈ X.V, ∀ v ∈ X.V, FirstPacketBarrier.graph X.D F u v = X.D u v))
    (a : Function.periodicPts go)
    (hTwoA : (RawRepairAlternative.gone a.val).card = 2)
    (hTwoB : (RawRepairAlternative.gone (go a.val)).card = 2) :
    7 ≤ X.V.card := by
  subst hq3
  exact q3_m2_unsaturated_card_ge_seven X go join sat hCycle hMark hunsat a hTwoA hTwoB

/-- **Capstone `q = 3` All-`Iso` Master Dichotomy `v2` (Strike 10):**
upgrades `m = 3` (`3 ≤ d ≤ 20, θ = 1`) to `4 ≤ |W| ∧ 13 ≤ |V|` AND `m = 2` (`P = 3`) to
`5 ≤ |W| ∧ 11 ≤ |V|`! -/
theorem flat_q3_all_iso_master_dichotomy_v2 {q n m : ℕ} {F : MarkedCyclePeeling.Family}
    (hq3 : q = 3) (X : ShortestCycleWeights.Model q n) (small : WeightedSD.SmallerSmallRow q X.V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle (FirstPacketBarrier.graph X.D F) X.V q
      (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hStep : ∀ t,
      let E := FirstPacketBarrier.graph X.D F
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧ (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧ (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E X.V (B \ C) (A \ B)))
    (hMark : ∀ t, Marked (FirstPacketBarrier.graph X.D F)
      (PairedFamilyLoop.previous (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t] a.val))
      (PairedFamilyLoop.current (go^[t + 1] a.val))) :
    let E := FirstPacketBarrier.graph X.D F
    let B : ℕ → Finset ℕ := fun t => RawRepairAlternative.gone (go^[t] a.val)
    (BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v) ∧
    (WeightedSD.SmallRow q E X.V ∨
      (m = 3 ∧ ∃ (f : ℕ → ℕ → ℕ) (r : ℕ → ℕ), ∃ d : ℕ, 3 ≤ d ∧ d ≤ 20 ∧
        (∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))) ∧
        ∃ t₀, B (t₀ + d) = B t₀ ∧ (∀ s < d, r (s + t₀) = 1) ∧
          (∀ s < d, ∀ t < d, s ≠ t → E (f (s + t₀) 2) (f (t + t₀) 0) = true) ∧
          let W := X.V \ (range d).biUnion (fun s => B (s + t₀))
          4 ≤ W.card ∧ 13 ≤ X.V.card) ∨
      (m = 2 ∧ Function.minimalPeriod go a.val = 3 ∧
        ∃ f, AllOddQPetalAndOffsetOrbitClosure.BalancedOffsetOrbit 3 3 2 2 0 E X.V
            (X.V \ (range 3).biUnion B) B f ∧
          let W := X.V \ (range 3).biUnion B
          5 ≤ W.card ∧ 11 ≤ X.V.card)) := by
  subst hq3
  exact capstone_q3_all_iso_master_dichotomy_v2 X small go join sat a hCycle hConst hLarge hStep hMark

ch_catalog_axioms flat_singleton_trade_saturated
ch_catalog_axioms flat_singleton_trade_sat_period_ge_three
ch_catalog_axioms flat_single_step_singleton_saturated
ch_catalog_axioms flat_marked_unsaturated_orbit_floor
ch_catalog_axioms flat_q3_m2_unsaturated_card_ge_seven
ch_catalog_axioms flat_all_iso_saturated
ch_catalog_axioms flat_half_block_period_three
ch_catalog_axioms flat_q3_all_iso_master_dichotomy
ch_catalog_axioms flat_q3_all_iso_master_dichotomy_v2
ch_catalog_axioms flat_all_iso_q4_false
ch_catalog_axioms flat_all_iso_q6_false
ch_catalog_axioms flat_all_iso_even_q_large_k_or_k1_false
ch_catalog_axioms flat_all_iso_even_q_no_divisor_false
ch_catalog_axioms flat_all_iso_q3_k1_frontier

/-! ### 5. Pass 6 Unlocks: Periodic/Transient Raw `RealDual` Bridges & Factor 3a Tight-Regular Upgrades -/

/-- Rank #2 Pass 6 Unlock (`neg.inr` Periodic Raw leaves `009–016`): unpacks `WeightedSD.RealDual`
from `hRepairChild` at any state `s` exhibiting strict column slack on `X.V \ gone s`, directly
firing `EntryAndSlackDefect.{slack_child_E_heavy_row, slack_child_native_heavy_row, flat_slack_non_iso}`. -/
theorem repair_raw_realDual_at_gone_slack {q n : ℕ} {X : ShortestCycleWeights.Model q n}
    {F : MarkedCyclePeeling.Family} {raw : PairedFamilyLoop.State F → ℕ → ℝ}
    {P : PairedFamilyLoop.State F → Prop} {s : PairedFamilyLoop.State F} {b : ℕ}
    (hchild : ∀ a : PairedFamilyLoop.State F,
      WeightedSD.RealDual q (FirstPacketBarrier.graph X.D F)
        (X.V \ (PairedFamilyLoop.previous a \ PairedFamilyLoop.current a)) 1 (raw a) ∧ P a)
    (_hslack : WeightedSD.realCol q (FirstPacketBarrier.graph X.D F)
      (X.V \ RawRepairAlternative.gone s) (raw s) b < 1) :
    WeightedSD.RealDual q (FirstPacketBarrier.graph X.D F)
      (X.V \ RawRepairAlternative.gone s) 1 (raw s) :=
  (hchild s).1

/-- Companion Rank #2 Pass 6 Unlock (`neg.inl` Transient leaves `001–008`): unpacks `WeightedSD.RealDual`
from `hRepairChild` at any state `s` exhibiting strict column slack on `X.V \ (previous s \ current s)`. -/
theorem repair_raw_realDual_at_diff_slack {q n : ℕ} {X : ShortestCycleWeights.Model q n}
    {F : MarkedCyclePeeling.Family} {raw : PairedFamilyLoop.State F → ℕ → ℝ}
    {P : PairedFamilyLoop.State F → Prop} {s : PairedFamilyLoop.State F} {b : ℕ}
    (hchild : ∀ a : PairedFamilyLoop.State F,
      WeightedSD.RealDual q (FirstPacketBarrier.graph X.D F)
        (X.V \ (PairedFamilyLoop.previous a \ PairedFamilyLoop.current a)) 1 (raw a) ∧ P a)
    (_hslack : WeightedSD.realCol q (FirstPacketBarrier.graph X.D F)
      (X.V \ (PairedFamilyLoop.previous s \ PairedFamilyLoop.current s)) (raw s) b < 1) :
    WeightedSD.RealDual q (FirstPacketBarrier.graph X.D F)
      (X.V \ (PairedFamilyLoop.previous s \ PairedFamilyLoop.current s)) 1 (raw s) :=
  (hchild s).1

/-- Upgraded `q = 5` tight-regular degree floor (`q = 5 → 74 ≤ s`, Module #34). -/
theorem carrier_q5_gt_73_capstone {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 5 → 74 ≤ s := by
  intro hq5; subst hq5
  exact Factor3aLinearHeadCapAndQ3Records.shared_parent_q5_gt_73 hs free reg order
    (fun t _ hts => lower t hts)

/-- Upgraded `q = 6` tight-regular degree floor (`q = 6 → 5051 ≤ s`, Module #34). -/
theorem carrier_q6_gt_5050_capstone {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 6 → 5051 ≤ s := by
  intro hq6; subst hq6
  exact Factor3aLinearHeadCapAndQ3Records.shared_parent_q6_gt_5050 hs free reg order
    (fun t _ hts => lower t hts)

/-- Unbundled `q = 3` tight-regular max in-degree cap (`3 * d^-(p) + 7 ≤ 4 * s`, Module #34). -/
theorem carrier_q3_max_indegree_cap_at_triangle {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AtTriangle q (∀ p ∈ V, 3 * (inN D V p).card + 7 ≤ 4 * s) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ pv => Factor3aLinearHeadCapAndQ3Records.q3_max_indegree_cap hs free reg order
      (fun t _ hts => lower t hts) pv⟩

/-- Unbundled `q = 3` tight-regular pairwise-intersecting miss sets (`K_3(2) = 1`, Module #34). -/
theorem carrier_q3_pair_miss_at_triangle {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AtTriangle q (∀ p ∈ V, ∀ w₁ ∈ V, ∀ w₂ ∈ V,
      ((inN D V p \ outN D (inN D V p) w₁) ∩
        (inN D V p \ outN D (inN D V p) w₂)).Nonempty) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ pv _ hw₁ _ hw₂ => Factor3aLinearHeadCapAndQ3Records.q3_pair_miss_nonempty hs free reg order
      (fun t _ hts => lower t hts) pv hw₁ hw₂⟩

/-- Unbundled `q = 3` tight-regular Hompe pair `NoHost` cap (Module #34). -/
theorem carrier_q3_hompe_pair_nohost_at_triangle {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    AtTriangle q (∀ a ∈ V, ∀ b ∈ V, (outN D V a ∩ outN D V b).Nonempty →
      3 * (({a, b} : Finset ℕ) ∪ inN D V a ∪ inN D V b).card +
        2 * (outN D V a ∩ outN D V b).card + 4 ≤ 6 * s) :=
  ⟨fun hq3 => by
    subst hq3
    exact fun _ ha _ hb hne => Factor3aLinearHeadCapAndQ3Records.q3_hompe_pair_nohost_cap hs free reg order
      (fun t _ hts => lower t hts) ha hb hne⟩

/-- All-`3 ≤ q` tight-regular linear vertex in-expansion (Module #37). -/
theorem source_linear_vertex_in_expansion_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ Z ⊆ X.V, Z.Nonempty →
      Z.card + (Factor3aExpansionAndBonusClosure.heavyInSet X.D X.V Z 1).card < X.V.card →
      Z.card + q - 1 ≤ (q - 1) * (Factor3aExpansionAndBonusClosure.heavyInSet X.D X.V Z 1).card :=
  fun _ hZV hZne hlt =>
    Factor3aExpansionAndBonusClosure.carrier_linear_vertex_in_expansion
      hq hs X.free reg order lower X.least hZV hZne hlt

/-- All-`3 ≤ q` tight-regular quadratic edge-cut isoperimetry (Module #37). -/
theorem source_quadratic_edge_cut_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ Z ⊆ X.V, Z.card ≤ (q - 1) * (s - 1) →
      Z.card * Z.card ≤ 2 * q * (q - 1) * ∑ v ∈ X.V \ Z, (outN X.D Z v).card :=
  fun _ hZV hZle =>
    Factor3aExpansionAndBonusClosure.carrier_quadratic_edge_cut
      hq hs X.free reg order lower X.least hZV hZle

/-- All-`3 ≤ q` tight-regular low-indegree cardinality cap (Module #37). -/
theorem source_low_indegree_card_cap_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ d, 2 * q * d < s - 1 →
      (X.V.filter (fun v => (inN X.D X.V v).card ≤ d)).card ≤ 2 * q * (q - 1) * d :=
  fun _ hd =>
    Factor3aExpansionAndBonusClosure.carrier_low_indegree_card_cap
      hq hs X.free reg order lower X.least hd

/-- All-`3 ≤ q` tight-regular exterior `k`-fold cover (Module #38). -/
theorem source_exterior_k_fold_cover_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    ∀ Z ⊆ X.V, 2 ≤ Z.card → Z.card < X.V.card →
      ∃ v ∈ X.V \ Z, Z.card + q - 1 ≤ q * (outN X.D Z v).card :=
  fun _ hZV hZ2 hZlt =>
    ThreeBlockShiftAndExteriorCoverClosure.exterior_k_fold_cover
      (by omega) hs X.free reg order lower hZV hZ2 hZlt

/-- `q = 3` exact rational 4-vertex Flag Algebra SOS upper bound on `∑_p e(A_p, R_p)` (Module #39). -/
theorem source_flag4_q3_eAR_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q (9 * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℚ) ≤
      (107 / 500 + (211673 / 12500 : ℚ) / ((X.V.card : ℚ) - 3)) *
        (X.V.card : ℚ) * ((X.V.card : ℚ) - 1) * ((X.V.card : ℚ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    exact Flag4RationalSOSClosure.flag4_q3_eAR_bound hs X.free reg order⟩

/-- `q = 4` quantitative Flag-4 Hompe independent triple existence for `7 ≤ s` (Module #39). -/
theorem source_flag4_q4_exists_indep3_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) :
    q = 4 → 7 ≤ s →
      ∃ u ∈ X.V, ∃ v ∈ X.V, ∃ w ∈ X.V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        X.D u v ≠ true ∧ X.D v u ≠ true ∧ X.D u w ≠ true ∧ X.D w u ≠ true ∧
        X.D v w ≠ true ∧ X.D w v ≠ true := by
  intro hq4 hs7
  subst hq4
  exact Flag4RationalSOSClosure.flag4_q4_exists_indep3_of_ge_seven hs7 X.free reg order

ch_catalog_forward repair_raw_realDual_at_gone_slack [hchild, _hslack]
ch_catalog_forward repair_raw_realDual_at_diff_slack [hchild, _hslack]
ch_catalog_forward carrier_q5_gt_73_capstone [free, reg, order, hs, lower]
ch_catalog_forward carrier_q6_gt_5050_capstone [free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_max_indegree_cap_at_triangle [free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_pair_miss_at_triangle [free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_hompe_pair_nohost_at_triangle [free, reg, order, hs, lower]
ch_catalog_forward source_linear_vertex_in_expansion_capstone [X, reg, order, hq, hs, lower]
ch_catalog_forward source_quadratic_edge_cut_capstone [X, reg, order, hq, hs, lower]
ch_catalog_forward source_low_indegree_card_cap_capstone [X, reg, order, hq, hs, lower]
ch_catalog_forward source_exterior_k_fold_cover_capstone [X, reg, order, hq, hs, lower]
ch_catalog_forward source_flag4_q3_eAR_capstone [X, reg, order, hs]
ch_catalog_forward source_flag4_q4_exists_indep3_capstone [X, reg, order]

ch_catalog_axioms AllQIntervalSignLaw.sign_all_q
ch_catalog_axioms BalancedOffsetAndRatioClosure.all_q3mod4_k1_noExtraCross_smallRow
ch_catalog_axioms BalancedOffsetAndRatioClosure.TwoLayerFlower.all_q_m2_period_le_q_sq
ch_catalog_axioms Factor3aExpansionAndBonusClosure.adjacent_parent_spare_one
ch_catalog_axioms ThreeBlockShiftAndExteriorCoverClosure.q5_r2_noExtraCross_smallRow
ch_catalog_axioms ThreeBlockShiftAndExteriorCoverClosure.c4_stability_exterior_cut_contra
ch_catalog_axioms Flag4RationalSOSClosure.flag4_q3_t2_bound
ch_catalog_axioms Flag4RationalSOSClosure.flag4_q3_eAR_bound
ch_catalog_axioms Flag4RationalSOSClosure.flag4_q4_exists_indep3_of_ge_seven

/-! ### 6. Pass 7 Unlocks: Sleeping Bridges & Modules `#40–#43` (Flag-5 SOS, Dual Pivot Gate, Graph-Ruzsa) -/

/-- P1 Sleeping Bridge (`E`-omission heavy row without `G ⊆ V` premise, fires on both `neg.inr` and
`slackA \ slackB` across all 16 leaves): converts rational equalized rows `(x, c)` directly into the
quantitative `EntryAndSlackDefect.slack_child_E_heavy_row` bound on `V ∩ G`. -/
theorem repair_slack_child_E_heavy_row_rat {q : ℕ} {E : CH.Digraph} {V G : Finset ℕ}
    {raw : ℕ → ℝ} {x : ℕ → ℚ} {c : ℚ} {b : ℕ}
    (hpos : ∀ i ∈ V, 0 < x i) (hmass : WeightedSD.mass V x = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row q E V x i = c)
    (hlaw : WeightedSD.RealDual q E (V \ G) 1 raw)
    (hb : b ∈ V \ G) (hslack : WeightedSD.realCol q E (V \ G) raw b < 1) :
    ∃ u ∈ V \ G,
      ((c : ℝ) - 1) + WeightedSD.realMass (V ∩ G) (fun i => (x i : ℝ)) +
        (1 - WeightedSD.realCol q E (V \ G) raw b) * (x b : ℝ) ≤
      (q : ℝ) * WeightedSD.realOutW E (V ∩ G) (fun i => (x i : ℝ)) u := by
  have hsd : V \ (V ∩ G) = V \ G := by
    ext z; simp only [mem_sdiff, mem_inter]; tauto
  rw [← hsd] at hlaw hb hslack ⊢
  exact EntryAndSlackDefect.slack_child_E_heavy_row Finset.inter_subset_left
    (fun i hi => by exact_mod_cast (hpos i hi).le)
    (by rw [realMass_rat, hmass]; norm_num)
    (fun i hi => by rw [realRow_rat, hrows i hi])
    hlaw hb hslack

/-- P1 Companion Sleeping Bridge (Native `X.D` + dropped-arc heavy row on `seedW`/`seedC`, zero `G ⊆ X.V`
premise): wires `EntryAndSlackDefect.slack_child_native_heavy_row` across all slack children! -/
theorem repair_slack_child_native_heavy_row_rat {q budget : ℕ}
    (X : ShortestCycleWeights.Model q budget) {F : MarkedCyclePeeling.Family} {G : Finset ℕ}
    {raw : ℕ → ℝ} {w : ℕ → ℚ} {c : ℚ} {b : ℕ}
    (hpos : ∀ i ∈ X.V, 0 < w i) (hmass : WeightedSD.mass X.V w = 1)
    (hrows : ∀ i ∈ X.V, WeightedSD.row q X.D X.V w i = c)
    (hlaw : WeightedSD.RealDual q (FirstPacketBarrier.graph X.D F) (X.V \ G) 1 raw)
    (hb : b ∈ X.V \ G)
    (hslack : WeightedSD.realCol q (FirstPacketBarrier.graph X.D F) (X.V \ G) raw b < 1) :
    0 < 1 - WeightedSD.realCol q (FirstPacketBarrier.graph X.D F) (X.V \ G) raw b ∧
    ∃ u ∈ X.V \ G,
      ((c : ℝ) - 1) + WeightedSD.realMass (X.V ∩ G) (fun i => (w i : ℝ)) +
        (1 - WeightedSD.realCol q (FirstPacketBarrier.graph X.D F) (X.V \ G) raw b) * (w b : ℝ) ≤
      (q : ℝ) * WeightedSD.realOutW X.D (X.V ∩ G) (fun i => (w i : ℝ)) u +
      (q : ℝ) * WeightedSD.realMass
        ((X.V \ G).filter (fun v => X.D u v = true ∧ FirstPacketBarrier.graph X.D F u v = false))
        (fun i => (w i : ℝ)) := by
  have hsd : X.V \ (X.V ∩ G) = X.V \ G := by
    ext z; simp only [mem_sdiff, mem_inter]; tauto
  rw [← hsd] at hlaw hb hslack ⊢
  exact EntryAndSlackDefect.slack_child_native_heavy_row X Finset.inter_subset_left
    (fun i hi => by exact_mod_cast (hpos i hi).le)
    (by rw [realMass_rat, hmass]; norm_num)
    (fun i hi => by rw [realRow_rat, hrows i hi])
    hlaw hb hslack

/-- P2 Sleeping Bridge (Factor 3a all-`3 ≤ q` max in-degree ball cap): exposes
`Factor3aLinearHeadCapAndQ3Records.max_indegree_ball_cap` directly on all 8 odd tight-regular leaves! -/
theorem carrier_max_indegree_ball_cap_capstone {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, t < s → NoHost q t) :
    ∀ p ∈ V,
      q * (inN D V p).card + (q - 1) * ((BRq2.ball D V p (q - 2)).erase p).card + q * (q - 1) + 1 ≤
        q * (q - 1) * s :=
  fun _ pv => Factor3aLinearHeadCapAndQ3Records.max_indegree_ball_cap hq hs free reg order
    (fun t _ hts => lower t hts) pv

/-- Module #40: Proper-cycle `SmallerSmallRow` lower bound `q + 1 ≤ C.card` across all 16 leaves. -/
theorem carrier_smallerSmallRow_le_of_proper_cycle {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card) :
    ∀ C ⊆ V, C ≠ V → C.Nonempty → (∀ u ∈ C, ∃ v ∈ C, D u v = true) → q + 1 ≤ C.card :=
  fun _ hCV hCneV hCne hdeg =>
    DiscreteQAdicAndQ3TripleClosure.smallerSmallRow_le_of_proper_cycle free small hCV hCneV hCne hdeg

/-- Module #40: Universal exact `q = 3` triple-`e(A, R)`-variance identity on Factor 3a (`|V| = 3*s - 1`,
8 odd leaves). -/
theorem source_q3_indep3_factor3a_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q ((Flag4RationalSOSClosure.totalIndep3 X.D X.V : ℤ) =
      3 * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℤ) +
      3 * (∑ p ∈ X.V, (((inN X.D X.V p).card : ℤ) - (s : ℤ)) ^ 2) +
      6 * (X.V.card : ℤ)) :=
  ⟨fun hq3 => by
    subst hq3
    exact DiscreteQAdicAndQ3TripleClosure.q3_indep3_factor3a (by omega) X.free reg order⟩

/-- Module #40: Universal exact `q = 3` triple-`e(A, R)`-variance identity on `MissedParent`
(`|V| = 3 * s`, 8 even leaves!). -/
theorem source_q3_indep3_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (cap : X.V.card ≤ q * s) (hs : 2 ≤ s) :
    AtTriangle q ((Flag4RationalSOSClosure.totalIndep3 X.D X.V : ℤ) =
      3 * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℤ) +
      3 * (∑ p ∈ X.V, (((inN X.D X.V p).card : ℤ) - (s : ℤ)) ^ 2) +
      2 * (X.V.card : ℤ)) :=
  ⟨fun hq3 => by
    subst hq3
    have hord : X.V.card = 3 * s := by omega
    exact DiscreteQAdicAndQ3TripleClosure.q3_indep3_missedParent X.free reg hord⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` `e(A, R)` bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q3_eAR_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q ((9 : ℝ) * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℝ) ≤
      ((41 : ℝ) / 200 + ((8922317 : ℝ) / 375000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    exact Flag5RationalSOSClosure.flag5_q3_eAR (by omega) (by omega) X.free reg order⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` indegree-variance bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q3_var_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q ((9 : ℝ) * (Flag4RationalSOSClosure.totalInPair X.D X.V : ℝ) -
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) ≤
      ((2 : ℝ) / 25 + ((1501447 : ℝ) / 30000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    exact Flag5RationalSOSClosure.flag5_q3_var (by omega) (by omega) X.free reg order⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` independent-triple bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q3_e3sum_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q ((3 : ℝ) * (Flag4RationalSOSClosure.totalIndep3 X.D X.V : ℝ) ≤
      ((21 : ℝ) / 100 + ((41772291 : ℝ) / 800000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    exact Flag5RationalSOSClosure.flag5_q3_e3sum (by omega) (by omega) X.free reg order⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` `C_4` opposite-cover bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q3_c4opp_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q ((20 : ℝ) * (Flag5RationalSOSClosure.totalC4OppCov X.D X.V : ℝ) ≤
      ((X.V.card : ℝ) - 4) * (Flag5RationalSOSClosure.totalC4 X.D X.V : ℝ) +
        ((470599651 : ℝ) / 50000000) * (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) *
          ((X.V.card : ℝ) - 2) * ((X.V.card : ℝ) - 3)) :=
  ⟨fun hq3 => by
    subst hq3
    exact Flag5RationalSOSClosure.flag5_q3_c4opp (by omega) (by omega) X.free reg order⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` bad-`P_2` bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q3_p2bad_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    AtTriangle q ((50 : ℝ) * (Flag5RationalSOSClosure.totalP2BadYY X.D X.V : ℝ) ≤
      ((X.V.card : ℝ) - 3) * ((X.V.card : ℝ) - 4) * (Flag5RationalSOSClosure.totalP2 X.D X.V : ℝ) +
        ((146171353 : ℝ) / 7500000) * (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) *
          ((X.V.card : ℝ) - 2) * ((X.V.card : ℝ) - 3)) :=
  ⟨fun hq3 => by
    subst hq3
    exact Flag5RationalSOSClosure.flag5_q3_p2bad (by omega) (by omega) X.free reg order⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 4` `e(A, R)` bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q4_eAR_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    q = 4 → (16 : ℝ) * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℝ) ≤
      ((7 : ℝ) / 20 + ((2707631 : ℝ) / 40000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) := by
  intro hq4; subst hq4
  exact Flag5RationalSOSClosure.flag5_q4_eAR (by omega) (by omega) X.free reg order

/-- Module #41: 5-vertex Flag Algebra SOS `q = 4` indegree-variance bound on Factor 3a (8 odd leaves). -/
theorem source_flag5_q4_var_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2) (hs : 2 ≤ s) :
    q = 4 → (16 : ℝ) * (Flag4RationalSOSClosure.totalInPair X.D X.V : ℝ) -
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) ≤
      ((13 : ℝ) / 50 + ((81015213 : ℝ) / 400000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) := by
  intro hq4; subst hq4
  exact Flag5RationalSOSClosure.flag5_q4_var (by omega) (by omega) X.free reg order

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` `e(A, R)` bound on `MissedParent` (8 even leaves!). -/
theorem source_flag5_q3_eAR_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (cap : X.V.card ≤ q * s) (hs : 2 ≤ s) :
    AtTriangle q ((9 : ℝ) * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℝ) ≤
      ((41 : ℝ) / 200 + ((3203139 : ℝ) / 125000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    have hord : X.V.card = 3 * (s - 1) + 3 := by omega
    exact Flag5RationalSOSClosure.flag5_q3_eAR_missedParent (by omega) (by omega) X.free reg hord⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` indegree-variance bound on `MissedParent` (8 even leaves!). -/
theorem source_flag5_q3_var_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (cap : X.V.card ≤ q * s) (hs : 2 ≤ s) :
    AtTriangle q ((9 : ℝ) * (Flag4RationalSOSClosure.totalInPair X.D X.V : ℝ) -
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) ≤
      ((2 : ℝ) / 25 + ((1607527 : ℝ) / 30000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    have hord : X.V.card = 3 * (s - 1) + 3 := by omega
    exact Flag5RationalSOSClosure.flag5_q3_var_missedParent (by omega) (by omega) X.free reg hord⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` independent-triple bound on `MissedParent` (8 even leaves!). -/
theorem source_flag5_q3_e3sum_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (cap : X.V.card ≤ q * s) (hs : 2 ≤ s) :
    AtTriangle q ((3 : ℝ) * (Flag4RationalSOSClosure.totalIndep3 X.D X.V : ℝ) ≤
      ((21 : ℝ) / 100 + ((133826473 : ℝ) / 2400000) / ((X.V.card : ℝ) - 4)) *
        (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2)) :=
  ⟨fun hq3 => by
    subst hq3
    have hord : X.V.card = 3 * (s - 1) + 3 := by omega
    exact Flag5RationalSOSClosure.flag5_q3_e3sum_missedParent (by omega) (by omega) X.free reg hord⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` `C_4` opposite-cover bound on `MissedParent` (8 even leaves!). -/
theorem source_flag5_q3_c4opp_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (cap : X.V.card ≤ q * s) (hs : 2 ≤ s) :
    AtTriangle q ((20 : ℝ) * (Flag5RationalSOSClosure.totalC4OppCov X.D X.V : ℝ) ≤
      ((X.V.card : ℝ) - 4) * (Flag5RationalSOSClosure.totalC4 X.D X.V : ℝ) +
        ((1502534653 : ℝ) / 150000000) * (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) *
          ((X.V.card : ℝ) - 2) * ((X.V.card : ℝ) - 3)) :=
  ⟨fun hq3 => by
    subst hq3
    have hord : X.V.card = 3 * (s - 1) + 3 := by omega
    exact Flag5RationalSOSClosure.flag5_q3_c4opp_missedParent (by omega) (by omega) X.free reg hord⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 3` bad-`P_2` bound on `MissedParent` (8 even leaves!). -/
theorem source_flag5_q3_p2bad_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (cap : X.V.card ≤ q * s) (hs : 2 ≤ s) :
    AtTriangle q ((50 : ℝ) * (Flag5RationalSOSClosure.totalP2BadYY X.D X.V : ℝ) ≤
      ((X.V.card : ℝ) - 3) * ((X.V.card : ℝ) - 4) * (Flag5RationalSOSClosure.totalP2 X.D X.V : ℝ) +
        ((156629153 : ℝ) / 7500000) * (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) *
          ((X.V.card : ℝ) - 2) * ((X.V.card : ℝ) - 3)) :=
  ⟨fun hq3 => by
    subst hq3
    have hord : X.V.card = 3 * (s - 1) + 3 := by omega
    exact Flag5RationalSOSClosure.flag5_q3_p2bad_missedParent (by omega) (by omega) X.free reg hord⟩

/-- Module #41: 5-vertex Flag Algebra SOS `q = 4` `e(A, R)` bound on `MissedParent` (`|V| = 4*s - 1`). -/
theorem source_flag5_q4_eAR_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (hs : 2 ≤ s) :
    q = 4 → X.V.card = 4 * (s - 1) + 3 →
      (16 : ℝ) * (Flag4RationalSOSClosure.totalEAR X.D X.V : ℝ) ≤
        ((7 : ℝ) / 20 + ((2749821 : ℝ) / 40000) / ((X.V.card : ℝ) - 4)) *
          (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) := by
  intro hq4 hord; subst hq4
  exact Flag5RationalSOSClosure.flag5_q4_eAR_missedParent (by omega) (by omega) X.free reg hord

/-- Module #41: 5-vertex Flag Algebra SOS `q = 4` indegree-variance bound on `MissedParent` (`|V| = 4*s - 1`). -/
theorem source_flag5_q4_var_missedParent_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : q * (s - 1) + 3 ≤ X.V.card) (hs : 2 ≤ s) :
    q = 4 → X.V.card = 4 * (s - 1) + 3 →
      (16 : ℝ) * (Flag4RationalSOSClosure.totalInPair X.D X.V : ℝ) -
          (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) ≤
        ((13 : ℝ) / 50 + ((84539713 : ℝ) / 400000) / ((X.V.card : ℝ) - 4)) *
          (X.V.card : ℝ) * ((X.V.card : ℝ) - 1) * ((X.V.card : ℝ) - 2) := by
  intro hq4 hord; subst hq4
  exact Flag5RationalSOSClosure.flag5_q4_var_missedParent (by omega) (by omega) X.free reg hord

/-- Module #42: Reverse-Edit Dual Pivot Gate (`SmallCol` / `¬PaidCol` on every legal rectangle edit
`edit D a T H` on `V.erase a`, across all 16 leaves!). -/
theorem carrier_edit_smallCol_of_smaller {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (small : WeightedSD.SmallerSmallRow q V.card) :
    ∀ a ∈ V, ∀ T ⊆ V.erase a, ∀ H ⊆ V.erase a,
      (∀ t ∈ T, D t a = true) → (∀ h ∈ H, D a h = true) →
      (∀ t ∈ T, ∀ h ∈ H, D t h = false) →
      WeightedSD.SmallRow q (fun i j => SharedArcPivotGate.edit D a T H j i) (V.erase a) :=
  fun _ av _ ts _ hs parents heads absent =>
    DualGateAndAllQM2Closure.edit_smallCol_of_smaller hq free small av ts hs parents heads absent

/-- Module #42: Proper out-closed subset reduction (`S ⊂neq V` out-closed implies `SmallRow q E V`)
across all 16 leaves! -/
theorem carrier_smallRow_of_proper_outClosed {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card) :
    ∀ S ⊆ V, S ≠ V → S.Nonempty → (∀ u ∈ S, ∀ v ∈ V, E u v = true → v ∈ S) →
      WeightedSD.SmallRow q E V :=
  fun _ hSV hSneV hSne hout =>
    DualGateAndAllQM2Closure.smallRow_of_proper_outClosed free small hSV hSneV hSne hout

/-- Module #43: Every tight-regular Factor 3a source (`3 ≤ q`, `2 ≤ s`) satisfies `FullPairCover X.D X.V`
(every distinct pair `u, v ∈ X.V` has a common in-neighbor in `X.V`, directly from `exterior_k_fold_cover`!). -/
theorem source_full_paircover_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    GraphRuzsaAllQPairCoverClosure.FullPairCover X.D X.V := by
  intro u hu v hv huv
  have hZsub : ({u, v} : Finset ℕ) ⊆ X.V := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hZcard : ({u, v} : Finset ℕ).card = 2 := card_pair huv
  have hsm1 : 1 ≤ s - 1 := by omega
  have hqmul : 3 ≤ q * (s - 1) := by nlinarith
  have hZlt : ({u, v} : Finset ℕ).card < X.V.card := by omega
  obtain ⟨w, hw, hcov⟩ := ThreeBlockShiftAndExteriorCoverClosure.exterior_k_fold_cover
    (by omega) hs X.free reg order lower hZsub (by omega) hZlt
  rw [hZcard] at hcov
  have hge2 : 2 ≤ (outN X.D ({u, v} : Finset ℕ) w).card := by
    by_contra! hlt
    have hmul : q * (outN X.D ({u, v} : Finset ℕ) w).card ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
    omega
  have heq : outN X.D ({u, v} : Finset ℕ) w = {u, v} :=
    eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hZcard]; exact hge2)
  have hwu : X.D w u = true := (mem_outN.mp (heq.symm ▸ mem_insert_self u {v})).2
  have hwv : X.D w v = true := (mem_outN.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self v))).2
  exact ⟨w, (mem_sdiff.mp hw).1, hwu, hwv⟩

/-- Module #43 (Theorem H2-D): Unconditional ALL `4 ≤ q` bi-regular Factor 3a refutation on all 8 odd leaves! -/
theorem source_allq_ge4_biregular_false_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hq : 3 ≤ q) (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    4 ≤ q → (∀ v ∈ X.V, (inN X.D X.V v).card = s) → False := by
  intro hq4 inReg
  have hpc := source_full_paircover_capstone X reg order hq hs lower
  have hcap : X.V.card ≤ q * s := by
    have hmul : q * (s - 1) + q = q * s := by
      calc q * (s - 1) + q = q * ((s - 1) + 1) := by ring
        _ = q * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    omega
  exact GraphRuzsaAllQPairCoverClosure.allq_ge4_biregular_full_paircover_false
    hq4 (by omega) X.nonempty X.free reg inReg (fun t _ hts => lower t hts) hpc hcap

/-- Module #43 (Theorem H2-E, ZERO `InEq s`!): On every `q = 4` tight-regular Factor 3a odd leaf,
there exists a low-in-degree vertex `v ∈ X.V` with `71 * (inN X.D X.V v).card ≤ 60 * s` (`< 0.8451 * s`)! -/
theorem source_q4_exists_low_indegree_capstone {q s : ℕ} (X : ShenMinimumOrder.Source q s)
    (reg : OutEq s X.D X.V) (order : X.V.card = q * (s - 1) + 2)
    (hs : 2 ≤ s) (lower : ∀ t, t < s → NoHost q t) :
    q = 4 → ∃ v ∈ X.V, 71 * (inN X.D X.V v).card ≤ 60 * s := by
  intro hq4; subst hq4
  have hpc := source_full_paircover_capstone X reg order (by omega) hs lower
  exact GraphRuzsaAllQPairCoverClosure.q4_exists_low_indegree_of_full_paircover
    hs X.nonempty X.free reg (fun t _ hts => lower t hts) hpc (by omega)

ch_catalog_forward repair_slack_child_E_heavy_row_rat [hpos, hmass, hrows, hlaw, hb, hslack]
ch_catalog_forward repair_slack_child_native_heavy_row_rat [X, hpos, hmass, hrows, hlaw, hb, hslack]
ch_catalog_forward carrier_max_indegree_ball_cap_capstone [hq, hs, free, reg, order, lower]
ch_catalog_forward carrier_smallerSmallRow_le_of_proper_cycle [free, small]
ch_catalog_forward source_q3_indep3_factor3a_capstone [X, reg, order, hs]
ch_catalog_forward source_q3_indep3_missedParent_capstone [X, reg, order, cap, hs]
ch_catalog_forward source_flag5_q3_eAR_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q3_var_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q3_e3sum_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q3_c4opp_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q3_p2bad_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q4_eAR_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q4_var_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q3_eAR_missedParent_capstone [X, reg, order, cap, hs]
ch_catalog_forward source_flag5_q3_var_missedParent_capstone [X, reg, order, cap, hs]
ch_catalog_forward source_flag5_q3_e3sum_missedParent_capstone [X, reg, order, cap, hs]
ch_catalog_forward source_flag5_q3_c4opp_missedParent_capstone [X, reg, order, cap, hs]
ch_catalog_forward source_flag5_q3_p2bad_missedParent_capstone [X, reg, order, cap, hs]
ch_catalog_forward source_flag5_q4_eAR_missedParent_capstone [X, reg, order, hs]
ch_catalog_forward source_flag5_q4_var_missedParent_capstone [X, reg, order, hs]
ch_catalog_forward carrier_edit_smallCol_of_smaller [hq, free, small]
ch_catalog_forward carrier_smallRow_of_proper_outClosed [free, small]
ch_catalog_forward source_full_paircover_capstone [X, reg, order, hq, hs, lower]
ch_catalog_forward source_allq_ge4_biregular_false_capstone [X, reg, order, hq, hs, lower]
ch_catalog_forward source_q4_exists_low_indegree_capstone [X, reg, order, hs, lower]

ch_catalog_axioms DiscreteQAdicAndQ3TripleClosure.qadic_det_mod
ch_catalog_axioms DiscreteQAdicAndQ3TripleClosure.qadic_adj_ones_mod
ch_catalog_axioms DiscreteQAdicAndQ3TripleClosure.qadic_det_sub_sum_adj_mod
ch_catalog_axioms DiscreteQAdicAndQ3TripleClosure.trade_funnel_disjoint
ch_catalog_axioms DiscreteQAdicAndQ3TripleClosure.q3_indep3_factor3a
ch_catalog_axioms DiscreteQAdicAndQ3TripleClosure.q3_indep3_missedParent
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q3_eAR
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q3_var
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q3_e3sum
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q3_c4opp
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q3_p2bad
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q4_eAR
ch_catalog_axioms Flag5RationalSOSClosure.flag5_q4_var
ch_catalog_axioms DualGateAndAllQM2Closure.edit_smallCol_of_smaller
ch_catalog_axioms DualGateAndAllQM2Closure.m2_q4_outClosed_U_smallRow
ch_catalog_axioms DualGateAndAllQM2Closure.circulant_induced_descent
ch_catalog_axioms DualGateAndAllQM2Closure.trade_funnel_tail_zero_realDual
ch_catalog_axioms GraphRuzsaAllQPairCoverClosure.graph_ruzsa_identity
ch_catalog_axioms GraphRuzsaAllQPairCoverClosure.q4_const_ball_full_paircover_order
ch_catalog_axioms GraphRuzsaAllQPairCoverClosure.q4_biregular_full_paircover_false
ch_catalog_axioms GraphRuzsaAllQPairCoverClosure.allq_ge4_biregular_full_paircover_false
ch_catalog_axioms GraphRuzsaAllQPairCoverClosure.q4_exists_low_indegree_of_full_paircover

end LeanCH.BR.CHClosureCapstoneRules
