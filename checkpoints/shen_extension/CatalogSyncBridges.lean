import checkpoints.shen_extension.CHRuleCatalog
import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50
import checkpoints.subdiagonal.CapstoneEntry
import checkpoints.shen_extension.TightCycleSuccessor
import checkpoints.fisher_ssnc.NashQClasses
import checkpoints.fisher_ssnc.InRound
import checkpoints.fisher_ssnc.EndpointArithmetic
import checkpoints.graph_classes_20261130.EntryAndSlackDefect
import checkpoints.graph_classes_20261130.CleanParentIdentities

namespace LeanCH.BR.CatalogSync
open Finset BRq2 BRq3 BR45 WeightedSD Closure.ShortestCycleWeights CHRuleCatalog

theorem source_free {q r} (X : ShenMinimumOrder.Source q r) : QFree X.D X.V q := X.free

theorem source_live {q r} (X : ShenMinimumOrder.Source q r) : X.V.Nonempty := X.nonempty

theorem source_degree {q r} (X : ShenMinimumOrder.Source q r) :
    ∀ i ∈ X.V, r ≤ (outN X.D X.V i).card := X.degree

/-- Name the spanning regular subgraph picked by the existing minimum-source theorem. -/
noncomputable def thinnedGraph {q r} (X : ShenMinimumOrder.Source q r) : CH.Digraph :=
  (ShenCycleSuccessor.regular_source X).choose.D

theorem source_thinned_sub {q r} (X : ShenMinimumOrder.Source q r) :
    ∀ a b, thinnedGraph X a b = true → X.D a b = true :=
  (ShenCycleSuccessor.regular_source X).choose_spec.2.2

theorem source_thinned_regular {q r} (X : ShenMinimumOrder.Source q r) :
    OutEq r (thinnedGraph X) X.V := by
  have cert := (ShenCycleSuccessor.regular_source X).choose_spec
  exact cert.1 ▸ cert.2.1

theorem source_thinned_free {q r} (X : ShenMinimumOrder.Source q r) : QFree (thinnedGraph X) X.V q :=
  qfree_sub (source_thinned_sub X) X.free

theorem model_free {q m} (X : Model q m) : QFree X.D X.V q := X.free

theorem model_live {q m} (X : Model q m) : X.V.Nonempty := X.live

theorem bad_degree {p : Input} (bad : Bad p) :
    ∀ i ∈ range p.n, p.s ≤ (outN p.D (range p.n) i).card :=
  fun _ hi => Compose.FloorSix.out_card bad.degree (mem_range.mp hi)

theorem bad_degree_pos {p : Input} (bad : Bad p) : 0 < p.s := bad.degree_pos

theorem bad_live {p : Input} (bad : Bad p) : (range p.n).Nonempty := ⟨0, mem_range.mpr bad.order⟩

theorem bad_cutoff_three {p : Input} (bad : Bad p) : 3 ≤ cutoff p := (remaining_from_run p bad).1

theorem two_of_three {q : ℕ} (cut : 3 ≤ q) : 2 ≤ q := (by decide : 2 ≤ 3).trans cut

theorem one_of_two {q : ℕ} (cut : 2 ≤ q) : 1 ≤ q := (by decide : 1 ≤ 2).trans cut

theorem bad_free {p : Input} (bad : Bad p) : QFree p.D (range p.n) (cutoff p) :=
  qfree_of_noShort bad.loopless bad.missing

theorem bad_cover {p : Input} (bad : Bad p) : p.n ≤ cutoff p * p.s := (input_bounds p bad).2.2

theorem bad_below {p : Input} (bad : Bad p) : cutoff p < p.s := (subdiagonal_orders bad).below

theorem unpack_below {n r q} (orders : SubdiagonalOrders n r q) : q < r := orders.below

theorem unpack_packing {n r q a h} (orders : SubdiagonalOrders n r q) (hq : 2 ≤ q)
    (time : a * (h + 1) ≤ q) (size : n < a + 2 ^ h) : q^2 + (a+1)*(r-q) < n :=
  orders.packing a h hq time size

theorem source_below {q r} (X : ShenMinimumOrder.Source q r) (cap : X.V.card ≤ q * r) : q < r :=
  lt_of_not_ge fun diag => cap.not_gt (Results.above_diagonal_all diag X.D X.V X.nonempty X.degree X.free)

theorem source_cover {q r n} (X : ShenMinimumOrder.Source q r) (order : X.V.card ≤ n)
    (cap : n ≤ q * r) : X.V.card ≤ q*r := order.trans cap

theorem model_below {q m r} (X : Model q m) (deg : ∀ i ∈ X.V, r ≤ (outN X.D X.V i).card)
    (cap : X.V.card ≤ q * r) : q < r :=
  lt_of_not_ge fun diag => cap.not_gt (Results.above_diagonal_all diag X.D X.V X.live deg X.free)

theorem regular_lower {r D V} (reg : OutEq r D V) : ∀ i ∈ V, r ≤ (outN D V i).card :=
  fun i hi => (reg i hi).ge

theorem source_packing {q r a h} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q)
    (below : q < r) (time : a * (h + 1) ≤ q) (size : X.V.card < a + 2 ^ h) :
    q^2 + (a+1)*(r-q) < X.V.card := by
  simpa [pow_two] using RowPacking.iterated_order hq (by omega : 0 < q)
    (Results.noHost_of_le_cutoff (le_refl q)) time (r-q) X.free X.nonempty
    (fun x hx => by rw [show q + (r-q) = r by omega]; exact X.degree x hx) size

theorem bad_outdegree {p : Input} (bad : Bad p) :
    1 + Fisher.Growth.coefficient (2*(cutoff p/2)+1)*p.s ≤ (p.n : ℝ) := by
  exact le_of_not_gt (exclusion_from_run p bad .outGrowth)

theorem carrier_outdegree {q r D V} (hq : 2 ≤ q) (hr : 0 < r) (ne : Finset.Nonempty V)
    (free : QFree D V q) (degree : ∀ u ∈ V, r ≤ (outN D V u).card) :
    1 + Fisher.Growth.coefficient (2*(q/2)+1)*r ≤ (V.card : ℝ) :=
  (Fisher.Growth.qfree_outdegree_only hq hr ne free degree).1

/-- Restrict the cutoff to three on the existing carrier. -/
theorem three_free {D V q} (free : QFree D V q) (hq : 3 ≤ q) : QFree D V 3 :=
  free.mono_bound hq

theorem carrier_three_semidegree {D V q r t} (free : QFree D V q) (hq : 3 ≤ q)
    (ne : Finset.Nonempty V) (degree : ∀ u ∈ V, r ≤ (outN D V u).card)
    (incoming : ∀ u ∈ V, t ≤ (inN D V u).card) : 2*r+t < V.card := by
  obtain ⟨u,hu,h⟩ := Fisher.qfree_three_degree_vertex ne (free.mono_bound hq)
  have lo := degree u hu
  have li := incoming u hu
  omega

theorem subtype_noOutFork {D V} (fork : OutFork.NoOutFork D V) :
    ∀ i a b : V, D i a = true → D i b = true → a ≠ b → D a b = true ∨ D b a = true :=
  fun i a b ia ib ne => fork i i.2 a a.2 b b.2 (fun e => ne (Subtype.ext e)) ia ib

/-- Restrict the actual column price to this carrier, preserving its value. -/
theorem fisher_equalizer {D : CH.Digraph} {V : Finset ℕ} {q} {p : ℕ → ℚ} {c : ℚ}
    (cols : ∀ z ∈ V, col q D V p z = c) :
    Fisher.Equalized (Fisher.qLoad q (fun i j : V => D i j = true))
      (fun i : V => (p i : ℝ)) (c : ℝ) := by
  intro z _
  have hz : realCol q D V (fun i => (p i : ℝ)) z = (c : ℝ) := by
    rw [realCol_rat, cols z z.2]
  unfold realCol realInW at hz
  rw [← Finset.sum_coe_sort V (fun i => if D i z = true then (p i : ℝ) else 0)] at hz
  simpa only [Fisher.qLoad, Fisher.weight, Fisher.bit, mul_ite, mul_one, mul_zero] using hz

theorem fisher_simplex {V : Finset ℕ} {p : ℕ → ℚ} (pos : ∀ i ∈ V, 0 < p i)
    (unit : mass V p = 1) : (fun i : V => (p i : ℝ)) ∈ FiniteDual.simplex := by
  constructor
  · intro i
    change 0 ≤ (p i : ℝ)
    exact_mod_cast (pos i i.2).le
  · apply (Finset.sum_coe_sort V (fun i => (p i : ℝ))).trans
    unfold mass at unit
    exact_mod_cast unit

theorem fisher_positive {V : Finset ℕ} {p : ℕ → ℚ} (pos : ∀ i ∈ V, 0 < p i) :
    ∀ i : V, (0 : ℝ) < p i := fun i => by exact_mod_cast pos i i.2

/-- The cone inequalities use the actual full-support price and its value, on this carrier. -/
private theorem inverse_bounds {q D V} {p : ℕ → ℚ} {c : ℚ} (hq : 2 ≤ q) (ne : Finset.Nonempty V)
    (cols : ∀ i ∈ V, col q D V p i = c) (high : 1 < c)
    (pos : ∀ i ∈ V, 0 < p i) (unit : mass V p = 1) :
    let x := (Fisher.qCostMatrix q (fun i j : V => D i j = true))⁻¹.mulVec (fun _ => 1)
    (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  apply (Fisher.q_bad_equalizer_iff_inverse q hq _).mp
  exact ⟨_, fisher_simplex pos unit, fisher_positive pos, (c : ℝ), by exact_mod_cast high,
    fun i => fisher_equalizer cols i (fisher_positive pos i)⟩

theorem inverse_row_positive {q D V} {p : ℕ → ℚ} {c : ℚ} (hq : 2 ≤ q) (ne : Finset.Nonempty V)
    (cols : ∀ i ∈ V, col q D V p i = c) (high : 1 < c)
    (pos : ∀ i ∈ V, 0 < p i) (unit : mass V p = 1) :
    ∀ i, 0 < (Fisher.qCostMatrix q (fun i j : V => D i j = true))⁻¹.mulVec (fun _ => 1) i :=
  (inverse_bounds hq ne cols high pos unit).1

theorem inverse_mass_lt_one {q D V} {p : ℕ → ℚ} {c : ℚ} (hq : 2 ≤ q) (ne : Finset.Nonempty V)
    (cols : ∀ i ∈ V, col q D V p i = c) (high : 1 < c)
    (pos : ∀ i ∈ V, 0 < p i) (unit : mass V p = 1) :
    ∑ i, (Fisher.qCostMatrix q (fun i j : V => D i j = true))⁻¹.mulVec (fun _ => 1) i < 1 :=
  (inverse_bounds hq ne cols high pos unit).2

theorem carrier_weighted_growth {q D V} {w : ℕ → ℚ} (hq : 3 ≤ q) (ne : Finset.Nonempty V)
    (free : QFree D V q) (pos : ∀ i ∈ V, 0 < w i) :
    ∃ u ∈ V, Fisher.Growth.coefficient q * (∑ i ∈ outN D V u, (w i : ℝ)) ≤
      ∑ i ∈ (ball D V u (q-1)).erase u, (w i : ℝ) :=
  Fisher.Growth.qfree_weighted_growth hq ne free _ (fun i hi => by exact_mod_cast (pos i hi).le)

theorem model_weighted_growth {q m} (X : Model q m) (hq : 3 ≤ q) :
    ∃ u ∈ X.V, Fisher.Growth.coefficient q * (∑ i ∈ outN X.D X.V u, (X.weights i : ℝ)) ≤
      ∑ i ∈ (ball X.D X.V u (q-1)).erase u, (X.weights i : ℝ) :=
  Fisher.Growth.qfree_weighted_growth hq X.live X.free _ (by intros; positivity)

theorem model_modular_false {q m} (X : Model q m) (hq : 1 ≤ q)
    (small : SmallerSmallRow q X.V.card) (clusters : CHRootExclusions.ModularClusters X.D X.V) : False :=
  (ClusterNonModularity.smallRow_of_modular_clusters_and_twin_sinks hq small X.free clusters).no_strict
    X.live _ (fun _ _ => Nat.cast_nonneg _) X.strict

theorem strict_smallRow_false {q D V} {w : ℕ → ℚ} (small : SmallRow q D V) (live : V.Nonempty)
    (pos : ∀ i ∈ V, 0 < w i) (high : ∀ i ∈ V, mass V w < row q D V w i) : False :=
  small.no_strict live w (fun i hi => (pos i hi).le) high

theorem semidegree_false {q r D V} (hq : 3 ≤ q) (ne : Finset.Nonempty V) (free : QFree D V q)
    (outgoing : ∀ i ∈ V, r ≤ (outN D V i).card) (incoming : ∀ i ∈ V, r ≤ (inN D V i).card)
    (tooSmall : (V.card : ℝ) < 1 + (Fisher.Growth.coefficient q + 1) * r) : False := by
  have bound := CHRootExclusions.growth_order hq ne free outgoing incoming
  linarith only [bound,tooSmall]

theorem bad_noOutFork_false {p : Input} (bad : Bad p) (fork : OutFork.NoOutFork p.D (range p.n)) : False :=
  exclusion_from_run p bad .noOutFork fork

theorem bad_noInFork_false {p : Input} (bad : Bad p)
    (fork : OutFork.NoOutFork (fun i j => p.D j i) (range p.n)) : False :=
  exclusion_from_run p bad .noInFork fork

theorem bad_cubic_false {p : Input} (bad : Bad p) (wide : p.s ≤ cutoff p)
    (cube : 43 * p.s ^ 2 < (cutoff p) ^ 3) : False := exclusion_from_run p bad .pairCubic ⟨wide,cube⟩

/-- Retain the incoming degree at the very vertex supplied by the minimax bound. -/
theorem regular_degree_vertex {q r D V u} (reg : OutEq r D V) (hu : u ∈ V)
    (bound : 1 + Fisher.Growth.coefficient q * (outN D V u).card + (inN D V u).card ≤ (V.card : ℝ)) :
    1 + Fisher.Growth.coefficient q*r + (inN D V u).card ≤ (V.card : ℝ) := by
  rw [← reg u hu]
  exact bound

/-- Transfer a finite interval density certificate to the same labelled finite carrier. -/
theorem density_order {k q a b r : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (certificate : ∀ {n r : ℕ} (G : CH.Digraph), 0 < n → CH.Loopless G n →
      CH.MinOutdegreeAtLeast G n r → a * n ≤ b * r → CH.HasDirectedCycleAtMost G n k)
    (hk : 1 ≤ k) (cut : k ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : b*r < a*V.card := by
  obtain ⟨G, loopless, minDegree, hf⟩ := LeanCH.AboveDiagonal.range_host_of_qfree
    (hk.trans cut) free degree
  exact lt_of_not_ge fun fit => LeanCH.AboveDiagonal.noShort_of_qfree (hf.mono_bound cut)
    (certificate G (card_pos.mpr ne) loopless minDegree fit)

theorem bad_density_three {p : Input} (bad : Bad p) (cut : 3 ≤ cutoff p) :
    49*p.s < 17*p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .densityThree ⟨cut, fit⟩

theorem carrier_density_three {q r D V} (cut : 3 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 49 * r < 17 * V.card :=
  density_order (fun G hn hl hd fit => FlagSOS.triangle_17_50 G hn hl hd (by omega))
    (by decide) cut free ne degree

theorem bad_density_five_flag {p : Input} (bad : Bad p) (cut : 3 ≤ cutoff p) :
    500 * p.s < 171 * p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .fiveTriangle ⟨cut, fit⟩

theorem carrier_density_five_flag {q r D V} (cut : 3 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 500 * r < 171 * V.card :=
  density_order (fun G hn hl hd fit => FlagSOS.triangle_17_50 G hn hl hd (by omega))
    (by decide) cut free ne degree

theorem bad_density_four {p : Input} (bad : Bad p) (cut : 4 ≤ cutoff p) :
    80*p.s < 21*p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .densityFour ⟨cut, fit⟩

theorem carrier_density_four {q r D V} (cut : 4 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 80*r < 21*V.card :=
  density_order (@Results.ch_q4_21_80) (by decide) cut free ne degree

theorem bad_density_five {p : Input} (bad : Bad p) (cut : 5 ≤ cutoff p) :
    200*p.s < 43*p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .densityFive ⟨cut, fit⟩

theorem carrier_density_five {q r D V} (cut : 5 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 200*r < 43*V.card :=
  density_order (@Results.ch_q5_43_200) (by decide) cut free ne degree

theorem bad_density_six {p : Input} (bad : Bad p) (cut : 6 ≤ cutoff p) :
    50*p.s < 9*p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .densitySix ⟨cut, fit⟩

theorem carrier_density_six {q r D V} (cut : 6 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 50*r < 9*V.card :=
  density_order (@Results.ch_q6_9_50) (by decide) cut free ne degree

theorem bad_density_cdf {p : Input} (bad : Bad p) (cut : 3 ≤ cutoff p) :
    100000000 * p.s < 34665421 * p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .densityCdf ⟨cut, fit⟩

theorem carrier_density_cdf {q r D V} (cut : 3 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 100000000 * r < 34665421 * V.card :=
  density_order (fun G hn hl hd fit => FlagSOS.triangle_17_50 G hn hl hd (by omega))
    (by decide) cut free ne degree

theorem bad_density_cdf_variance {p : Input} (bad : Bad p) (cut : 3 ≤ cutoff p) :
    250000 * p.s < 86659 * p.n := lt_of_not_ge fun fit => exclusion_from_run p bad .densityCdfVariance ⟨cut, fit⟩

theorem carrier_density_cdf_variance {q r D V} (cut : 3 ≤ q) (free : QFree D V q) (ne : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) : 250000 * r < 86659 * V.card :=
  density_order (fun G hn hl hd fit => FlagSOS.triangle_17_50 G hn hl hd (by omega))
    (by decide) cut free ne degree

open Function Closure Closure.PairedFamilyLoop Closure.RawRepairAlternative
  Closure.FirstPacketBarrier Closure.MarkedCyclePeeling

theorem repair_join {F : Closure.MarkedCyclePeeling.Family} {go : State F → State F} {P : State F → Prop}
    (marks : ∀ s, previous (go s) = current s ∧ P s) : ∀ s, previous (go s) = current s :=
  fun s => (marks s).1

theorem orbit_sat {q D V} {F : Closure.MarkedCyclePeeling.Family} {go : State F → State F} {P : periodicPts go → Prop}
    (geometry : ∀ a : periodicPts go, BRsub.Sat q (graph D F) (V \ gone a.val) ∧ P a) :
    ∀ a : periodicPts go, BRsub.Sat q (graph D F) (V \ gone a.val) := fun a => (geometry a).1

theorem flat_defect_omissions {q m} (X : Model q m) {F : Closure.MarkedCyclePeeling.Family} {go : State F → State F}
    (hq : 1 ≤ q) (join : ∀ s, previous (go s) = current s)
    (sat : ∀ a : periodicPts go, BRsub.Sat q (graph X.D F) (X.V \ gone a.val)) :
    ∀ a : periodicPts go, FlatDefectCollapse.defectVerts X.D (graph X.D F) X.V ⊆ gone a.val ∪ gone (go a.val) :=
  fun a => (FlatDefectCollapse.defectVerts_in_middle_block X hq go join sat a).1

theorem repair_slack_row {q m} (X : Model q m) {F : Closure.MarkedCyclePeeling.Family} {s : State F}
    {raw : State F → ℕ → ℝ} {P : State F → Prop} {w : ℕ → ℚ} {c : ℚ} {b : ℕ}
    (cycles : ∀ {M}, M ∈ F → ShenCycleSuccessor.Cycle (graph X.D F) X.V q M)
    (children : ∀ a, RealDual q (graph X.D F) (X.V \ gone a) 1 (raw a) ∧ P a)
    (pos : ∀ i ∈ X.V, 0 < w i) (unit : mass X.V w = 1)
    (rows : ∀ i ∈ X.V, row q (graph X.D F) X.V w i = c)
    (mem : b ∈ X.V \ gone s) (slack : realCol q (graph X.D F) (X.V \ gone s) (raw s) b < 1) :
    ∃ u ∈ X.V \ gone s, ((c : ℝ)-1) + realMass (gone s) (fun i => (w i : ℝ)) +
      (1 - realCol q (graph X.D F) (X.V \ gone s) (raw s) b) * w b ≤
      (q : ℝ) * realOutW (graph X.D F) (gone s) (fun i => (w i : ℝ)) u := by
  have sub : gone s ⊆ X.V := Finset.sdiff_subset.trans
    (cycles (Finset.mem_product.mp (Finset.mem_filter.mp s.property).1).1).sub
  exact EntryAndSlackDefect.slack_child_E_heavy_row sub
    (fun i hi => by exact_mod_cast (pos i hi).le) (by rw [realMass_rat, unit]; norm_num)
    (fun i hi => by rw [realRow_rat, rows i hi]) (children s).1 mem slack

end LeanCH.BR.CatalogSync
