import checkpoints.shen_extension.CoverageRules
import checkpoints.shen_extension.DegreeNineReach

namespace LeanCH.Results

open BR CHRuleCatalog ProjectedQuotaTransfer

/-- The Caccetta–Häggkvist cycle bound for every positive order at degrees one through eight. -/
theorem degree_one_to_eight {n r : ℕ} (D : CH.Digraph) (order : 0 < n)
    (positive : 1 ≤ r) (upper : r ≤ 8) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have bad : Bad ⟨n, r, D⟩ := ⟨order, positive, loopless, degree, missing⟩
  have lower : 9 ≤ r := replay_completed_floor bad
  omega

/-- The same shared-bank rule gives the four-cycle bound at each of the two advertised orders. -/
theorem degree_nine_at_34_or_35 {n : ℕ} (D : CH.Digraph) (size : n = 34 ∨ n = 35)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 9) :
    CH.HasDirectedCycleAtMost D n 4 := by
  have q : CH.ceilDiv n 9 = 4 := by rcases size with h | h <;> subst n <;> decide
  by_contra missing
  have bad : Bad ⟨n, 9, D⟩ :=
    ⟨by change 0 < n; omega, by change 0 < 9; decide, loopless, degree,
      by simpa [cutoff, q] using missing⟩
  apply SharedBankOrderTransfer.from_prefix bad
  change SharedBankOrderTransfer.Window n 9 (CH.ceilDiv n 9) projectionFloor
  rw [q]
  rcases size with h | h <;> subst n <;> decide

/-- One order above the quota window. At a degree `r` whose lower degrees are all closed, with
cutoff `q = ⌈n/r⌉` at least `r`, every order `n ≤ q (r - 1) + 2` has a cycle of length at most `q`.
On `q (r - 1) + 2` vertices every two would need a common parent, and the rows hold too few pairs
of heads. The projection certificate supplies all degrees below `projectionFloor`. -/
theorem cutoff_at_least_degree {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (two : 2 ≤ r)
    (closed : r ≤ projectionFloor) (wide : r ≤ CH.ceilDiv n r)
    (size : n ≤ CH.ceilDiv n r * (r - 1) + 2) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have bad : Bad ⟨n, r, D⟩ := ⟨order, by change 0 < r; omega, loopless, degree, missing⟩
  apply WideQuotaWindow.from_prefix bad
  change WideQuotaWindow.Window n r (CH.ceilDiv n r) projectionFloor
  refine ⟨r, Finset.mem_Icc.mpr ⟨two, le_min wide le_rfl⟩, closed, le_rfl, le_rfl, ?_⟩
  omega

/-- The two wide orders supplied by the projection certificate at degree `projectionFloor`. -/
theorem first_open_degree_at_wide_orders {n : ℕ} (D : CH.Digraph)
    (size : n = projectionFloor * (projectionFloor - 1) + 2 ∨ n = projectionFloor * projectionFloor + 1)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n projectionFloor) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n projectionFloor) := by
  rcases size with h | h <;> subst n <;>
    exact cutoff_at_least_degree D (by decide) (by decide) le_rfl (by decide) (by decide)
      loopless degree

/-- info: 'LeanCH.Results.cutoff_at_least_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_at_least_degree
/-- info: 'LeanCH.Results.first_open_degree_at_wide_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_open_degree_at_wide_orders

/-- Every order and degree whose coverage-map cell is nonzero satisfies the
bound. The cell is a decidable condition in free `n` and `r`: it names the
first generic window (deletion transfer, strip, bank, fragment or prefix
budget) that holds at `q = ⌈n/r⌉`. -/
theorem of_covered_cell {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (cell : CoverageRules.rule n r (CH.ceilDiv n r) ≠ 0) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  CoverageRules.ch_of_rule D order positive loopless degree cell

/-- Above the top strip `⌈n/r⌉ > 2r - 6` the bound holds at every degree `r`. -/
theorem above_top_strip {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (strip : 2 * r - 6 < CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have region := (remaining_from_run ⟨n, r, D⟩ ⟨order, positive, loopless, degree, missing⟩).2.2
  change 2*r-6 < cutoff ⟨n, r, D⟩ at strip
  dsimp only at region
  rcases region with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ <;> omega

/-- The collar rule on the row `r = q + 1`: a directed cycle of length at most `q` whenever
`n ≤ CollarRule.collarBound q` (loop collar, collar dip and the thin-root ledger). -/
theorem collar_row {n q : ℕ} (D : CH.Digraph) (order : 0 < n) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n (q + 1)) (small : n ≤ CollarRule.collarBound q) :
    CH.HasDirectedCycleAtMost D n q := by
  by_contra missing
  have free : BRq2.QFree D (Finset.range n) q := BRq2.qfree_of_noShort loopless missing
  have deg : ∀ v ∈ Finset.range n, q + 1 ≤ (BRq3.outN D (Finset.range n) v).card :=
    fun v hv => Compose.FloorSix.out_card degree (Finset.mem_range.mp hv)
  have := CollarRule.collarBound_sound free ⟨0, Finset.mem_range.mpr order⟩ deg
  rw [Finset.card_range] at this
  omega

/-- The flat rule on the row `r = q`: a directed cycle of length at most `q` whenever
`n ≤ FlatRule.flatBound q` (the flat dip at the cutoff in the seeded reach climb). -/
theorem flat_row {n q : ℕ} (D : CH.Digraph) (order : 0 < n) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n q) (small : n ≤ FlatRule.flatBound q) :
    CH.HasDirectedCycleAtMost D n q := by
  by_contra missing
  have free : BRq2.QFree D (Finset.range n) q := BRq2.qfree_of_noShort loopless missing
  have deg : ∀ v ∈ Finset.range n, q ≤ (BRq3.outN D (Finset.range n) v).card :=
    fun v hv => Compose.FloorSix.out_card degree (Finset.mem_range.mp hv)
  have := FlatRule.flatBound_sound free ⟨0, Finset.mem_range.mpr order⟩ deg
  rw [Finset.card_range] at this
  omega

/-- The tight rule on the row `r = q + 2`: a directed cycle of length at most `q` whenever
`n ≤ TightRule2.tightBound2 q` (the second collar with the floors of tight and loose roots). -/
theorem tight_row {n q : ℕ} (D : CH.Digraph) (order : 0 < n) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n (q + 2)) (small : n ≤ TightRule2.tightBound2 q) :
    CH.HasDirectedCycleAtMost D n q := by
  by_contra missing
  have free : BRq2.QFree D (Finset.range n) q := BRq2.qfree_of_noShort loopless missing
  have deg : ∀ v ∈ Finset.range n, q + 2 ≤ (BRq3.outN D (Finset.range n) v).card :=
    fun v hv => Compose.FloorSix.out_card degree (Finset.mem_range.mp hv)
  have := TightRule2.tightBound2_sound free ⟨0, Finset.mem_range.mpr order⟩ deg
  rw [Finset.card_range] at this
  omega

/-- The thin-root count at any degree `r`: a directed cycle of length at most `q` whenever
`n ≤ ThinRule.thinBound q r` (zero unless `4 ≤ q` and `r ≤ 2q - 1`). -/
theorem thin_row {n q r : ℕ} (D : CH.Digraph) (order : 0 < n) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) (small : n ≤ ThinRule.thinBound q r) :
    CH.HasDirectedCycleAtMost D n q := by
  by_contra missing
  have free : BRq2.QFree D (Finset.range n) q := BRq2.qfree_of_noShort loopless missing
  have deg : ∀ v ∈ Finset.range n, r ≤ (BRq3.outN D (Finset.range n) v).card :=
    fun v hv => Compose.FloorSix.out_card degree (Finset.mem_range.mp hv)
  have := ThinRule.thinBound_sound free ⟨0, Finset.mem_range.mpr order⟩ deg
  rw [Finset.card_range] at this
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
/-- Outdegree nine, every order: one instantiation of
`of_covered_cell` (orders up to 108, checked cell by cell) and `above_top_strip`. The seeded
reach bound and the collar, flat, tight and thin bounds enter the cell check as the literals
`DegreeNineReach.nineReach`, `DegreeNineReach.nineCollar`, `DegreeNineReach.nineFlat`,
`DegreeNineReach.nineTight`, `DegreeNineReach.nineThin`, proved lower bounds
(`CoverageRules.rule_ne_zero`). -/
theorem degree_nine {n : ℕ} (D : CH.Digraph) (order : 0 < n)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 9) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n 9) := by
  by_cases small : n < 109
  · -- The cheap cells first, so that rules 1–32 are evaluated only where none of them applies.
    have cells : ∀ m < 109, 0 < m →
        CoverageRules.collarCell (DegreeNineReach.nineCollar (CH.ceilDiv m 9)) m 9
            (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.flatCell (DegreeNineReach.nineFlat (CH.ceilDiv m 9)) m 9
            (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.tightCell (DegreeNineReach.nineTight (CH.ceilDiv m 9)) m 9
            (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.thinCell (DegreeNineReach.nineThin (CH.ceilDiv m 9)) m 9
            (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.nineFiveCell m 9 (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.nineSixCell m 9 (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.nineFiftyFourCell m 9 (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.nineSixtyTwoCell m 9 (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.nineSeventyTwoCell m 9 (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.nineSixtyThreeCell m 9 (CH.ceilDiv m 9) ≠ 0 ∨
          CoverageRules.ruleWith (DegreeNineReach.nineReach (CH.ceilDiv m 9)) 0 0 m 9
            (CH.ceilDiv m 9) ≠ 0 := by decide +kernel
    exact of_covered_cell D order (by decide) loopless degree
      (CoverageRules.rule_ne_zero (DegreeNineReach.nineReach_le _) (Nat.zero_le _)
        (Nat.zero_le _) (DegreeNineReach.nineCollar_le _) (DegreeNineReach.nineFlat_le _)
        (DegreeNineReach.nineTight_le _) (DegreeNineReach.nineThin_le _)
        (by
          rcases cells n small order with c | c | c | c | c | c | c | c | c | c | c
          exacts [.inr (.inl c), .inr (.inr (.inl c)), .inr (.inr (.inr (.inl c))),
            .inr (.inr (.inr (.inr (.inl c)))), .inr (.inr (.inr (.inr (.inr (.inl c))))),
            .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))),
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))),
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))),
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))))),
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c))))))))), .inl c]))
  · exact above_top_strip D order (by decide) loopless degree (by unfold CH.ceilDiv; omega)

/-- The Caccetta–Häggkvist cycle bound for every positive order at degrees one through nine. -/
theorem degree_one_to_nine {n r : ℕ} (D : CH.Digraph) (order : 0 < n)
    (positive : 1 ≤ r) (upper : r ≤ 9) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  rcases Nat.lt_or_ge r 9 with low | high
  · exact degree_one_to_eight D order positive (by omega) loopless degree
  · obtain rfl : r = 9 := by omega
    exact degree_nine D order loopless degree

/-! ### Laws from the degree-nine proof, for every cutoff `q`

`QFree D V q`: the digraph `D` on the vertex set `V` has no directed cycle of length at most `q`.
`outN D V v` is the out-neighbourhood of `v` in `V`, `ball D V v i` the vertices within `i`
steps of `v` (with `v`), and `layer D V i v` those at distance exactly `i`. -/

section Laws
open Finset BRq2 BRq3
open DotTwoPassShellTransport (layer)
open Supplier54 (zRows)

variable {D : CH.Digraph} {q : ℕ}

/-- **Fragment budget.** `F` has no cycle of length at most `q`, every vertex keeps `2 + t`
out-neighbours and those of `Fs` have exactly `r`. For radii `i, j ≥ 3` with `i + j ≤ q`:
`|F|·(2(i+j) + 2t) + 2·|Fs|·(r + 3 − (i+j)) ≤ |F|·(|F| − 1)`. -/
theorem fragment_budget {F Fs : Finset ℕ} {t r i j : ℕ} (free : QFree D F q)
    (deg : ∀ v ∈ F, 2 + t ≤ (outN D F v).card) (FsF : Fs ⊆ F)
    (full : ∀ x ∈ Fs, (outN D F x).card = r) (hr : r + 2 ≤ 2 * q) (hN : r + 1 + t ≤ F.card)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hij : i + j ≤ q) :
    F.card * (2 * (i + j) + 2 * t) + 2 * Fs.card * (r + 3 - (i + j)) ≤
      F.card * (F.card - 1) :=
  FragmentBudget.fragment_budget free deg FsF full hr hN hi hj hij

/-- **Full row.** In the same setting with `r + 5 ≤ 2q`, a vertex with exactly `r`
out-neighbours reaches at least `r + 5 + t` other vertices within `i` steps, for every `i ≥ 4`. -/
theorem full_row {F : Finset ℕ} {t r i : ℕ} (free : QFree D F q) (hi4 : 4 ≤ i)
    (hr : r + 5 ≤ 2 * q) (hN : r + 1 + t ≤ F.card)
    (deg : ∀ v ∈ F, 2 + t ≤ (outN D F v).card) {x : ℕ} (hx : x ∈ F)
    (full : (outN D F x).card = r) : r + 5 + t ≤ ((ball D F x i).erase x).card :=
  FullRow.full_row free hi4 hr hN deg hx full

/-- **Equal layers.** Two vertices with the same layer `j`, `2j ≤ q + 2`, the second within `q`
steps of the first: the `(j-1)`-ball of the second lies inside that of the first, without the
first vertex. -/
theorem equal_layers {V : Finset ℕ} {u v j : ℕ} (free : QFree D V q) (hu : u ∈ V) (hv : v ∈ V)
    (ne : u ≠ v) (hj : 1 ≤ j) (hjq : 2 * j ≤ q + 2) (same : layer D V j u = layer D V j v)
    (near : v ∈ ball D V u q) : ball D V v (j - 1) ⊆ (ball D V u (j - 1)).erase u :=
  EqualLayers.equal_layer_ball free hu hv ne hj hjq same near

/-- **Two suppliers on the row `r = q + 3`, `q ≥ 6`.** Out-degree `q + 3` everywhere and a
vertex `u` with layers two and three of sizes `q + 3` and `q + 2`. Then at least two vertices
that point to all of layer three, with one further out-neighbour that does the same
(`Supplier54.zRows`), have more than `3(q + 3)` vertices in their three-ball. -/
theorem supplier_row {V : Finset ℕ} {u : ℕ} (free : QFree D V q) (hq : 6 ≤ q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hu : u ∈ V)
    (two : (layer D V 2 u).card = q + 3) (three : (layer D V 3 u).card = q + 2) :
    2 ≤ ((zRows D V (layer D V 3 u)).filter
      (fun s => 3 * (q + 3) + 1 ≤ (ball D V s 3).card)).card :=
  AncestorRow.fat_supplier_row free hq reg hu two three

/-- **A layer profile that cannot occur on the row `r = q + 1`, `q ≥ 8`.** Out-degree `q + 1`
everywhere: no vertex has layers two, three and four of sizes `q + 2`, `q` and `q`. -/
theorem layer_profile_row {V : Finset ℕ} {u : ℕ} (free : QFree D V q) (hq : 8 ≤ q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) (hu : u ∈ V) :
    ¬ ((layer D V 2 u).card = q + 2 ∧ (layer D V 3 u).card = q ∧
      (layer D V 4 u).card = q) :=
  fun ⟨two, three, four⟩ => Profiles72.profileII free hq reg hu two three four

end Laws

/-- info: 'LeanCH.Results.fragment_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fragment_budget
/-- info: 'LeanCH.Results.full_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_row
/-- info: 'LeanCH.Results.equal_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equal_layers
/-- info: 'LeanCH.Results.supplier_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supplier_row
/-- info: 'LeanCH.Results.layer_profile_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layer_profile_row
/-- info: 'LeanCH.Results.above_top_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms above_top_strip
/-- info: 'LeanCH.Results.collar_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collar_row
/-- info: 'LeanCH.Results.flat_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flat_row
/-- info: 'LeanCH.Results.tight_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tight_row
/-- info: 'LeanCH.Results.thin_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_row
/-- info: 'LeanCH.Results.degree_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_nine
/-- info: 'LeanCH.Results.degree_one_to_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_one_to_nine
/-- info: 'LeanCH.Results.of_covered_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_covered_cell
/-- info: 'LeanCH.Results.degree_one_to_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_one_to_eight
/-- info: 'LeanCH.Results.degree_nine_at_34_or_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_nine_at_34_or_35

end LeanCH.Results
