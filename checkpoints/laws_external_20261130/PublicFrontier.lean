import checkpoints.laws_external_20261130.results.ext_p1_peak_floor
import checkpoints.laws_external_20261130.results.ext_p1_one_unit
import checkpoints.laws_external_20261130.results.ext_residual
import checkpoints.laws_external_20261130.results.ext_cover_pair_region
import checkpoints.laws_external_20261130.results.ext_odd_allowance

/-!
# Half-depth layer laws, the residual test, covers and the odd allowance

Throughout, `D` is a digraph, `V` a vertex set with no closed walk of length `1..q`
inside it (`QFree D V q`) and every out-degree inside `V` at least `r`. `bfs D V u i`
is the `i`-th BFS layer from `u` and `puncture D V u j` the ball of radius `j`
without `u`. All statements are generic in `q`, `r` and the other parameters.

* `two_unit_half_depth`: if the first layer has exactly `r` vertices and the layers
  before radius `K ≤ ⌈q/2⌉` exceed `r` by at most two vertices in total, then no
  layer up to `K` has fewer than `r` vertices (`r ≥ 10`, `q ≥ r + 3`).
* `one_unit_half_depth`: the same with one excess vertex, on the strip
  `r + 1 ≤ q ≤ 2r − 6`.
* `quarter_budget_half_depth`, `peak_before_failure`: the same with any budget
  `X ≤ r/4`; equivalently, a punctured ball below `r·K` at radius `K` is preceded
  by a ball more than `X` above `r·j`. `peak_before_failure_general` is the form
  with an explicit triangular parameter `C`.
* `level_of_no_residual`: `ExtResidual.Residual q r k` is a decidable predicate on
  width vectors; if no vector satisfies it, every punctured ball of radius `k + 2`
  reaches `r·(k + 2)`, given the earlier floors on `r`-out-regular graphs.
* `order_of_winding`: an `M`-sheeted voltage cover with no short closed lift gives
  `|V| > q·r` whenever `r + 32 ≤ M·q`.
* `odd_region_order`: at odd `q`, the decidable condition `ExtOddAllowance.Region q r`
  implies `|V| > q·r`.
-/

namespace LeanCH.Results

open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.ExtTightDipAndWindow
  LeanCH.BR.ExtMarkedPuncture

theorem two_unit_half_depth {D : CH.Digraph} {V : Finset ℕ} {u q r K : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 10 ≤ r) (slack : r + 3 ≤ q) (half : K ≤ q - q / 2)
    (root : (bfs D V u 1).card = r)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ 2) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  ExtP1BoundedMass.two_units_half_all free hu degree hr slack half root mass

theorem one_unit_half_depth {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r + 1 ≤ q) (strip : q ≤ 2 * r - 6) (half : k ≤ q - q / 2)
    (root : (bfs D V u 1).card = r)
    (mass : (∑ j ∈ Icc 1 (k - 1), ((bfs D V u j).card - r)) ≤ 1) :
    ∀ i, 1 ≤ i → i ≤ k → r ≤ (bfs D V u i).card :=
  ExtP1OneRise.one_positive_no_dip free hu degree r10 rq strip half root mass

theorem quarter_budget_half_depth {D : CH.Digraph} {V : Finset ℕ} {u q r K X : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 32 ≤ r) (x2 : 2 ≤ X) (size : 4 * X ≤ r) (long : r + 2 * X ≤ q + 1)
    (half : K ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  ExtP1Peak.no_dip_half_quarter_budget free hu degree hr x2 size long half root mass

theorem peak_before_failure {D : CH.Digraph} {V : Finset ℕ} {u q r K X : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 32 ≤ r) (x2 : 2 ≤ X) (size : 4 * X ≤ r) (long : r + 2 * X ≤ q + 1)
    (half : K ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (miss : (puncture D V u K).card < r * K) :
    ∃ j, j < K ∧ r * j + X < (puncture D V u j).card :=
  ExtP1Peak.peak_at_failure_half free hu degree hr x2 size long half root miss

theorem peak_before_failure_general {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C + 2 * X ≤ q)
    (miss : (puncture D V u K).card < r * K) :
    ∃ j, j < K ∧ r * j + X < (puncture D V u j).card :=
  ExtP1Peak.peak_at_failure free hu degree r3 root time tri fit slack long clock miss

example (q r k : ℕ) (ws : List ℕ) : Decidable (ExtResidual.Residual q r k ws) := inferInstance

theorem level_of_no_residual {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ}
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6) (half : k + 2 ≤ q - q / 2)
    (none : ∀ ws, ¬ ExtResidual.Residual q r k ws)
    (prior : ∀ F : CH.Digraph, QFree F V q → (∀ v ∈ V, (outN F V v).card = r) →
      ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture F V v j).card)
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ∀ u ∈ V, r * (k + 2) ≤ (puncture D V u (k + 2)).card :=
  ExtResidual.level_of_no_residual r2 rq strip half none prior free deg

theorem order_of_winding {D : CH.Digraph} {V : Finset ℕ} {M q r : ℕ}
    (sheets : 0 < M) (nonempty : V.Nonempty) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wind : ExtCover.Windable D V M q) (range : r + 32 ≤ M * q) : q * r < V.card :=
  ExtCoverPairRegion.order_of_winding sheets nonempty degree wind range

example (q r : ℕ) : Decidable (ExtOddAllowance.Region q r) := inferInstance

theorem odd_region_order {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (odd : q % 2 = 1)
    (cert : ExtOddAllowance.Region q r)
    (D : CH.Digraph) (V : Finset ℕ) (ne : V.Nonempty)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (free : QFree D V q) :
    q * r < V.card :=
  ExtOddAllowance.ch_of_odd_region r2 rq odd cert D V ne degree free

end LeanCH.Results

/-- info: 'LeanCH.Results.two_unit_half_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_unit_half_depth
/-- info: 'LeanCH.Results.one_unit_half_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.one_unit_half_depth
/-- info: 'LeanCH.Results.quarter_budget_half_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.quarter_budget_half_depth
/-- info: 'LeanCH.Results.peak_before_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.peak_before_failure
/-- info: 'LeanCH.Results.peak_before_failure_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.peak_before_failure_general
/-- info: 'LeanCH.Results.level_of_no_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.level_of_no_residual
/-- info: 'LeanCH.Results.order_of_winding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.order_of_winding
/-- info: 'LeanCH.Results.odd_region_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.odd_region_order
