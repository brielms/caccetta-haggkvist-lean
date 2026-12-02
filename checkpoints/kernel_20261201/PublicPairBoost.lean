import checkpoints.kernel_20261201.kn_PairBoost

/-!
# Public Core-Surplus Boosted Pair-Count Theorems (`PublicPairBoost.lean`)

Exposes the tightened strip-frontier CH theorems (generic in free `n, r, q`) in `LeanCH.Results`
using the repo's exact `CH.HasDirectedCycleAtMost` / `CH.MinOutdegreeAtLeast` / `CH.ceilDiv`
definitions, with `#guard_msgs` axiom checks:

- `cubic_region_80`: `r ≤ ⌈n/r⌉ ∧ 80 * r² < ⌈n/r⌉³` (slashing `231 → 80`)
- `from_degree_80`: `80 ≤ r ∧ r ≤ ⌈n/r⌉` (`n ≥ r² - r + 1`, slashing `232 → 80`)
- `above_diagonal_10`: `r + 10 ≤ ⌈n/r⌉` (`n ≥ r² + 9r + 1`, slashing `32 → 10`)
- `strip_frontier_80` & `strip_frontier_80_finite`: every remaining open case above the diagonal
  satisfies `r ≤ 79`, `q ≤ r + 9`, `q + 6 ≤ 2 * r`, and `q³ ≤ 80 * r²` (inside `Set.Iio 89 ×ˢ Set.Iio 80`,
  closing `4,450 / 4,988` open `(q, r)` cells = `89.2%` / `492,696` `(n, r)` orders for `r ≥ 10`).
- Also keeps the pure-polynomial 2-piece bounds `cubic_region_89`, `from_degree_90`,
  `above_diagonal_13`, `strip_frontier_90`, `strip_frontier_90_finite`.
-/

namespace LeanCH.Results

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

private theorem degree_in_range_boost {D : CH.Digraph} {n r : ℕ}
    (degree : CH.MinOutdegreeAtLeast D n r) : ∀ v ∈ range n, r ≤ (outN D (range n) v).card := by
  intro v hv
  obtain ⟨l, length, nodup, inside⟩ := degree v (mem_range.mp hv)
  have sub : l.toFinset ⊆ outN D (range n) v := by
    intro w hw
    obtain ⟨lt, edge⟩ := inside w (List.mem_toFinset.mp hw)
    simp only [outN, mem_filter, mem_range]
    exact ⟨lt, edge⟩
  calc r = l.toFinset.card := by rw [List.toFinset_card_of_nodup nodup, length]
    _ ≤ _ := card_le_card sub

private theorem cycle_of_degAt_boost {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (bound : ∀ (W : Finset ℕ), W.Nonempty → (∀ v ∈ W, r ≤ (outN D W v).card) →
      QFree D W (CH.ceilDiv n r) → CH.ceilDiv n r * r < W.card) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have large := bound (range n) (nonempty_range_iff.mpr (by omega))
    (degree_in_range_boost degree) (qfree_of_noShort loopless missing)
  rw [card_range] at large
  have cover : n ≤ CH.ceilDiv n r * r := by
    unfold CH.ceilDiv
    have := Nat.lt_div_mul_add (a := n + r - 1) positive
    omega
  omega

/-- **Cubic pair-count region with constant 80 (slashing `231 → 80`).**
With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 1`
has a directed cycle of length at most `q` whenever `r ≤ q` and `80 * r² < q³`. -/
theorem cubic_region_80 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) (cube : 80 * r ^ 2 < (CH.ceilDiv n r) ^ 3) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order positive loopless degree
    (LeanCH.Kernel.PairBoost.ch_cubic_80 row cube D)

/-- **Degree at least 80 (slashing `232 → 80`).**
With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 80`
has a directed cycle of length at most `q` whenever `r ≤ q`, i.e. whenever `n ≥ r² - r + 1`. -/
theorem from_degree_80 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (large : 80 ≤ r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order (by omega) loopless degree
    (LeanCH.Kernel.PairBoost.ch_from_80 large row D)

/-- **Every degree, 10 above the diagonal (slashing `32 → 10`).**
With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 1`
has a directed cycle of length at most `q` whenever `r + 10 ≤ q`, i.e. whenever `n ≥ r² + 9r + 1`. -/
theorem above_diagonal_10 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (gap : r + 10 ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order positive loopless degree
    (LeanCH.Kernel.PairBoost.ch_above_diagonal_10 gap D)

/-- **Sharp tightened open strip above the diagonal (`r ≤ 79, q ≤ r + 9, q³ ≤ 80 r²`).**
Closes `4,450 / 4,988` previously open `(q, r)` cells (`89.2%` / `492,696` `(n, r)` orders for `r ≥ 10`). -/
theorem strip_frontier_80 {q r : ℕ} (row : r ≤ q)
    (open_case : ∃ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty ∧
      (∀ v ∈ W, r ≤ (outN D W v).card) ∧ QFree D W q ∧ W.card ≤ q * r) :
    r ≤ 79 ∧ q ≤ r + 9 ∧ q + 6 ≤ 2 * r ∧ ¬ (80 * r ^ 2 < q ^ 3) :=
  LeanCH.Kernel.PairBoost.strip_frontier_80 row (fun closed => by
    obtain ⟨D, W, ne, degree, free, small⟩ := open_case
    have := closed D W ne degree free
    omega)

/-- **Finitely many open cases above the diagonal (shrunk to `q < 89, r < 80`).** -/
theorem strip_frontier_80_finite :
    {p : ℕ × ℕ | p.2 ≤ p.1 ∧ ∃ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty ∧
      (∀ v ∈ W, p.2 ≤ (outN D W v).card) ∧ QFree D W p.1 ∧ W.card ≤ p.1 * p.2} ⊆
      Set.Iio 89 ×ˢ Set.Iio 80 := by
  intro p ⟨row, open_case⟩
  have bounds := strip_frontier_80 row open_case
  exact ⟨show p.1 < 89 by omega, show p.2 < 80 by omega⟩

/-- **Cubic pair-count region with constant 89 (pure 2-piece polynomial certificate).** -/
theorem cubic_region_89 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) (cube : 89 * r ^ 2 < (CH.ceilDiv n r) ^ 3) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order positive loopless degree
    (LeanCH.Kernel.PairBoost.ch_cubic_89 row cube D)

/-- **Degree at least 90 (pure 2-piece polynomial certificate).** -/
theorem from_degree_90 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (large : 90 ≤ r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order (by omega) loopless degree
    (LeanCH.Kernel.PairBoost.ch_from_90 large row D)

/-- **Every degree, 13 above the diagonal (pure 2-piece polynomial certificate).** -/
theorem above_diagonal_13 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (gap : r + 13 ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order positive loopless degree
    (LeanCH.Kernel.PairBoost.ch_above_diagonal_13 gap D)

/-- **Tightened open strip above the diagonal (`r ≤ 89, q ≤ r + 12`).** -/
theorem strip_frontier_90 {q r : ℕ} (row : r ≤ q)
    (open_case : ∃ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty ∧
      (∀ v ∈ W, r ≤ (outN D W v).card) ∧ QFree D W q ∧ W.card ≤ q * r) :
    r ≤ 89 ∧ q ≤ r + 12 ∧ q + 6 ≤ 2 * r ∧ ¬ (89 * r ^ 2 < q ^ 3) :=
  LeanCH.Kernel.PairBoost.strip_frontier_90 row (fun closed => by
    obtain ⟨D, W, ne, degree, free, small⟩ := open_case
    have := closed D W ne degree free
    omega)

/-- **Finitely many open cases above the diagonal (shrunk to `q < 102, r < 90`).** -/
theorem strip_frontier_90_finite :
    {p : ℕ × ℕ | p.2 ≤ p.1 ∧ ∃ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty ∧
      (∀ v ∈ W, p.2 ≤ (outN D W v).card) ∧ QFree D W p.1 ∧ W.card ≤ p.1 * p.2} ⊆
      Set.Iio 102 ×ˢ Set.Iio 90 := by
  intro p ⟨row, open_case⟩
  have bounds := strip_frontier_90 row open_case
  exact ⟨show p.1 < 102 by omega, show p.2 < 90 by omega⟩

end LeanCH.Results

/-- info: 'LeanCH.Results.cubic_region_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region_80
/-- info: 'LeanCH.Results.from_degree_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.from_degree_80
/-- info: 'LeanCH.Results.above_diagonal_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.above_diagonal_10
/-- info: 'LeanCH.Results.strip_frontier_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.strip_frontier_80
/-- info: 'LeanCH.Results.strip_frontier_80_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.strip_frontier_80_finite
/-- info: 'LeanCH.Results.cubic_region_89' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region_89
/-- info: 'LeanCH.Results.from_degree_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.from_degree_90
/-- info: 'LeanCH.Results.above_diagonal_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.above_diagonal_13
