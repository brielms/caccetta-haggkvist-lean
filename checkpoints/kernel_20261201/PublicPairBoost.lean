import checkpoints.kernel_20261201.kn_PairBoost

/-!
# Public Core-Surplus Boosted Pair-Count Theorems (`PublicPairBoost.lean`)

Exposes the tightened strip-frontier CH theorems (generic in free `n, r, q`) in `LeanCH.Results`
using the repo's exact `CH.HasDirectedCycleAtMost` / `CH.MinOutdegreeAtLeast` / `CH.ceilDiv`
definitions, with `#guard_msgs` axiom checks:

- `cubic_region_89`: `r ≤ ⌈n/r⌉ ∧ 89 * r² < ⌈n/r⌉³` (slashing `231 → 89`)
- `from_degree_90`: `90 ≤ r ∧ r ≤ ⌈n/r⌉` (`n ≥ r² - r + 1`, slashing `232 → 90`)
- `above_diagonal_13`: `r + 13 ≤ ⌈n/r⌉` (`n ≥ r² + 12r + 1`, slashing `32 → 13`)
- `strip_frontier_90` & `strip_frontier_90_finite`: every remaining open case above the diagonal
  satisfies `r ≤ 89`, `q ≤ r + 12`, `q + 6 ≤ 2 * r`, and `q³ ≤ 89 * r²` (inside `Set.Iio 102 ×ˢ Set.Iio 90`).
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

/-- **Cubic pair-count region with constant 89 (slashing `231 → 89`).**
With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 1`
has a directed cycle of length at most `q` whenever `r ≤ q` and `89 * r² < q³`. -/
theorem cubic_region_89 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) (cube : 89 * r ^ 2 < (CH.ceilDiv n r) ^ 3) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order positive loopless degree
    (LeanCH.Kernel.PairBoost.ch_cubic_89 row cube D)

/-- **Degree at least 90 (slashing `232 → 90`).**
With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 90`
has a directed cycle of length at most `q` whenever `r ≤ q`, i.e. whenever `n ≥ r² - r + 1`. -/
theorem from_degree_90 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (large : 90 ≤ r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order (by omega) loopless degree
    (LeanCH.Kernel.PairBoost.ch_from_90 large row D)

/-- **Every degree, 13 above the diagonal (slashing `32 → 13`).**
With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 1`
has a directed cycle of length at most `q` whenever `r + 13 ≤ q`, i.e. whenever `n ≥ r² + 12r + 1`. -/
theorem above_diagonal_13 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (gap : r + 13 ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt_boost D order positive loopless degree
    (LeanCH.Kernel.PairBoost.ch_above_diagonal_13 gap D)

/-- **Tightened open strip above the diagonal (`r ≤ 89, q ≤ r + 12`).**
Eliminates `3,852` previously open `(q, r)` pairs (`~425,000` `(n, r)` orders) above the diagonal. -/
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

/-- info: 'LeanCH.Results.cubic_region_89' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region_89
/-- info: 'LeanCH.Results.from_degree_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.from_degree_90
/-- info: 'LeanCH.Results.above_diagonal_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.above_diagonal_13
/-- info: 'LeanCH.Results.strip_frontier_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.strip_frontier_90
/-- info: 'LeanCH.Results.strip_frontier_90_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.strip_frontier_90_finite
