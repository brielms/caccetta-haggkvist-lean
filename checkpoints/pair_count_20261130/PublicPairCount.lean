import checkpoints.pair_count_20261130.ext_pair_order
import checkpoints.pair_count_20261130.ext_pair_constant

/-!
# The pair-count region

`ExtRowInduction.CHdegAt q r` says that a vertex set with no closed walk of length
`1..q` and every out-degree inside it at least `r` has more than `q·r` vertices.
The pair-count proofs give it when `r ≤ q` and one of: `231 r² < q³`
(`ExtPairConstant.ch_cubic_231`), `232 ≤ r` (`ExtPairOrder.ch_from_232`), or
`r + 32 ≤ q` (`ExtPairConstant.region_add_32`). An independent assembly of the
cubic case with constant 1024 is `ClaudePair2.pair_ch`.

The statements below unfold the definition: first on a vertex set `W`, then in the
conjecture's own form at the cutoff `q = ⌈n/r⌉`. In terms of `n`: `q ≥ r` is
`n ≥ r² - r + 1`, and `q ≥ r + 32` is `n ≥ r² + 31r + 1`.
-/

namespace LeanCH.Results

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- A set `W` with no closed walk of length `1..q` and every out-degree inside `W` at
least `r` has more than `q·r` vertices, when `r ≤ q` and `231 r² < q³`. -/
theorem cubic_region_set {q r : ℕ} (row : r ≤ q) (cube : 231*r^2 < q^3)
    (D : CH.Digraph) (W : Finset ℕ) (ne : W.Nonempty)
    (degree : ∀ v ∈ W, r ≤ (outN D W v).card) (free : QFree D W q) :
    q*r < W.card :=
  LeanCH.BR.ExtPairConstant.ch_cubic_231 row cube D W ne degree free

private theorem degree_in_range {D : CH.Digraph} {n r : ℕ}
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

/-- The vertex-set statement at `q = ⌈n/r⌉` gives the cycle bound on `n` vertices. -/
private theorem cycle_of_degAt {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (bound : ∀ (W : Finset ℕ), W.Nonempty → (∀ v ∈ W, r ≤ (outN D W v).card) →
      QFree D W (CH.ceilDiv n r) → CH.ceilDiv n r * r < W.card) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have large := bound (range n) (nonempty_range_iff.mpr (by omega))
    (degree_in_range degree) (qfree_of_noShort loopless missing)
  rw [card_range] at large
  have cover : n ≤ CH.ceilDiv n r * r := by
    unfold CH.ceilDiv
    have := Nat.lt_div_mul_add (a := n + r - 1) positive
    omega
  omega

/-- **Cubic pair-count region.** With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1`
vertices with minimum outdegree `r ≥ 1` has a directed cycle of length at most `q`
whenever `r ≤ q` and `231 r² < q³`. -/
theorem cubic_region {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) (cube : 231*r^2 < (CH.ceilDiv n r)^3) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt D order positive loopless degree
    (LeanCH.BR.ExtPairConstant.ch_cubic_231 row cube D)

/-- **Degree at least 232.** With `q = ⌈n/r⌉`, every loopless digraph on `n ≥ 1`
vertices with minimum outdegree `r ≥ 232` has a directed cycle of length at most `q`
whenever `r ≤ q`, that is whenever `n ≥ r² - r + 1`. -/
theorem from_degree_232 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (large : 232 ≤ r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt D order (by omega) loopless degree
    (LeanCH.BR.ExtPairOrder.ch_from_232 large row D)

/-- **Every degree, 32 above the diagonal.** With `q = ⌈n/r⌉`, every loopless digraph
on `n ≥ 1` vertices with minimum outdegree `r ≥ 1` has a directed cycle of length at
most `q` whenever `r + 32 ≤ q`, that is whenever `n ≥ r² + 31r + 1`. -/
theorem above_diagonal_32 {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (gap : r + 32 ≤ CH.ceilDiv n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) :=
  cycle_of_degAt D order positive loopless degree
    (LeanCH.BR.ExtPairSharp.ch_pair_region (by omega)
      (LeanCH.BR.ExtPairConstant.region_add_32 gap) D)

end LeanCH.Results

/-- info: 'LeanCH.Results.cubic_region_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region_set
/-- info: 'LeanCH.Results.cubic_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region
/-- info: 'LeanCH.Results.from_degree_232' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.from_degree_232
/-- info: 'LeanCH.Results.above_diagonal_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.above_diagonal_32
