import checkpoints.pair_count_20261130.claude_Pair2

/-!
# The cubic pair-count region

`LeanCH.BR.ClaudePair2.pair_ch` proves `ExtRowInduction.CHdegAt q r` whenever
`1 ≤ r ≤ q` and `1024 r² < q³`. Both statements below restate it without that
definition: the first on a vertex set `W`, the second in the conjecture's own
form at the cutoff `q = ⌈n/r⌉`. For `r ≥ 1025` the region contains every
`q ≥ r`, that is every order `n ≥ r² - r + 1`.
-/

namespace LeanCH.Results

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- A set `W` with no closed walk of length `1..q` and every out-degree inside `W` at
least `r` has more than `q·r` vertices, when `r ≤ q` and `1024 r² < q³`. -/
theorem cubic_region_set {q r : ℕ} (positive : 1 ≤ r) (row : r ≤ q) (cube : 1024*r^2 < q^3)
    (D : CH.Digraph) (W : Finset ℕ) (ne : W.Nonempty)
    (degree : ∀ v ∈ W, r ≤ (outN D W v).card) (free : QFree D W q) :
    q*r < W.card :=
  LeanCH.BR.ClaudePair2.pair_ch positive row cube D W ne degree free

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

/-- **The cubic pair-count region.** With `q = ⌈n/r⌉`, every loopless digraph on
`n ≥ 1` vertices with minimum outdegree `r` has a directed cycle of length at most
`q` whenever `r ≤ q` and `1024 r² < q³`. For `r ≥ 1025` this is every `n ≥ r² - r + 1`. -/
theorem cubic_region {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (row : r ≤ CH.ceilDiv n r) (cube : 1024*r^2 < (CH.ceilDiv n r)^3) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have large := cubic_region_set positive row cube D (range n) (nonempty_range_iff.mpr (by omega))
    (degree_in_range degree) (qfree_of_noShort loopless missing)
  rw [card_range] at large
  have cover : n ≤ CH.ceilDiv n r * r := by
    unfold CH.ceilDiv
    have := Nat.lt_div_mul_add (a := n + r - 1) positive
    omega
  omega

end LeanCH.Results

/-- info: 'LeanCH.Results.cubic_region_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region_set
/-- info: 'LeanCH.Results.cubic_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.cubic_region
