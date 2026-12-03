import checkpoints.laws_external_20261130.results.ext_pair_boundary

namespace LeanCH.BR.ExtPairOrder

/-- The all-degree tail follows analytically, including every cutoff q ≥ r.
The proof uses four residue classes of q and no bounded kernel computation. -/
theorem ch_from_232 {r q : ℕ} (hr : 232 ≤ r) (rq : r ≤ q) : ExtRowInduction.CHdegAt q r :=
  ExtPairSharp.ch_pair_region rq (ExtPairBoundary.region_q_ge_232 rq (hr.trans rq))

#print axioms ch_from_232
end LeanCH.BR.ExtPairOrder
