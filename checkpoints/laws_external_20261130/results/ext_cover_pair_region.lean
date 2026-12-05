import checkpoints.laws_external_20261130.results.ext_cover
import checkpoints.laws_external_20261130.results.ext_pair_constant

namespace LeanCH.BR.ExtCoverPairRegion
open BRq2 BRq3

/-- The number of sheets can move the lifted cutoff into the pair-count
region even when the original degree exceeds the original cutoff. -/
theorem order_of_winding {D : CH.Digraph} {V : Finset ℕ} {M q r : ℕ}
    (sheets : 0 < M) (nonempty : V.Nonempty) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wind : ExtCover.Windable D V M q) (range : r + 32 ≤ M * q) : q*r < V.card :=
  ExtCover.ch_of_windable sheets nonempty degree wind
    (ExtPairSharp.ch_pair_region (by omega) (ExtPairConstant.region_add_32 range))

#print axioms order_of_winding
end LeanCH.BR.ExtCoverPairRegion
