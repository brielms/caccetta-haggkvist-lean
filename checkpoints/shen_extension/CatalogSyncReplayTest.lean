import checkpoints.shen_extension.CatalogSyncNative
import checkpoints.shen_extension.CatalogSyncFisher
import checkpoints.shen_extension.CHFamilyWorklist

namespace LeanCH.BR.CatalogSyncReplayTest
open BRq2 BRq3 CHRuleCatalog

-- Saturation must preserve graph identity at a certified child.
example {p c : Input} (b : Bad p) (edge : Child p c) : cutoff c < c.s := by
  saturate_ch_families
  assumption

example {q r} (X : ShenMinimumOrder.Source q r) (cap : X.V.card ≤ q*r) : q < r := by
  saturate_ch_families
  assumption

example {q r} (X : ShenMinimumOrder.Source q r) : OutEq r (CatalogSync.thinnedGraph X) X.V := by
  saturate_ch_families
  assumption

end LeanCH.BR.CatalogSyncReplayTest
