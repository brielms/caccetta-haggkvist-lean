import checkpoints.shen_extension.CatalogSyncNative
import checkpoints.shen_extension.CHFamilyWorklist

namespace LeanCH.BR.CatalogSyncReplayTest
open BRq2 BRq3 CHRuleCatalog

-- Saturation must preserve graph identity at a certified child.
example {p c : Input} (b : Bad p) (edge : Child p c) : cutoff c < c.s := by
  saturate_ch_families
  assumption

example {q r} (X : ShenMinimumOrder.Source q r) (cap : X.V.card ≤ q * r) : q < r := by
  saturate_ch_families
  assumption

example {q r} (X : ShenMinimumOrder.Source q r) : OutEq r (CatalogSync.thinnedGraph X) X.V := by
  saturate_ch_families
  assumption

-- This carrier has a literal cutoff. The density rule also needs its regularity and nonemptiness.
example {D V r} (free : QFree D V 4) (regular : OutEq r D V) (ne : V.Nonempty) :
    80*r < 21*V.card := by
  saturate_ch_families
  assumption

-- Combine the model's carrier with its independent strict column certificate.
example {q m} (X : Closure.ShortestCycleWeights.Model q m) (hq : 2 ≤ q)
    {p : ℕ → ℚ} {c : ℚ} (pos : ∀ i ∈ X.V, 0 < p i) (unit : WeightedSD.mass X.V p = 1)
    (cols : ∀ i ∈ X.V, WeightedSD.col q X.D X.V p i = c) (high : 1 < c) :
    ∑ i, (Fisher.qCostMatrix q (fun i j : X.V => X.D i j = true))⁻¹.mulVec (fun _ => 1) i < 1 := by
  saturate_ch_families
  assumption

end LeanCH.BR.CatalogSyncReplayTest
