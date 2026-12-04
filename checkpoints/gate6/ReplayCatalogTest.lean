import checkpoints.gate6.ReplayCatalog

namespace LeanCH.GateSixReplay.Test

open BR BR.WeightedSD BR.FiniteCutInverse

example {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {H : Matrix V V ℝ}
    {p x : ℕ → ℚ} {c : ℚ} (cutoff : 2 ≤ q) (inv : CommonInverse (realMatrix q D V) H)
    (unit : mass V p = 1) (high : 1 < c)
    (rows : ∀ i ∈ V, row q D V x i = c) (cols : ∀ i ∈ V, col q D V p i = c) :
    (∀ i j : V, H j i = (Fisher.qCostMatrix q (fun a b : V => D a b = true))⁻¹ i j +
      (p i : ℝ) * (x j : ℝ) / ((c : ℝ) * ((c : ℝ) - 1))) ∧
    (∀ i j : V, i ≠ j → 0 < H i j) := by
  saturate_ch_families
  constructor <;> assumption

end LeanCH.GateSixReplay.Test
