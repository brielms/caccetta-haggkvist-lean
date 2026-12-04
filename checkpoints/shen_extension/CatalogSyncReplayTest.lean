import checkpoints.shen_extension.CatalogSyncNative
import checkpoints.shen_extension.CatalogSyncFisher
import checkpoints.shen_extension.CHFamilyWorklist

namespace LeanCH.BR.CatalogSyncReplayTest
open BRq2 BRq3 CHRuleCatalog

-- Each premise is satisfiable on its own. Only the two registered rules expose the conflicting bounds.
private inductive Upper (n d : ℕ) : Prop where
  | of_bound : 171*n ≤ 500*d → Upper n d
private inductive Lower (n d : ℕ) : Prop where
  | of_bound : 500*d < 171*n → Lower n d

private theorem upper {n d} (h : Upper n d) : 171*n ≤ 500*d := by cases h; assumption
private theorem lower {n d} (h : Lower n d) : 500*d < 171*n := by cases h; assumption

attribute [local aesop safe forward (immediate := [h]) (rule_sets := [CHGraphFamilies])] upper lower

example {n d : ℕ} (hi : Upper n d) (lo : Lower n d) : False := by
  fail_if_success solve | close_ch_family
  replay_ch_typed_families

-- A genuinely joint affine contradiction, including a pinned integer, needs three premises.
example (a b : ℤ) (pin : a = 4) (first : a + 2 ≤ b) (last : b ≤ 5) : False := by
  close_ch_family

example (q r : ℕ) (_h : q < r) : True := by
  fail_if_success solve | close_ch_family
  trivial

-- Saturation must preserve graph identity at a certified child.
example {p c : Input} (b : Bad p) (edge : Child p c) : cutoff c < c.s := by
  saturate_ch_families
  assumption

example {q r} (X : ShenMinimumOrder.Source q r) (cap : X.V.card ≤ q*r) : q < r := by
  saturate_ch_families
  assumption

end LeanCH.BR.CatalogSyncReplayTest
