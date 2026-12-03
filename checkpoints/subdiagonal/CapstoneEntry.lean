import checkpoints.subdiagonal.Order
import checkpoints.shen_extension.CutoffCapstoneEntry

namespace LeanCH.BR.CHRuleCatalog

/-- Numerical consequences for the very input carrying the counterexample. -/
structure SubdiagonalOrders (n s q : ℕ) : Prop where
  below : q < s
  packing : ∀ a h, 2 ≤ q → a * (h + 1) ≤ q → n < a + 2 ^ h →
    q ^ 2 + (a + 1) * (s - q) < n

@[aesop safe forward (immediate := [bad]) (rule_sets := [CHGraphFamilies])]
theorem subdiagonal_orders {p : Input} (bad : Bad p) : SubdiagonalOrders p.n p.s (cutoff p) := by
  have below : cutoff p < p.s := lt_of_not_ge fun diag => bad.missing
    (LeanCH.Results.ch_of_deg_le_ceilDiv p.D bad.order bad.degree_pos diag bad.loopless bad.degree)
  refine ⟨below, fun a h hq time size => lt_of_not_ge fun cap => ?_⟩
  exact bad.missing (LeanCH.Results.ch_of_packing_window p.D bad.order hq below.le time size cap
    bad.loopless bad.degree)

/-- info: 'LeanCH.BR.CHRuleCatalog.subdiagonal_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subdiagonal_orders

end LeanCH.BR.CHRuleCatalog
