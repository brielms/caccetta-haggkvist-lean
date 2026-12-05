import checkpoints.shen_extension.CHFamilyWorklist
import checkpoints.shen_extension.CatalogRuleRegistration

namespace LeanCH.BR.CatalogLinearReplayTest

-- Each premise is satisfiable on its own. Only the two registered rules expose the conflicting bounds.
private inductive Upper (n d : ℕ) : Prop where
  | of_bound : 171*n ≤ 500*d → Upper n d
private inductive Lower (n d : ℕ) : Prop where
  | of_bound : 500*d < 171*n → Lower n d

private theorem upper {n d} (h : Upper n d) : 171*n ≤ 500*d := by cases h; assumption
private theorem lower {n d} (h : Lower n d) : 500*d < 171*n := by cases h; assumption

ch_catalog_axioms upper
ch_catalog_axioms lower

attribute [local aesop safe forward (immediate := [h]) (rule_sets := [CHGraphFamilies])] upper lower

example {n d : ℕ} (hi : Upper n d) (lo : Lower n d) : False := by
  fail_if_success solve | close_ch_family
  replay_ch_typed_families

-- A genuinely joint affine contradiction, including a pinned integer, needs three premises.
example (a b : ℤ) (pin : a = 4) (first : a + 2 ≤ b) (last : b ≤ 5) : False := by
  close_ch_family

-- The set is opaque to arithmetic, even when both bounds mention its cardinality.
example (S : Finset ℕ) (d : ℕ) (lo : 500 * d < 171 * S.card) (hi : 171 * S.card ≤ 500 * d) : False := by
  close_ch_family

example (x : ℤ) (lo : 3 ≤ x) (hi : -2 * x ≥ -5) : False := by
  close_ch_family

-- A graph-dependent nonlinear product stays outside the affine solver.
example (a b : ℕ) (_h : a * b < a * b) : True := by
  fail_if_success solve | close_ch_family
  trivial

-- Closing the arithmetic goal must leave its sibling in the tactic state.
example (q r : ℕ) (a : q < r) (b : r ≤ q) : False ∧ True := by
  constructor
  close_ch_family
  trivial

example (q r : ℕ) (_h : q < r) : True := by
  fail_if_success solve | close_ch_family
  trivial

end LeanCH.BR.CatalogLinearReplayTest
