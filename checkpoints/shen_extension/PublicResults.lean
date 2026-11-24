import checkpoints.shen_extension.SharedBankOrderTransfer
import checkpoints.shen_extension.WideQuotaWindow

namespace LeanCH.Results

open BR CHRuleCatalog ProjectedQuotaTransfer

/-- The Caccetta–Häggkvist cycle bound for every positive order at degrees one through eight. -/
theorem degree_one_to_eight {n r : ℕ} (D : CH.Digraph) (order : 0 < n)
    (positive : 1 ≤ r) (upper : r ≤ 8) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have bad : Bad ⟨n, r, D⟩ := ⟨order, positive, loopless, degree, missing⟩
  have lower : 9 ≤ r := replay_completed_floor bad
  omega

/-- The same shared-bank rule gives the four-cycle bound at each of the two advertised orders. -/
theorem degree_nine_at_34_or_35 {n : ℕ} (D : CH.Digraph) (size : n = 34 ∨ n = 35)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 9) :
    CH.HasDirectedCycleAtMost D n 4 := by
  have q : CH.ceilDiv n 9 = 4 := by rcases size with h | h <;> subst n <;> decide
  by_contra missing
  have bad : Bad ⟨n, 9, D⟩ :=
    ⟨by change 0 < n; omega, by change 0 < 9; decide, loopless, degree,
      by simpa [cutoff, q] using missing⟩
  apply SharedBankOrderTransfer.from_prefix bad
  change SharedBankOrderTransfer.Window n 9 (CH.ceilDiv n 9) projectionFloor
  rw [q]
  rcases size with h | h <;> subst n <;> decide

/-- One order above the quota window. At a degree `r` whose lower degrees are all closed, with
cutoff `q = ⌈n/r⌉` at least `r`, every order `n ≤ q (r - 1) + 2` has a cycle of length at most `q`.
On `q (r - 1) + 2` vertices every two would need a common parent, and the rows hold too few pairs
of heads. No degree is named: `projectionFloor` is the number of closed lower quotas. -/
theorem cutoff_at_least_degree {n r : ℕ} (D : CH.Digraph) (order : 0 < n) (two : 2 ≤ r)
    (closed : r ≤ projectionFloor) (wide : r ≤ CH.ceilDiv n r)
    (size : n ≤ CH.ceilDiv n r * (r - 1) + 2) (loopless : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  by_contra missing
  have bad : Bad ⟨n, r, D⟩ := ⟨order, by change 0 < r; omega, loopless, degree, missing⟩
  apply WideQuotaWindow.from_prefix bad
  change WideQuotaWindow.Window n r (CH.ceilDiv n r) projectionFloor
  refine ⟨r, Finset.mem_Icc.mpr ⟨two, le_min wide le_rfl⟩, closed, le_rfl, le_rfl, ?_⟩
  omega

/-- The two orders this adds at the first degree that is not closed for every order. -/
theorem first_open_degree_at_wide_orders {n : ℕ} (D : CH.Digraph)
    (size : n = projectionFloor * (projectionFloor - 1) + 2 ∨ n = projectionFloor * projectionFloor + 1)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n projectionFloor) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n projectionFloor) := by
  rcases size with h | h <;> subst n <;>
    exact cutoff_at_least_degree D (by decide) (by decide) le_rfl (by decide) (by decide)
      loopless degree

/-- info: 'LeanCH.Results.degree_one_to_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_one_to_eight
/-- info: 'LeanCH.Results.degree_nine_at_34_or_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_nine_at_34_or_35
/-- info: 'LeanCH.Results.cutoff_at_least_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_at_least_degree
/-- info: 'LeanCH.Results.first_open_degree_at_wide_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_open_degree_at_wide_orders

end LeanCH.Results
