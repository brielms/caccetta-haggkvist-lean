import checkpoints.shen_extension.CompromiseQuotaReplay
import LeanCH.CompromiseTenSubsetCount

/-! The degree-ten compromise theorem as a supplier.

`CH.CompromiseTen.compromise_ten_from_induction` has the shape `Supplier 10 20`. At cutoff three
the lower quotas one to nine are available on every surviving input (`triangle_prefix`), so the
supplier gives the order bound 30 at degree ten, and degree ten leaves the triangle column. -/

namespace LeanCH.BR.CompromiseQuotaTransfer
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog ProjectedQuotaTransfer

/-- The degree-ten compromise theorem: degree 10, score 20. -/
def recordedTen := of_supplier (@CH.CompromiseTen.compromise_ten_from_induction)

theorem recordedTen_degree : recordedTen.degree = 10 := rfl
theorem recordedTen_score : recordedTen.score = 20 := rfl

/-- At cutoff three a surviving input meets the order bound 30 at degree ten. -/
theorem ten_bound {p : Input} (bad : Bad p) (cut : cutoff p = 3) :
    GuardedFamilyRules.OrderBound (cutoff p) recordedTen.degree
      (recordedTen.degree + recordedTen.score) := by
  have room : recordedTen.degree ≤ projectionFloor + 1 := by decide
  exact apply_supplier recordedTen.rule (by omega) (by decide)
    fun k _ hk => triangle_prefix bad cut k (hk.trans_le room)

/-- A surviving input at cutoff three has degree at least eleven. -/
theorem triangle_degree_ten {p : Input} (bad : Bad p) (cut : cutoff p = 3) : 11 ≤ p.s := by
  have nine : recorded.degree + 1 ≤ p.s := triangle_degree bad cut
  have floor : recordedTen.degree ≤ p.s := nine
  have next := degree_after_bound bad (ten_bound bad cut) floor (by rw [cut]; decide)
  exact next

/-- The lower quotas one to ten are available at cutoff three. -/
theorem triangle_prefix_ten {p : Input} (bad : Bad p) (cut : cutoff p = 3) :
    ∀ k, k < 11 → NoHost (cutoff p) k := by
  have room : recordedTen.degree ≤ projectionFloor + 1 := by decide
  exact extend_prefix (d := recordedTen.degree)
    (fun k hk => triangle_prefix bad cut k (hk.trans_le room)) (ten_bound bad cut)
    (by rw [cut]; decide)

/-- **Outdegree ten, orders 21 to 30**: a directed cycle of length at most three. Order 30 is
the Caccetta–Häggkvist bound at `n = 3r`, `r = 10`. -/
theorem degree_ten_triangle {n : ℕ} (D : CH.Digraph) (low : 20 < n) (high : n ≤ 30)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 10) :
    CH.HasDirectedCycleAtMost D n 3 := by
  have q : CH.ceilDiv n 10 = 3 := by
    unfold CH.ceilDiv
    omega
  by_contra missing
  have bad : Bad ⟨n, 10, D⟩ :=
    ⟨by change 0 < n; omega, by change 0 < 10; decide, loopless, degree,
      by simpa [cutoff, q] using missing⟩
  have cut : cutoff ⟨n, 10, D⟩ = 3 := q
  have eleven : 11 ≤ 10 := triangle_degree_ten bad cut
  omega

#print axioms recordedTen
#print axioms ten_bound
#print axioms triangle_degree_ten
#print axioms triangle_prefix_ten
#print axioms degree_ten_triangle
end LeanCH.BR.CompromiseQuotaTransfer

namespace LeanCH.Results

/-- A minimum outdegree of ten forces a directed cycle of length at most
three on every loopless graph of order 21 through 30. -/
theorem degree_ten_triangle {n : ℕ} (D : CH.Digraph) (low : 20 < n) (high : n ≤ 30)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 10) :
    CH.HasDirectedCycleAtMost D n 3 :=
  BR.CompromiseQuotaTransfer.degree_ten_triangle D low high loopless degree

/-- info: 'LeanCH.Results.degree_ten_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_ten_triangle

end LeanCH.Results
