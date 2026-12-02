import checkpoints.compromise_eleven_20261201.el_Triangle

namespace LeanCH.BR.CompromiseTwelveOrder
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog ProjectedQuotaTransfer
open CompromiseQuotaTransfer LabelledCompromiseRecipe CompromiseElevenOrder

/-- The degree-eleven bound replays at every higher degree, on the original labels,
while the order exceeds the degree by at most twenty-two. -/
theorem triangle_of_eleven_gap {n d : ℕ} (D : CH.Digraph) (floor : 11 ≤ d)
    (cut : CH.ceilDiv n d = 3) (positive : 0 < n) (size : n ≤ d+22)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 := by
  by_contra missing
  have bad : Bad ⟨n,d,D⟩ := ⟨positive,by change 0 < d; omega,loops,degree,
    by simpa [cutoff,cut] using missing⟩
  have q : cutoff ⟨n,d,D⟩ = 3 := cut
  have bound := eleven_bound q.ge (fun k _ hk =>
    triangle_prefix bad q k (hk.trans_le (by decide : 5 ≤ projectionFloor+1)))
  have gap := live_order_gap bad bound floor
  change 33+d < n+11 at gap
  omega

theorem degree_twelve_triangle_through_34 {n : ℕ} (D : CH.Digraph) (low : 24 < n) (high : n ≤ 34)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 12) :
    CH.HasDirectedCycleAtMost D n 3 :=
  triangle_of_eleven_gap D (by decide) (by unfold CH.ceilDiv; omega) (by omega) high loops degree

end LeanCH.BR.CompromiseTwelveOrder

/-- info: 'LeanCH.BR.CompromiseTwelveOrder.degree_twelve_triangle_through_34' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseTwelveOrder.degree_twelve_triangle_through_34
