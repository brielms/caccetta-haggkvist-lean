import checkpoints.compromise_generic_20261201.cg_PaddedOrders
import checkpoints.compromise_generic_20261201.cg_SplitExclusion

namespace LeanCH.BR.MaximumExclusion
open CH.CompromiseGeneric CH.CompromiseSeven

/-- Different maximum indegrees may be checked at different orders. Check a
root directly if adding N-m sources would leave its indegree below b.
Otherwise a certificate above the threshold b at the larger order suffices. -/
theorem orders_of_mixed_padding {d m N b : ℕ} (two : 2≤d) (room : 5≤m)
    (order : m≤3*d) (above : m≤N)
    (previous : ∀ k, 0<k → k≤(d-1)/3+1 → CofinalDegrees.Rung 3 k)
    (at_order : ∀ h z, d<h → 3*h+5*d+4≤3*m → 1+d+z+h=m → h+(N-m)<b → Pooled d h z)
    (at_larger : ∀ h z, 3*h+5*d+4≤3*N → 1+d+z+h=N → b≤h → Pooled d h z)
    {n : ℕ} (pos : 0<n) (bound : n≤m) (D : CH.Digraph) (lo : CH.Loopless D n)
    (deg : CH.MinOutdegreeAtLeast D n d) : CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos bound _ D lo deg
  apply order_of_exclusion_prefix two (by omega) order previous
  intro V _ _ _ A _ size loops di tri reg small y max rich upper part
  by_cases high : b≤(inN A y).card+(N-m)
  · exact ParentExtension.exclude_by_padding (k:=N-m) (by omega) (by omega) (by omega)
      loops di tri reg small y high at_larger
  · have proof := at_order _ _ rich upper part (by omega)
    exact MaxRoot.excludes_certificate loops di tri d reg small y max (by omega) false
      (by simp only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg]) proof

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.orders_of_mixed_padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.orders_of_mixed_padding
