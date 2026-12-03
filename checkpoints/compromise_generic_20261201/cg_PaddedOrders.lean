import checkpoints.compromise_generic_20261201.cg_InductiveRungs
import checkpoints.compromise_generic_20261201.cg_OrderIndegrees

namespace LeanCH.BR.MaximumExclusion
open CH.CompromiseGeneric CH.CompromiseSeven

/-- Exclusions above indegree b at order N cover each smaller order m for
which adding N-m new sources can raise any maximum above degree d to b.
The larger order does not have to equal the triangle boundary. -/
theorem orders_of_padded_prefix {d m N b : ℕ} (two : 2≤d) (positive : 0<m)
    (order : m≤3*d) (above : m≤N) (room : 5≤N) (threshold : b≤d+1+(N-m))
    (previous : ∀ k, 0<k → k≤(d-1)/3+1 → CofinalDegrees.Rung 3 k)
    (tables : ∀ h z, 3*h+5*d+4≤3*N → 1+d+z+h=N → b≤h → Pooled d h z)
    {n : ℕ} (pos : 0<n) (bound : n≤m) (D : CH.Digraph) (lo : CH.Loopless D n)
    (deg : CH.MinOutdegreeAtLeast D n d) : CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos bound _ D lo deg
  apply order_of_exclusion_prefix two positive order previous
  intro V _ _ _ A _ size loops di tri reg small y _ large _ _
  exact ParentExtension.exclude_by_padding (k:=N-m) (by omega) room (by omega) loops di tri reg small y
    (by omega) tables

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.orders_of_padded_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.orders_of_padded_prefix