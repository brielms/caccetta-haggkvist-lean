import checkpoints.compromise_sixteen_20261202.sx_Order
import checkpoints.compromise_generic_20261201.cg_OrderIndegrees
import checkpoints.compromise_sixteen_20261202.cases.n48_d16_h18_rpooled_checks
import checkpoints.compromise_sixteen_20261202.cases.n48_d16_h19_rpooled_checks

namespace LeanCH.BR.CompromiseSixteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven

theorem high_top {h z : ℕ} (upper : 3*h+5*16+4≤3*48) (part : 1+16+z+h=48) (hi : 18≤h) :
    MaximumExclusion.Pooled 16 h z := by
  by_cases wide : 9*16≤7*h+5
  · exact pooled_nine_sevenths (by omega) part wide
  rcases (show h=18 ∨ h=19 by omega) with rfl|rfl
  · obtain rfl : z=13 := by omega
    exact Or.inr ⟨Cases.n48_d16_h18_rpooled.weights,Cases.n48_d16_h18_rpooled.factors,
      Cases.n48_d16_h18_rpooled.checked⟩
  · obtain rfl : z=12 := by omega
    exact Or.inr ⟨Cases.n48_d16_h19_rpooled.weights,Cases.n48_d16_h19_rpooled.factors,
      Cases.n48_d16_h19_rpooled.checked⟩

/-- One extra source raises the maximum indegree into the already excluded
top-order range. No extra certificate at order forty-seven is required. -/
theorem degree_sixteen_triangle_through_47 {n : ℕ} (D : CH.Digraph) (pos : 0<n) (high : n≤47)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 16) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply MaximumExclusion.triangle_of_maximum_exclusion (by decide) (by decide) (by decide) (by decide) (by decide)
  intro V _ _ _ A _ size lo di tri reg small y _ rich _ _
  apply ParentExtension.exclude_by_padding (d:=16) (N:=48) (k:=1) (b:=18)
    (by decide) (by decide) (by omega) lo di tri reg small y (by omega)
  exact fun _ _ ub part large => high_top ub part large

end LeanCH.BR.CompromiseSixteenOrder

/-- info: 'LeanCH.BR.CompromiseSixteenOrder.degree_sixteen_triangle_through_47' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSixteenOrder.degree_sixteen_triangle_through_47
