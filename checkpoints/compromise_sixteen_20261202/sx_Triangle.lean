import checkpoints.compromise_sixteen_20261202.sx_Tagged
import checkpoints.compromise_sixteen_20261202.tagminimal.checks
import checkpoints.compromise_sixteen_20261202.tagminimal.factors

namespace LeanCH.BR.CompromiseSixteenOrder
open CH.CompromiseGeneric.TagCases.n48d16h17

theorem degree_sixteen_triangle {n : ℕ} (D : CH.Digraph) (pos : 0<n) (high : n≤48)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 16) : CH.HasDirectedCycleAtMost D n 3 := by
  apply triangle_of_tagged _ D pos high loops degree
  refine ⟨weights,gram,factors,index,gram_correct,?_⟩
  intro a b c d ab bc cd hd
  have e := checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,hd⟩
  change CH.CompromiseGeneric.Tagged.palette frame plain value a b c d=true
  simpa [pass,ab,bc,cd] using e

end LeanCH.BR.CompromiseSixteenOrder

/-- info: 'LeanCH.BR.CompromiseSixteenOrder.degree_sixteen_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSixteenOrder.degree_sixteen_triangle