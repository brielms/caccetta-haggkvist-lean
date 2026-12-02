import checkpoints.compromise_eighteen_20261202.max20.PackedCase
import checkpoints.compromise_eighteen_20261202.et_Return20

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Every vertex of an 18-outregular triangle-free oriented graph of order
54 has indegree at most nineteen. -/
theorem ceiling19 (g : RowReplacement.Regular A 18) (order : Fintype.card V=54)
    (u : V) : (inN A u).card≤19 :=
  ceiling19_of_zero_returns g order (zero_returns20 g order) u

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.ceiling19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.ceiling19
