import checkpoints.compromise_generic_20261201.cg_MultipleDegrees
import checkpoints.compromise_twelve_20261202.tw_Triangle
import checkpoints.compromise_fourteen_20261202.ft_Triangle
import checkpoints.compromise_fifteen_20261202.ff_Triangle
import checkpoints.compromise_sixteen_20261202.sx_Triangle

namespace LeanCH.BR.CompromiseSeventeenOrder
open CofinalDegrees

/-- The already closed rungs at 12, 14, 15 and 16 supply every induced
small-set test through degree eight by uniform multiplication. -/
theorem lower_eight (k : ℕ) (pos : 0<k) (cap : k≤8) : Rung 3 k := by
  have twelve : Rung 3 12 := fun _ hp hn G => CompromiseTwelveOrder.degree_twelve_triangle G hp hn
  have fourteen : Rung 3 14 := fun _ hp hn G => CompromiseFourteenOrder.degree_fourteen_triangle G hp hn
  have fifteen : Rung 3 15 := fun _ hp hn G => CompromiseFifteenOrder.degree_fifteen_triangle G hp hn
  have sixteen : Rung 3 16 := fun _ hp hn G => CompromiseSixteenOrder.degree_sixteen_triangle G hp hn
  interval_cases k
  · exact of_multiple (k:=12) (by decide) twelve
  · exact of_multiple (k:=6) (by decide) twelve
  · exact of_multiple (k:=4) (by decide) twelve
  · exact of_multiple (k:=3) (by decide) twelve
  · exact of_multiple (k:=3) (by decide) fifteen
  · exact of_multiple (k:=2) (by decide) twelve
  · exact of_multiple (k:=2) (by decide) fourteen
  · exact of_multiple (k:=2) (by decide) sixteen

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.lower_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.lower_eight