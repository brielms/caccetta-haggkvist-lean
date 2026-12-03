import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.graph_classes_20261130.GraphCover
import checkpoints.laws_external_20261130.results.ext_cover

namespace LeanCH.Results
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- Voltage lifts into the proved diagonal range exclude a counterexample on the base. -/
theorem order_of_diagonal_winding {D : CH.Digraph} {V : Finset ℕ} {M q r : ℕ}
    (sheets : 0 < M) (ne : V.Nonempty) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wind : ExtCover.Windable D V M q) (range : r ≤ M * q) : q * r < V.card :=
  ExtCover.ch_of_windable sheets ne deg wind (above_diagonal_all range)

theorem binary_diagonal_window {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (ne : V.Nonempty) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wind : GraphCover.Windable D V 2 q) (range : r ≤ 2 * q) : q * r < V.card :=
  GraphCover.ch_of_windable (by decide) ne deg wind (above_diagonal_all range)

end LeanCH.Results

/-- info: 'LeanCH.Results.order_of_diagonal_winding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.order_of_diagonal_winding
/-- info: 'LeanCH.Results.binary_diagonal_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.binary_diagonal_window
