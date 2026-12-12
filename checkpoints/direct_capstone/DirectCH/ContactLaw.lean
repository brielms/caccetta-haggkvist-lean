import checkpoints.direct_capstone.DirectCH.Contact
import checkpoints.direct_capstone.DirectCH.SeymourSquares

/-! # The expanding equality law on a local set of vertices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open SeymourCuts
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S R : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

open UnitLoads.Pressure

variable [Fintype V]

/-- Internal expansion uses only parents from the indicated set.
No normalization of the weights is required. -/
structure Law (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (S : Finset V) : Prop where
  free : IsQFree D 3
  pos : ∀ i ∈ S, 0 < p i
  balance : ∀ i ∈ S, (∑ j ∈ parents D S i, p j) = ∑ j ∈ missing D S i, p j
  expand : ∀ i ∈ S, ∀ U ⊆ parents D S i,
    (∑ j ∈ U, p j) ≤ ∑ j ∈ S ∩ freshParents D U, p j

end
end LeanCH.DirectCapstone.Contact
