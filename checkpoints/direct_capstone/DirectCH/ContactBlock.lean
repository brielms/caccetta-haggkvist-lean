import checkpoints.direct_capstone.DirectCH.ContactSaddle

/-! # Equal-mass interval blocks for strong weak laws -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section

/-- Each vertex reaches each prescribed next cell. Crossings are
confined to forward steps, and the cells have equal weight. -/
structure Block {V : Type*} [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) (S : Finset V) {d : ℕ} (f : V → Label d) (m : ℝ) : Prop where
  hd : 0 < d
  unit : 0 < m
  pos : ∀ i ∈ S, 0 < w i
  onto : ∀ a, (cell S f a).Nonempty
  mass : ∀ a, (∑ i ∈ cell S f a, w i) = m
  send : ∀ x ∈ S, ∀ y ∈ S, D x y → f x ≠ f y → step (f x) (f y)
  hit : ∀ x ∈ S, ∀ a, step (f x) a → ∃ y ∈ cell S f a, D x y

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S : Finset V} {d : ℕ} {f : V → Label d}

end
end LeanCH.DirectCapstone.Contact
