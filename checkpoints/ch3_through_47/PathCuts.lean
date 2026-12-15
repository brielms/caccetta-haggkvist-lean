import checkpoints.ch3_through_47.Primitives

/-! # Ordered pairs for the two-price path inequality -/

set_option autoImplicit false
namespace LeanCH.CH3Through47.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j : V}

def arrows (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  univ.filter fun p => D p.1 p.2

def gaps (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ¬D p.1 p.2 ∧ ¬D p.2 p.1

omit [DecidableEq V] in
@[simp] lemma mem_arrows : (i, j) ∈ arrows D ↔ D i j := by simp [arrows]

@[simp] lemma mem_gaps : (i, j) ∈ gaps D ↔ i ≠ j ∧ ¬D i j ∧ ¬D j i := by simp [gaps]

end
end LeanCH.CH3Through47.PathPrune
