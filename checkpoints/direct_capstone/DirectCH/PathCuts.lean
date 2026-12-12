import checkpoints.direct_capstone.DirectCH.PruningBlowup

/-! # Ordered pairs for the two path inequalities -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}

def arrows (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  univ.filter fun p => D p.1 p.2

def gaps (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ¬D p.1 p.2 ∧ ¬D p.2 p.1

/-- Missing endpoints reached via a selected first arc. -/
def second (D : V → V → Prop) [DecidableRel D] (U : Finset (V × V)) : Finset (V × V) :=
  (gaps D).filter fun p => ∃ j, (p.1, j) ∈ U ∧ D j p.2

/-- A charged arc is the last step of a path returning across a selected gap. -/
def charge (D : V → V → Prop) [DecidableRel D] (X : Finset (V × V)) : Finset (V × V) :=
  (arrows D).filter fun p => ∃ y, (p.2, y) ∈ X ∧ D y p.1

def separate (X Y : Finset (V × V)) : Prop :=
  ∀ i j, (i, j) ∈ X → (j, i) ∉ Y

omit [DecidableEq V] in
@[simp] lemma mem_arrows : (i, j) ∈ arrows D ↔ D i j := by simp [arrows]

@[simp] lemma mem_gaps : (i, j) ∈ gaps D ↔ i ≠ j ∧ ¬D i j ∧ ¬D j i := by simp [gaps]

@[simp] lemma mem_second : (i, y) ∈ second D U ↔
    (i, y) ∈ gaps D ∧ ∃ j, (i, j) ∈ U ∧ D j y := mem_filter

@[simp] lemma mem_charge : (j, i) ∈ charge D X ↔
    (j, i) ∈ arrows D ∧ ∃ y, (i, y) ∈ X ∧ D y j := mem_filter

lemma second_subset : second D U ⊆ gaps D := filter_subset _ _

lemma charge_subset : charge D X ⊆ arrows D := filter_subset _ _

omit [Fintype V] [DecidableEq V] in
lemma separate_empty (X : Finset (V × V)) : separate X ∅ :=
  fun _ _ _ => notMem_empty _

end
end LeanCH.DirectCapstone.PathPrune
