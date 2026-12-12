import checkpoints.direct_capstone.DirectCH.CorrectedScalar

/-! # The nonedge energy

The first term measures the variation of outgoing loads about a free
shift. The graph term charges only ordered nonedges. Both terms are
monotone under restriction to a nonempty out-closed set for nonnegative
prices. In the vector version only the products at nonedges need a sign.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  {D : V → V → Prop} [DecidableRel D]

def missingMass (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then x i * x j else 0

def value (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (t : ℝ) : ℝ :=
  (q : ℝ) * ((q : ℝ) - 2) * ((∑ i, (t - ∑ j ∈ outN D i, x j) ^ 2) - t ^ 2) +
    missingMass D x

/-- Separate the diagonal and the two orientations of the arcs. -/
lemma mass_identity (hf : IsQFree D 2) (x : V → ℝ) :
    missingMass D x = (∑ i, x i)^2 - (∑ i, x i^2) - 2 * ∑ i, x i * ∑ j ∈ outN D i, x j := by
  have pt (i j : V) :
      (if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then x i * x j else 0) =
        x i * x j - (if i = j then x i ^ 2 else 0) -
        x i * (if D i j then x j else 0) - x j * (if D j i then x i else 0) := by
    by_cases eq : i = j
    · subst j
      simp [isQFree_irrefl (by decide) hf, sq]
    by_cases e : D i j
    · simp [eq, e, isQFree_asym le_rfl hf e]
    by_cases f : D j i <;> simp [eq, e, f, mul_comm]
  have h := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => pt i j
  simp only [sum_sub_distrib] at h
  rw [sum_comm (f := fun i j => x j * (if D j i then x i else 0)),
    ← sum_mul_sum, ← sq] at h
  simp only [← mul_sum, ← sum_outN_eq, sum_ite_eq, mem_univ, ↓reduceIte] at h
  unfold missingMass
  linarith only [h]

end
end LeanCH.DirectCapstone.NonedgeEnergy
