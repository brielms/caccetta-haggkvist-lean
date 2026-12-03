import checkpoints.compromise_generic_20261201.cg_InductiveRungs
import LeanCH.BR.BRWeightedStrictPrime
import LeanCH.BR.BRWeightedExtremalCompetitors

namespace LeanCH.BR.RegularQuotients
open Finset BRq2 BRq3 BR45 CofinalDegrees WeightedSD

/-- Uniform averaging works for all nonnegative rational weights when every
weighted-column coefficient is at most the number of rows. -/
theorem smallRow_of_indegree_ceiling {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (cap : ∀ i∈V, 1+q*(inN D V i).card≤V.card) : SmallRow q D V := by
  intro w hw live
  by_contra! strict
  have balance := rational_cross_rows q D V w (fun _ => 1)
  simp only [one_mul] at balance
  have lower := sum_lt_sum_of_nonempty live strict
  have bound : (∑ i∈V,w i*col q D V (fun _ => 1) i) ≤
      ∑ i∈V,w i*(V.card : ℚ) := by
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    rw [col,inW_unit]
    exact_mod_cast cap i hi
  rw [←balance,←sum_mul] at bound
  simp only [sum_const,nsmul_eq_mul] at lower
  change _ ≤ mass V w*(V.card : ℚ) at bound
  linarith

/-- A verified degree controls all denominators on a quotient with constant
indegree at that degree. Its outdegrees can vary. -/
theorem smallRow_of_regular_indegree {q k : ℕ} {E : CH.Digraph} {I : Finset ℕ}
    (qp : 0<q) (rung : Rung q k) (safe : QFree E I q)
    (regular : ∀ i∈I,(inN E I i).card=k) : SmallRow q E I := by
  apply smallRow_of_indegree_ceiling
  intro i hi
  rw [regular i hi]
  by_contra! small
  apply MaximumExclusion.noHost_of_rung qp rung (fun a b => E b a) I ⟨i,hi⟩ (by omega)
    safe.reverse
  exact fun a ha => (regular a ha).ge

/-- Substitute arbitrary, independently certified fibres into a quotient with
constant indegree at any verified degree. Fibre cardinalities may differ. -/
theorem unequal_fibres {q k : ℕ} {D E : CH.Digraph} {V I : Finset ℕ}
    (qp : 0<q) (rung : Rung q k) (safe : QFree E I q)
    (regular : ∀ i∈I,(inN E I i).card=k) (P : Substitution D E V I)
    (inside : ∀ i∈I,SmallRow q D (P.fiber i)) : SmallRow q D V :=
  P.smallRow (smallRow_of_regular_indegree qp rung safe regular) inside

end LeanCH.BR.RegularQuotients

/-- info: 'LeanCH.BR.RegularQuotients.unequal_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.RegularQuotients.unequal_fibres
