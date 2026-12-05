import LeanCH.BR.BRDeficiencyRigidity
import LeanCH.BR.BRq2Ball

namespace LeanCH.BR.ExtStrictCoreDonors
open Finset BRq2 BRq3 BR45 BRsGen

/-- In a positive-outdegree q-free core of order at most 2q, the degree-two
deficiency bound has one unit of strictness. Each unit is a distinct row
with exactly one internal head. -/
theorem strict_core_donors {q : ℕ} {D : CH.Digraph} {C : Finset ℕ}
    (hq : 1 ≤ q) (free : QFree D C q) (ne : C.Nonempty)
    (positive : ∀ x ∈ C, 1 ≤ (outN D C x).card) (order : C.card ≤ 2 * q) :
    2*q+2 ≤ C.card + (C.filter fun x => (outN D C x).card=1).card := by
  classical
  have counted : (∑ x ∈ C, (2 - (outN D C x).card)) =
      (C.filter fun x => (outN D C x).card=1).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro x hx
    have one := positive x hx
    split_ifs <;> omega
  have enough := degree_two_deficiency hq free positive ne
  have growth : Ball q 2 := by
    intro G W hf out v hv
    exact ball_growth q hq G W hf (fun w hw => (out w hw).ge) v hv (q-1) (by omega)
  rw [← counted]
  by_contra! bad
  have eq : C.card + ∑ x ∈ C, (2 - (outN D C x).card) = q*2+1 := by omega
  have forced := (deficiency_equality_regular hq growth free positive eq).2
  omega

#print axioms strict_core_donors
end LeanCH.BR.ExtStrictCoreDonors
