import checkpoints.compromise_generic_20261201.cg_TwoGroupTable
import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.WitnessBudget
open BudgetTable Four PairMoment

/-- A visible outgoing arc to a row activates the two packing inequalities
even when the colour of the source alone does not guarantee such a head. -/
def extra (s : Shape) (key a : Nat) := !active s a && TwoGroup.sees key 0

def addition (s : Shape) (weights : Nat → Row) : Forms where
  bias := fun k a => if extra s k a then
    ((if a==3 then 1 else 4)-3*(s.neutrals:Int))*((weights k).budget:Int)+((weights k).hit:Int) else 0
  rate := fun k a b m => if extra s k a then
    (if m==2 && b != 3 then 3*((weights k).budget:Int) else 0)+
    (if m==1 && b==0 then 2*((weights k).budget:Int)-((weights k).hit:Int) else 0) else 0

def witnessTerm (s : Shape) (weights : Nat → Row) : Term := fun a b c v ab ac bc av =>
  term s weights a b c v ab ac bc av+
  affineTerm (extensions s) (addition s weights) a b c v ab ac bc av

def score (s : Shape) (weights : Nat → Row) (gram : Gram) : FullFour.Score := fun a b c v ab ac av bc bv cv =>
  fourScore (witnessTerm s weights) a b c v ab ac av bc bv cv-
  squareScore (extensions s) gram a b c v ab ac av bc bv cv

end CH.CompromiseGeneric.WitnessBudget