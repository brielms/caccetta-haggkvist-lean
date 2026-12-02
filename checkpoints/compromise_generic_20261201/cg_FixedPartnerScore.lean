import checkpoints.compromise_generic_20261201.cg_AffineScore
import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.FixedPartner
open BudgetTable Four PairMoment

/-- A signed equality records the exact number of outgoing heads in the
distinguished row from every vertex of colour one. -/
def forms (t : Nat) (w : Nat → Int) : Forms where
  bias k a := if a==1 then -(t:Int)*w k else 0
  rate k a b m := if a==1 && b==0 && m==1 then w k else 0

def score (s : Shape) (t : Nat) (weights : Nat → Row) (w : Nat → Int) (gram : Gram) : FullFour.Score :=
  fun a b c v ab ac av bc bv cv =>
    netScore s weights gram a b c v ab ac av bc bv cv+
    fourScore (affineTerm (extensions s) (forms t w)) a b c v ab ac av bc bv cv

end CH.CompromiseGeneric.FixedPartner
