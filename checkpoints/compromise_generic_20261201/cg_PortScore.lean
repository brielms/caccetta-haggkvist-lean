import checkpoints.compromise_generic_20261201.cg_FixedPartnerScore

namespace CH.CompromiseGeneric.Ports
open BudgetTable Four PairMoment

/-- An interval for a colour and an orientation of a vertex's incident arcs.
Target colour four means that every target colour is allowed. -/
structure Port where
  source : Nat
  target : Nat
  orientation : Nat
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

def Port.accept (p : Port) (b m : Nat) := (p.target==4 || b==p.target) && m==p.orientation

structure Weight where
  lower : Nat
  upper : Nat
  deriving Inhabited

def constant (p : Port) (w : Weight) (a : Nat) : Int :=
  if a==p.source then (p.low:Int)*w.lower-(p.high:Int)*w.upper else 0

def effect (p : Port) (w : Weight) (a b m : Nat) : Int :=
  if a==p.source && p.accept b m then (w.upper:Int)-w.lower else 0

def forms (ps : List Port) (w : Nat → Port → Weight) : Forms where
  bias k a := (ps.map (fun p => constant p (w k p) a)).sum
  rate k a b m := (ps.map (fun p => effect p (w k p) a b m)).sum

def score (s : Shape) (base : Nat → Row) (ps : List Port) (w : Nat → Port → Weight) (gram : Gram) : FullFour.Score :=
  fun a b c v ab ac av bc bv cv =>
    netScore s base gram a b c v ab ac av bc bv cv+
    fourScore (affineTerm (extensions s) (forms ps w)) a b c v ab ac av bc bv cv

end CH.CompromiseGeneric.Ports
