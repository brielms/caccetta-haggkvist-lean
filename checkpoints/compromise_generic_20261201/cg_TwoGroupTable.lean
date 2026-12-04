import checkpoints.compromise_generic_20261201.cg_AffineScore
import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.TwoGroup
open BudgetTable (Shape Row)
open Four (Forms)

structure Weights where
  basic : Row
  rows : Nat
  neutrals : Nat
  ceiling : Nat
  deriving Inhabited, Repr

/-- Read the two outgoing pair positions in the canonical encoding of a rooted triple. -/
def sees (key group : Nat) : Bool :=
  (key/108%4 == group && key%3 == 1) || (key/27%4 == group && key/3%3 == 1)

def rowWeight (w : Weights) (key a : Nat) : Int :=
  if a == 0 || sees key 0 then (w.rows : Int) else 0

def neutralWeight (w : Weights) (key a : Nat) : Int :=
  if a == 0 || sees key 2 then (w.neutrals : Int) else 0

def ceilingWeight (w : Weights) (a : Nat) : Int := if a == 0 then (w.ceiling : Int) else 0

def ceiling (s : Shape) := (6*s.neutrals+3*s.maxIn-5*s.degree-2)/3

def constant (s : Shape) (w : Weights) (key a : Nat) : Int :=
  BudgetTable.bias s a w.basic +
    ((if a == 3 then 1 else 4)-3*(s.neutrals : Int))*rowWeight w key a +
    ((if a == 0 then 1 else 4)+3*(s.degree : Int)-3*((s.neutrals : Int)+s.maxIn))*neutralWeight w key a +
    (1-(ceiling s : Int))*ceilingWeight w a

def effect (s : Shape) (w : Weights) (key a b m : Nat) : Int :=
  BudgetTable.rate s a b m w.basic +
    (if m == 2 && b != 3 then 3*rowWeight w key a else 0) +
    (if m == 1 && b == 0 then 2*rowWeight w key a else 0) +
    (if m == 2 && b != 0 then 3*neutralWeight w key a else 0) +
    (if m == 1 && b == 2 then 2*neutralWeight w key a else 0) +
    (if m == 2 then ceilingWeight w a else 0)

def forms (s : Shape) (weights : Nat → Weights) : Forms :=
  ⟨fun key a => constant s (weights key) key a,fun key a b m => effect s (weights key) key a b m⟩

end CH.CompromiseGeneric.TwoGroup
