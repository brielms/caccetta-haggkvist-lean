import checkpoints.compromise_generic_20261201.cg_FourChecks

namespace CH.CompromiseGeneric.BudgetTable
open CH.CompromiseEleven.Flags (canonicalKey)
open Four (Term Admission)

structure Shape where
  degree : Nat
  maxIn : Nat
  neutrals : Nat
  marked : Nat
  split : Bool
  deriving Repr

structure Row where
  eqA : Int
  eqR : Int
  eqN : Int
  eqOut : Int
  inCap : Nat
  budget : Nat
  hit : Nat
  deriving Inhabited, Repr

def size (s : Shape) (a : Nat) : Nat :=
  if a == 0 then s.degree else if a == 1 then s.marked else if a == 2 then s.neutrals-s.marked else s.maxIn

def active (s : Shape) (a : Nat) : Bool :=
  (a == 0 && s.neutrals < s.degree) || (a == 1 && s.split)

def bias (s : Shape) (a : Nat) (w : Row) : Int :=
  -(s.degree : Int)*w.eqA - (s.marked : Int)*w.eqR - ((s.neutrals-s.marked : Nat) : Int)*w.eqN +
  ((if a == 3 then 1 else 0)-(s.degree : Int))*w.eqOut +
  ((if a == 0 then 1 else 0)-(s.maxIn : Int))*(w.inCap : Int) +
  (if active s a then (4-3*(s.neutrals : Int))*(w.budget : Int)+(w.hit : Int) else 0)

def rate (s : Shape) (a b m : Nat) (w : Row) : Int :=
  (if b == 0 then w.eqA else if b == 1 then w.eqR else if b == 2 then w.eqN else 0) +
  (if m == 1 then w.eqOut + (if active s a && b == 0 then 2*(w.budget : Int)-(w.hit : Int) else 0)
   else if m == 2 then (w.inCap : Int) + (if active s a && b != 3 then 3*(w.budget : Int) else 0)
   else 0)

def extensions (s : Shape) := s.degree+s.neutrals+s.maxIn-3

def term (s : Shape) (weights : Nat → Row) : Term := fun a b c v ab ac bc av =>
  let w := weights (canonicalKey a b c ab ac bc)
  bias s a w + rate s a a 0 w + rate s a b ab w + rate s a c ac w +
    (extensions s : Int)*rate s a v av w

def copies (i a b c d : Nat) : Nat :=
  (if a == i then 1 else 0)+(if b == i then 1 else 0)+(if c == i then 1 else 0)+(if d == i then 1 else 0)

def admit (s : Shape) : Admission := fun a b c d =>
  copies 0 a b c d ≤ size s 0 && copies 1 a b c d ≤ size s 1 &&
  copies 2 a b c d ≤ size s 2 && copies 3 a b c d ≤ size s 3

end CH.CompromiseGeneric.BudgetTable
