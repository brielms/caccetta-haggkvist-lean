import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.StarSampling
open CH.CompromiseEleven.Flags (reversePair)

def fromCounts (c : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i::is => c i * fromCounts (fun j => c j - if j=i then 1 else 0) is

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (n-j)*falling n j

structure Weight where
  colour : Nat
  pattern : List Nat
  value : Int
  deriving Repr

def eval (b : Nat → Nat) (a : Nat) (c : Nat → Nat) : List Weight → Int
  | [] => 0
  | w::ws => (if w.colour=a then w.value*(b w.pattern.length : Int)*(fromCounts c w.pattern : Int) else 0)
      + eval b a c ws

def sampleScale (pop j : Nat) := pop*falling (pop-1) j
def stateScale (k j : Nat) := (k+1)*falling k j

def code (col mode : Nat) := 3*col+mode
def three (x y z i : Nat) : Nat := (if x=i then 1 else 0)+(if y=i then 1 else 0)+(if z=i then 1 else 0)

def sampleScore (pop : Nat) (weights : List Weight) : FullFour.Score := fun a b c d ab ac ad bc bd cd =>
  let atVertex := fun u x y z => eval (sampleScale pop) u (three x y z) weights
  atVertex a (code b ab) (code c ac) (code d ad) +
    atVertex b (code a (reversePair ab)) (code c bc) (code d bd) +
    atVertex c (code a (reversePair ac)) (code b (reversePair bc)) (code d cd) +
    atVertex d (code a (reversePair ad)) (code b (reversePair bd)) (code c (reversePair cd))

structure Counts where
  outA : Nat
  outZ : Nat
  outP : Nat
  inA : Nat
  inZ : Nat
  inP : Nat
  deriving Repr, DecidableEq

def Counts.entry (s : Counts) : Nat → Nat
  | 1 => s.outA
  | 7 => s.outZ
  | 10 => s.outP
  | 2 => s.inA
  | 8 => s.inZ
  | 11 => s.inP
  | _ => 0

/-- Incidence counts after removing the root and the centre. There are
no returning neutrals, so neither rows to parents nor neutrals to rows occur. -/
def Counts.valid (d h z a : Nat) (s : Counts) : Bool :=
  (a == 0 || a == 2 || a == 3) &&
  s.outA+s.outZ+s.outP+(if a==3 then 1 else 0)==d &&
  s.inA+s.inZ+s.inP+(if a==0 then 1 else 0)≤h &&
  s.outA+s.inA+(if a==0 then 1 else 0)≤d &&
  s.outZ+s.inZ+(if a==2 then 1 else 0)≤z &&
  s.outP+s.inP+(if a==3 then 1 else 0)≤h &&
  (a != 0 || (s.outP==0 && s.inZ==0)) &&
  (a != 2 || s.outA==0) && (a != 3 || s.inA==0) &&
  (s.outA==0 || 3*(s.inA+s.inZ)+2*s.outA+(if a==3 then 1 else 4)≤3*z) &&
  (s.outZ==0 || 3*(s.inZ+s.inP)+2*s.outZ+(if a==0 then 1 else 4)+3*d≤3*(z+h))

def decode (d a x y v w : Nat) : Counts :=
  if a==0 then ⟨x,d-x,0,y,0,v⟩ else if a==2 then ⟨0,x,d-x,y,v,w⟩
  else ⟨x,y,d-1-x-y,0,v,w⟩

def stateCheck (d h z a x y v w : Nat) (weights : List Weight) : Bool :=
  let s := decode d a x y v w
  !s.valid d h z a || decide (eval (stateScale 3) a s.entry weights ≤ 0)

end CH.CompromiseGeneric.StarSampling
