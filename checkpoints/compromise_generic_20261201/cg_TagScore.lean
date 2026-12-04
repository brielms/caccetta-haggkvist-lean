import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Tagged
open CH.CompromiseEleven.Flags (reversePair)
open PairMoment (Gram)

structure Frame where
  d : Nat
  h : Nat
  z : Nat
  deriving Inhabited

def Frame.pop (s : Frame) := s.d+s.h+s.z
def group (a : Nat) := a/2
def rich (a : Nat) : Bool := a%2==1

structure Triple where
  u : Nat
  b : Nat
  c : Nat
  ub : Nat
  uc : Nat
  bc : Nat

structure Extension where
  x : Nat
  ux : Nat
  bx : Nat
  cx : Nat

def key (t : Triple) :=
  let code := fun b c ub uc bc => ((t.u*6+b)*6+c)*27+ub+3*uc+9*bc
  min (code t.b t.c t.ub t.uc t.bc) (code t.c t.b t.uc t.ub (reversePair t.bc))

structure Weights where
  sizeA : Int
  sizeZ : Int
  sizeP : Int
  outEq : Int
  inEq : Int
  inCap : Nat
  budgetA : Nat
  budgetZ : Nat
  deriving Inhabited

def ind (p : Bool) : Int := if p then 1 else 0
def inWeight (t : Triple) (w : Weights) : Int := if rich t.u then w.inEq else w.inCap

def active (s : Frame) (t : Triple) (i : Nat) : Bool :=
  (group t.u==0 && (if i==0 then s.z<s.d else true)) ||
  (group t.b==i && t.ub==1) || (group t.c==i && t.uc==1)

def budget (s : Frame) (t : Triple) (w : Weights) (i : Nat) : Int :=
  if active s t i then (if i==0 then w.budgetA else w.budgetZ : Nat) else 0

def bias (s : Frame) (t : Triple) (w : Weights) : Int :=
  -(s.d:Int)*w.sizeA-(s.z:Int)*w.sizeZ-(s.h:Int)*w.sizeP+
  (ind (group t.u==2)-(s.d:Int))*w.outEq+
  (ind (group t.u==0)-((if rich t.u then s.h else s.h-1 : Nat):Int))*inWeight t w+
  ((if group t.u==2 then 1 else 4)-3*(s.z:Int))*budget s t w 0+
  ((if group t.u==0 then 1 else 4)-3*((s.z:Int)+s.h-s.d))*budget s t w 1

def rate (s : Frame) (t : Triple) (w : Weights) (e : Extension) : Int :=
  (if group e.x==0 then w.sizeA else if group e.x==1 then w.sizeZ else w.sizeP)+
  ind (e.ux==1)*w.outEq+ind (e.ux==2)*inWeight t w+
  (2*ind (group e.x==0 && e.ux==1)+3*ind (group e.x != 2 && e.ux==2))*budget s t w 0+
  (2*ind (group e.x==1 && e.ux==1)+3*ind (group e.x != 0 && e.ux==2))*budget s t w 1

def triple {V : Type _} (col : V → Nat) (mode : V → V → Nat) (u b c : V) : Triple :=
  ⟨col u,col b,col c,mode u b,mode u c,mode b c⟩

def extension {V : Type _} (col : V → Nat) (mode : V → V → Nat) (u b c x : V) : Extension :=
  ⟨col x,mode u x,mode b x,mode c x⟩

def affine {V : Type _} (s : Frame) (weights : Nat → Weights) (col : V → Nat) (mode : V → V → Nat)
    (v u b c : V) : Int :=
  let t := triple col mode u b c
  let w := weights (key t)
  let r := fun x => rate s t w (extension col mode u b c x)
  bias s t w+r u+r b+r c+((s.pop-3:Nat):Int)*r v

def pKey (a b m : Nat) := (6*a+b)*3+m
def xKey (c m k : Nat) := 9*c+3*m+k

def square {V : Type _} (m : Nat) (gram : Gram) (col : V → Nat) (mode : V → V → Nat)
    (v u b c : V) : Int :=
  let p := pKey (col b) (col c) (mode b c)
  let k := fun x => xKey (col x) (mode b x) (mode c x)
  gram p (k u) (k u)+(m:Int)*gram p (k u) (k v)

def charge {V : Type _} (s : Frame) (col : V → Nat) (mode : V → V → Nat) (v u : V) : Int :=
  (s.d:Int)*s.d-s.d-((s.d-2:Nat):Int)-
  (s.pop:Int)*((s.pop-1:Nat):Int)*ind (group (col u)==0 && mode u v==2)+
  (s.pop:Int)*ind (group (col u)==0 && rich (col u))

def point {V : Type _} (s : Frame) (w : Nat → Weights) (gram : Gram) (fee : Nat)
    (col : V → Nat) (mode : V → V → Nat) (v u b c : V) : Int :=
  affine s w col mode v u b c+(fee:Int)*charge s col mode v u-2*square (s.pop-3) gram col mode v u b c

def sum4 {V : Type _} (f : V → V → V → V → Int) (a b c d : V) : Int :=
  let six := fun x y z w => f x y z w+f x y w z+f x z y w+f x z w y+f x w y z+f x w z y
  six a b c d+six b a c d+six c a b d+six d a b c

def colour (a b c d : Nat) : Nat → Nat | 0 => a | 1 => b | 2 => c | _ => d
def modes (ab ac ad bc bd cd : Nat) : Nat → Nat → Nat
  | 0,1 => ab | 0,2 => ac | 0,3 => ad | 1,2 => bc | 1,3 => bd | 2,3 => cd
  | 1,0 => reversePair ab | 2,0 => reversePair ac | 3,0 => reversePair ad
  | 2,1 => reversePair bc | 3,1 => reversePair bd | 3,2 => reversePair cd | _,_ => 0

def score (s : Frame) (w : Nat → Weights) (gram : Gram) (fee : Nat) : FullFour.Score :=
  fun a b c d ab ac ad bc bd cd =>
    sum4 (point s w gram fee (colour a b c d) (modes ab ac ad bc bd cd)) 0 1 2 3

end CH.CompromiseGeneric.Tagged
