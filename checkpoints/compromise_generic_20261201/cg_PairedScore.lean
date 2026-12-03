import checkpoints.compromise_generic_20261201.cg_TagScore

namespace CH.CompromiseGeneric.Paired
open Tagged (ind Triple Frame)
open CH.CompromiseEleven.Flags (permitted)

-- Groups use the four-colour codes for a row, a nonreturning neutral and a parent.
def side : Bool → Nat → Nat
  | false,0 | false,1 | true,0 | true,2 => 0
  | false,2 | false,3 | true,3 | true,5 => 2
  | _,_ => 3

def sizes (s : Frame) (t : Nat) : Nat → Nat
  | 0 => t | 1 => s.d-1-t | 2 => s.d-t | 3 => s.z+t-s.d | 4 => s.h+t-s.d | _ => s.d-t

structure Row where
  s0 : Int
  s1 : Int
  s2 : Int
  s3 : Int
  s4 : Int
  outgoing : Int
  incoming : Nat
  row0 : Nat
  neutral0 : Nat
  row1 : Nat
  neutral1 : Nat
  deriving Inhabited

def sizeRate (w : Row) : Nat → Int
  | 0 => w.s0 | 1 => w.s1 | 2 => w.s2 | 3 => w.s3 | 4 => w.s4 | _ => 0

def extraMode (j : Bool) (u : Nat) := if side (!j) u==3 then 1 else if side (!j) u==0 then 2 else 0
def otherGroup (j : Bool) : Nat := if j then 3 else 0
def on (j : Bool) (g : Nat) (t : Triple) : Bool :=
  side j t.u==0 || (otherGroup j==g && extraMode j t.u==1) ||
  (side j t.b==g && t.ub==1) || (side j t.c==g && t.uc==1)

def multiplier (w : Row) (t : Triple) (j : Bool) (g : Nat) : Int :=
  if on j g t then ((if j then (if g==0 then w.row1 else w.neutral1) else
    (if g==0 then w.row0 else w.neutral0) : Nat) : Int) else 0

def inside (g c : Nat) := if g==0 then c != 3 else c != 0
def cost (g c m : Nat) : Int := 2*ind (c==g && m==1)+3*ind (inside g c && m==2)
def offset (s : Frame) (j : Bool) (g c : Nat) : Int :=
  (if inside g (side j c) then 4 else 1)-3*(if g==0 then (s.z:Int) else (s.z:Int)+s.h-s.d)+
  cost g (otherGroup j) (extraMode j c)

def sizeBias (s : Frame) (t : Nat) (w : Row) : Int :=
  -((sizes s t 0:Int)*w.s0+(sizes s t 1:Int)*w.s1+(sizes s t 2:Int)*w.s2+
    (sizes s t 3:Int)*w.s3+(sizes s t 4:Int)*w.s4)

def bias (s : Frame) (k : Nat) (t : Triple) (w : Row) : Int :=
  sizeBias s k w+(ind (side false t.u==3)+ind (side true t.u==3)-(s.d:Int))*w.outgoing+
  (ind (side false t.u==0)+ind (side true t.u==0)-(s.h:Int))*(w.incoming:Int)+
  offset s false 0 t.u*multiplier w t false 0+offset s false 2 t.u*multiplier w t false 2+
  offset s true 0 t.u*multiplier w t true 0+offset s true 2 t.u*multiplier w t true 2

def rate (t : Triple) (w : Row) (x m : Nat) : Int :=
  sizeRate w x+ind (m==1)*w.outgoing+ind (m==2)*(w.incoming:Int)+
  cost 0 (side false x) m*multiplier w t false 0+cost 2 (side false x) m*multiplier w t false 2+
  cost 0 (side true x) m*multiplier w t true 0+cost 2 (side true x) m*multiplier w t true 2

def term {V : Type _} (s : Frame) (k : Nat) (weights : Nat → Row) (col : V → Nat) (mode : V → V → Nat)
    (v u b c : V) : Int :=
  let t := Tagged.triple col mode u b c
  let w := weights (Tagged.key t)
  let r := fun x => rate t w (col x) (mode u x)
  bias s k t w+r u+r b+r c+((s.pop-4:Nat):Int)*r v

def score (s : Frame) (k : Nat) (w : Nat → Row) : FullFour.Score := fun a b c d ab ac ad bc bd cd =>
  Tagged.sum4 (term s k w (Tagged.colour a b c d) (Tagged.modes ab ac ad bc bd cd)) 0 1 2 3

def legal (a b c d ab ac ad bc bd cd : Nat) : Bool :=
  let ok := fun j => permitted (side j a) (side j b) (side j c) (side j d) ab ac ad bc bd cd
  ok false && ok true

def test (value : FullFour.Score) (a b c d j : Nat) : Bool :=
  let ab := j%3
  let ac := j/3%3
  let ad := j/9%3
  let bc := j/27%3
  let bd := j/81%3
  let cd := j/243%3
  !legal a b c d ab ac ad bc bd cd || decide (0<value a b c d ab ac ad bc bd cd)

def block (value : FullFour.Score) (a b c d start count : Nat) :=
  (List.range count).all fun j => test value a b c d (start+j)
def palette (value : FullFour.Score) (a b c d : Nat) := block value a b c d 0 729

end CH.CompromiseGeneric.Paired
