import checkpoints.compromise_generic_20261201.cg_TagScore

namespace CH.CompromiseGeneric.Tagged
open CH.CompromiseEleven.Flags (permitted)

def base (c : Nat) : Nat := if group c==0 then 0 else if group c==1 then 2 else 3

def edge5 (col : Nat → Nat) (mode : Nat → Nat → Nat) (i j : Nat) : Bool :=
  if i==4 then j != 4 && group (col j)==0 else if j==4 then group (col i)==2 else mode i j==1

def high5 (col : Nat → Nat) (i : Nat) : Bool := i==4 || rich (col i)

def sameDense (s : Frame) (col : Nat → Nat) (i j : Nat) : Bool :=
  i != 4 && j != 4 && group (col i)==group (col j) &&
    (group (col i)==2 || (if group (col i)==0 then s.d+s.z<2*s.d else s.z+s.h<2*s.d))

def localPair (s : Frame) (plain : Bool) (col : Nat → Nat) (mode : Nat → Nat → Nat) (i j : Nat) : Bool :=
  let arc := edge5 col mode
  let high := high5 col
  let near := fun a b => arc a b || arc b a
  (plain || !(i != 4 && j != 4 && group (col i)==2 && group (col j)==1 &&
    high i && arc i j && s.h+s.d+2>s.z+s.h)) &&
  (i==j || !(high i) || near i j ||
    (!sameDense s col i j && (List.range 5).all (fun x =>
      !(arc i x && arc j x) && (plain || !(high j) || 3*s.d+3≤s.pop+1 ||
        x==i || x==j || near i x || near j x))))

def legal (s : Frame) (plain : Bool) (a b c d ab ac ad bc bd cd : Nat) : Bool :=
  let col := colour a b c d
  let mode := modes ab ac ad bc bd cd
  permitted (base a) (base b) (base c) (base d) ab ac ad bc bd cd &&
  (List.range 5).all (fun i => (List.range 5).all (localPair s plain col mode i))

def test (s : Frame) (plain : Bool) (value : FullFour.Score) (a b c d j : Nat) : Bool :=
  let ab := j%3
  let ac := j/3%3
  let ad := j/9%3
  let bc := j/27%3
  let bd := j/81%3
  let cd := j/243%3
  !legal s plain a b c d ab ac ad bc bd cd || decide (0<value a b c d ab ac ad bc bd cd)

def block (s : Frame) (plain : Bool) (value : FullFour.Score) (a b c d start count : Nat) :=
  (List.range count).all fun j => test s plain value a b c d (start+j)

def palette (s : Frame) (plain : Bool) (value : FullFour.Score) (a b c d : Nat) :=
  block s plain value a b c d 0 729

theorem parts (s : Frame) (plain : Bool) (value : FullFour.Score) (a b c d : Nat)
    (checks : ∀ i : Fin 27, block s plain value a b c d (27*i.val) 27=true) :
    palette s plain value a b c d=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have le := List.mem_range.mp hj
  have chosen := checks ⟨j/27,by omega⟩
  have done_ := List.all_eq_true.mp chosen (j%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change test s plain value a b c d (27*(j/27)+j%27)=true at done_
  change test s plain value a b c d (0+j)=true
  rwa [show 27*(j/27)+j%27=0+j by omega] at done_

theorem positive (s : Frame) (plain : Bool) (value : FullFour.Score) (a b c d ab ac ad bc bd cd : Nat)
    (checked : palette s plain value a b c d=true)
    (trits : ab<3 ∧ ac<3 ∧ ad<3 ∧ bc<3 ∧ bd<3 ∧ cd<3)
    (ok : legal s plain a b c d ab ac ad bc bd cd=true) : 0<value a b c d ab ac ad bc bd cd := by
  let j := ab+3*ac+9*ad+27*bc+81*bd+243*cd
  have fine := List.all_eq_true.mp checked j (List.mem_range.mpr (show j<729 by dsimp [j]; omega))
  change test s plain value a b c d (0+j)=true at fine
  rw [Nat.zero_add] at fine
  have h₁ : j%3=ab := by dsimp [j]; omega
  have h₂ : j/3%3=ac := by dsimp [j]; omega
  have h₃ : j/9%3=ad := by dsimp [j]; omega
  have h₄ : j/27%3=bc := by dsimp [j]; omega
  have h₅ : j/81%3=bd := by dsimp [j]; omega
  have h₆ : j/243%3=cd := by dsimp [j]; omega
  simpa [test,h₁,h₂,h₃,h₄,h₅,h₆,ok] using fine

end CH.CompromiseGeneric.Tagged
