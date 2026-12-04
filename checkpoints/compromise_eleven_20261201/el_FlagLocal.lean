import checkpoints.compromise_eleven_20261201.el_FlagWeights

namespace CH.CompromiseEleven.Flags

def tripleCode (a b c ab ac bc : Nat) : Nat :=
  ((a*4+b)*4+c)*27 + ab + 3*ac + 9*bc

def reversePair (x : Nat) : Nat := if x == 0 then 0 else 3-x

def canonicalKey (a b c ab ac bc : Nat) : Nat :=
  min (tripleCode a b c ab ac bc) (tripleCode a c b ac ab (reversePair bc))

def constant (rho a : Nat) (w : Weights) : Int :=
  -11*w.rowEq - (rho : Int)*w.returnEq + ((rho : Int)-9)*w.columnEq
    + (if a == 3 then -10 else -11)*w.outEq
    + (if a == 0 then -12 else -13)*(w.inCap : Int)
    + (if a == 1 then -23*(w.returnCost : Int) + (w.positiveReturn : Int) else 0)
    - (if a == 0 then (w.rowGrowth : Int) else 0)

/-- Contribution of one label. The pair mode is zero for a nonedge, one for
a head of the distinguished vertex and two for a parent of that vertex. -/
def colourRate (w : Weights) (colour : Nat) : Int :=
  (if colour == 0 then w.rowEq else if colour == 1 then w.returnEq
    else if colour == 2 then w.columnEq else 0)

def headRate (w : Weights) (a colour : Nat) : Int := w.outEq
    + (if a == 1 && colour == 0 then 2*(w.returnCost : Int) - (w.positiveReturn : Int) else 0)
    - (if a == 0 && (colour == 1 || colour == 2) then 2*(w.rowGrowth : Int) else 0)

def parentRate (w : Weights) (a colour : Nat) : Int := (w.inCap : Int)
    + (if a == 1 && colour != 3 then 3*(w.returnCost : Int) else 0)
    + (if a == 0 && colour == 0 then 3*(w.rowGrowth : Int) else 0)

def effect (w : Weights) (a colour mode : Nat) : Int :=
  colourRate w colour +
    (if mode == 1 then headRate w a colour else if mode == 2 then parentRate w a colour else 0)

def rootedTerm (rho a b c v ab ac bc av : Nat) : Int :=
  let w := weights rho (canonicalKey a b c ab ac bc)
  constant rho a w + effect w a a 0 + effect w a b ab + effect w a c ac + 29*effect w a v av

/-- The twelve choices of the root and the deleted label of a four-label sample.
The remaining two labels are read in their index order. -/
def sampleScore (rho a b c d ab ac ad bc bd cd : Nat) : Int :=
  let ba := reversePair ab
  let ca := reversePair ac
  let da := reversePair ad
  let cb := reversePair bc
  let db := reversePair bd
  let dc := reversePair cd
  rootedTerm rho a c d b ac ad cd ab + rootedTerm rho a b d c ab ad bd ac +
  rootedTerm rho a b c d ab ac bc ad + rootedTerm rho b c d a bc bd cd ba +
  rootedTerm rho b a d c ba bd ad bc + rootedTerm rho b a c d ba bc ac bd +
  rootedTerm rho c b d a cb cd bd ca + rootedTerm rho c a d b ca cd ad cb +
  rootedTerm rho c a b d ca cb ab cd + rootedTerm rho d b c a db dc bc da +
  rootedTerm rho d a c b da dc ac db + rootedTerm rho d a b c da db ab dc

def allowedArc (a b : Nat) : Bool := !(a == 0 && b == 3 || a == 2 && b == 0)

def allowedPair (a b x : Nat) : Bool :=
  (x != 1 || allowedArc a b) && (x != 2 || allowedArc b a)

def noTriangle (ab ac bc : Nat) : Bool :=
  !(ab == 1 && ac == 2 && bc == 1 || ab == 2 && ac == 1 && bc == 2)

def permitted (a b c d ab ac ad bc bd cd : Nat) : Bool :=
  allowedPair a b ab && allowedPair a c ac && allowedPair a d ad &&
  allowedPair b c bc && allowedPair b d bd && allowedPair c d cd &&
  noTriangle ab ac bc && noTriangle ab ad bd && noTriangle ac ad cd && noTriangle bc bd cd

def checkOrientation (rho a b c d index : Nat) : Bool :=
  let ab := index%3
  let ac := index/3%3
  let ad := index/9%3
  let bc := index/27%3
  let bd := index/81%3
  let cd := index/243%3
  !permitted a b c d ab ac ad bc bd cd ||
    decide (0 < sampleScore rho a b c d ab ac ad bc bd cd)

def checkBlock (rho a b c d start count : Nat) : Bool :=
  (List.range count).all (fun i => checkOrientation rho a b c d (start+i))

def checkPalette (rho p : Nat) : Bool :=
  let a := p/64%4
  let b := p/16%4
  let c := p/4%4
  let d := p%4
  let returns := (if a == 1 then 1 else 0) + (if b == 1 then 1 else 0) +
    (if c == 1 then 1 else 0) + (if d == 1 then 1 else 0)
  !(a ≤ b && b ≤ c && c ≤ d && returns ≤ rho) || checkBlock rho a b c d 0 729

def checkPaletteBlock (rho block : Nat) : Bool :=
  (List.range 16).all (fun i => checkPalette rho (16*block+i))

theorem checkPalette_of_full (rho p : Nat)
    (full : checkBlock rho (p/64%4) (p/16%4) (p/4%4) (p%4) 0 729 = true) :
    checkPalette rho p = true := by
  simp only [checkPalette, full, Bool.or_true]

theorem coverPalettes (rho : Nat) (all : ∀ p : Fin 256, checkPalette rho p.val = true)
    (b : Fin 16) : checkPaletteBlock rho b.val = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  exact all ⟨16*b.val+i,by omega⟩

theorem coverOrientations (rho a b c d : Nat)
    (blocks : ∀ i : Fin 27, checkBlock rho a b c d (27*i.val) 27 = true) :
    checkBlock rho a b c d 0 729 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have bound := List.mem_range.mp hj
  have chosen := blocks ⟨j/27, by omega⟩
  have localCheck := List.all_eq_true.mp chosen (j%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkOrientation rho a b c d (27*(j/27)+j%27) = true at localCheck
  change checkOrientation rho a b c d (0+j) = true
  rwa [show 27*(j/27)+j%27 = 0+j by omega] at localCheck

end CH.CompromiseEleven.Flags
