import checkpoints.compromise_generic_20261201.cg_FullFour
import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.PairMoment
open CH.CompromiseEleven.Flags (reversePair)
open BudgetTable Four

abbrev Gram := Nat → Nat → Nat → Int
abbrev Factors := List (Nat × (Nat → Int))

def dot : Factors → Nat → Nat → Int
  | [], _, _ => 0
  | (scale,w) :: tail, x, y => (scale : Int)*w x*w y + dot tail x y

def pairCode (a b ab : Nat) := 12*a+3*b+ab
def extCode (c ac bc : Nat) := 9*c+3*ac+bc

/-- The diagonal and cross observations from the two extensions of one ordered pair. -/
def pairScore (m : Nat) (gram : Gram) (p x y : Nat) : Int :=
  gram p x x + gram p y y + (m : Int)*(gram p x y + gram p y x)

/-- Every choice of two ordered anchors in the four-set occurs once. -/
def squareScore (m : Nat) (gram : Gram) : FullFour.Score := fun a b c d ab ac ad bc bd cd =>
  let anchor := fun u v uv x ux vx y uy vy =>
    pairScore m gram (pairCode u v uv) (extCode x ux vx) (extCode y uy vy)
  anchor a b ab c ac bc d ad bd +
  anchor a c ac b ab (reversePair bc) d ad cd +
  anchor a d ad b ab (reversePair bd) c ac (reversePair cd) +
  anchor b a (reversePair ab) c bc ac d bd ad +
  anchor b c bc a (reversePair ab) (reversePair ac) d bd cd +
  anchor b d bd a (reversePair ab) (reversePair ad) c bc (reversePair cd) +
  anchor c a (reversePair ac) b (reversePair bc) ab d cd ad +
  anchor c b (reversePair bc) a (reversePair ac) (reversePair ab) d cd bd +
  anchor c d cd a (reversePair ac) (reversePair ad) b (reversePair bc) (reversePair bd) +
  anchor d a (reversePair ad) b (reversePair bd) ab c (reversePair cd) ac +
  anchor d b (reversePair bd) a (reversePair ad) (reversePair ab) c (reversePair cd) bc +
  anchor d c (reversePair cd) a (reversePair ad) (reversePair ac) b (reversePair bd) (reversePair bc)

def netScore (s : Shape) (weights : Nat → Row) (gram : Gram) : FullFour.Score :=
  fun a b c d ab ac ad bc bd cd =>
    fourScore (term s weights) a b c d ab ac ad bc bd cd -
    squareScore (extensions s) gram a b c d ab ac ad bc bd cd

end CH.CompromiseGeneric.PairMoment
