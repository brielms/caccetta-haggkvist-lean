import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.PairMoment
open CH.CompromiseEleven.Flags (reversePair)
open BudgetTable Four

def biasSlope (dd dz dh a : Nat) (w : Row) : Int :=
  -(dd : Int)*w.eqA-(dz : Int)*w.eqR-(dd : Int)*w.eqOut-(dh : Int)*(w.inCap : Int) -
    (if a == 0 then 3*(dz : Int)*(w.budget : Int) else 0)

def termSlope (dd dz dh : Nat) (w : Nat → Row) : Term := fun a b c v ab ac bc av =>
  let r := w (CH.CompromiseEleven.Flags.canonicalKey a b c ab ac bc)
  biasSlope dd dz dh a r + ((dd+dz+dh : Nat) : Int) * rate ⟨1,0,0,0,false⟩ a v av r

def crossScore (m : Nat) (gram : Gram) : FullFour.Score := fun a b c d ab ac ad bc bd cd =>
  let anchor := fun u v uv x ux vx y uy vy =>
    let p := pairCode u v uv
    let i := extCode x ux vx
    let j := extCode y uy vy
    (m : Int)*(gram p i j + gram p j i)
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

def netSlope (dd dz dh : Nat) (w : Nat → Row) (g : Gram) : FullFour.Score :=
  fun a b c v ab ac av bc bv cv =>
    fourScore (termSlope dd dz dh w) a b c v ab ac av bc bv cv -
    crossScore (dd+dz+dh) g a b c v ab ac av bc bv cv

end CH.CompromiseGeneric.PairMoment
