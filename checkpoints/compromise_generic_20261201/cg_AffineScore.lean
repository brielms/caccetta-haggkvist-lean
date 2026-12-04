import checkpoints.compromise_generic_20261201.cg_FourChecks

namespace CH.CompromiseGeneric.Four
open CH.CompromiseEleven.Flags (canonicalKey)

structure Forms where
  bias : Nat → Nat → Int
  rate : Nat → Nat → Nat → Nat → Int

/-- The contribution of a rooted triple and its sampled extension, for any integer
affine form determined by the colours and adjacencies of the rooted triple. -/
def affineTerm (k : Nat) (f : Forms) : Term := fun a b c v ab ac bc av =>
  let key := canonicalKey a b c ab ac bc
  f.bias key a + f.rate key a a 0 + f.rate key a b ab + f.rate key a c ac +
    (k : Int)*f.rate key a v av

end CH.CompromiseGeneric.Four
