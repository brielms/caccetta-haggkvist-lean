import checkpoints.compromise_generic_20261201.cg_TagChecks

namespace CH.CompromiseGeneric.Tagged

/-- The population outside a zero-return maximum has no incident maxima
and at most one neutral maximum. The four colors are in nondecreasing order
when this predicate is used. -/
def packedPalette (a b c d : Nat) : Bool :=
  [a,b,c,d].all (fun x => x != 1 && x != 5) &&
  !(a==3 && b==3) && !(b==3 && c==3) && !(c==3 && d==3)

end CH.CompromiseGeneric.Tagged
