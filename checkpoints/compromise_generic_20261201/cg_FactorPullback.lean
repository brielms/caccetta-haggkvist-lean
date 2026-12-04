import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.PairMoment

/-- Reindex the coordinates of a Gram factorization along any map. Coordinates
outside the active support may share a single zero coordinate. -/
def pullFactors (index : Nat → Nat) (f : Factors) : Factors := f.map (fun p => (p.1,fun x => p.2 (index x)))

theorem dot_pull (index : Nat → Nat) (f : Factors) (x y : Nat) :
    dot (pullFactors index f) x y=dot f (index x) (index y) := by
  induction f with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨k,w⟩
    change (k:Int)*w (index x)*w (index y)+dot (pullFactors index t) x y=_
    rw [ih]; rfl

end CH.CompromiseGeneric.PairMoment