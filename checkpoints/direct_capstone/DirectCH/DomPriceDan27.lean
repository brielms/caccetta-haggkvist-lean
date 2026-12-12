import checkpoints.direct_capstone.DirectCH.DomPriceExterior

/-! # A uniform lower bound for every dominating vector on dan27_rev -/
set_option autoImplicit false

namespace LeanCH.DirectCapstone.DomPrices.Dan27Rev

open Finset

private abbrev W := Fin 27

private def mask : W → ℕ :=
  ![8904704, 25673729, 25657347, 25624583, 25559055, 25427999, 25165887,
    125829246, 125829372, 125829624, 125830128, 125831136, 125833152, 25173888,
    25181952, 25198080, 25230336, 25294848, 25423872, 117964799, 68157439,
    1572864, 3145728, 6291456, 46137344, 79691777, 8388735]

def edge (i j : Fin 27) : Prop := (mask i).testBit j.val = true

instance : DecidableRel edge := fun i j =>
  inferInstanceAs (Decidable ((mask i).testBit j.val = true))

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem exterior : Exterior edge 19 20 21 22 23 24 25 26 0 := by
  have inner : ∀ j, edge j 24 → j ≠ 19 →
      ListTest edge [j,21,23] [⟨(j.val + 6) % 19, by omega⟩,20,23] [] [] := by
    decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun j hj ne => ⟨_, inner j hj ne⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- This includes vectors with zero coordinates and arbitrarily many slack heads. -/
theorem fdn : FracDomNonedge 3 edge := exterior.cover.fdn

theorem free : IsQFree edge 3 := by
  have loop : ∀ i, ¬ edge i i := by decide +kernel
  have two : ∀ i j, edge i j → ¬ edge j i := by decide +kernel
  have three : ∀ i j, edge i j → ∀ k, edge j k → ¬ edge k i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    exact loop i (eq ▸ e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    exact two i j e (eq ▸ f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    exact three i j e k f (eq ▸ g)

theorem oneVec : OneVecCH 3 edge :=
  oneVecCH_of_fracDomNonedge (by decide) (fun k lo hi => free k lo (by omega)) fdn

end LeanCH.DirectCapstone.DomPrices.Dan27Rev
