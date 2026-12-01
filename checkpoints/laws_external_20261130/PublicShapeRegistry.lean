import checkpoints.laws_external_20261130.results.ext_registered_terminal

/-!
# A sound climb registry for near-flat layer profiles

`ExtRegisteredTerminal.registered` collects the layer-profile laws of
`checkpoints/laws_external_20261130/results` (flat profiles, one wide layer,
rise-and-dip, restart, packing and donor banks) as one predicate on profiles.
`ClaudeSweep2.floorsWith` runs the BFS shape climb with it, and
`ShapeClimbMono.boundOf` turns the resulting layer floors into an order bound.

The theorem below states soundness generically in `q` and `r`: every non-empty
vertex set with no closed walk of length `1..q` and every out-degree inside it at
least `r` has more vertices than the bound the registered climb produces.
-/

namespace LeanCH.Results

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

theorem registered_climb_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V q) (ne : V.Nonempty)
    (deg : ∀ x ∈ V, r ≤ (outN D V x).card) :
    LeanCH.BR.ShapeClimbMono.boundOf q r
        (LeanCH.BR.ClaudeSweep2.floorsWith LeanCH.BR.ExtRegisteredTerminal.registered q r) < V.card :=
  LeanCH.BR.ExtRegisteredTerminal.bound_sound hq hr free ne deg

end LeanCH.Results

/-- info: 'LeanCH.Results.registered_climb_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.registered_climb_sound
