import checkpoints.laws_external_20261130.results.ext_restart_climb
import checkpoints.laws_external_20261130.results.ext_two_unit_frontier
import checkpoints.laws_external_20261130.results.ext_one_rise_gap

namespace LeanCH.BR.ExtRegisteredReturn
open Finset BRq2 BRq3 ShapeClimbX ClaudeSweep2

def extra (q r : ℕ) (ws : List ℕ) (last : ℕ) :=
  ExtTwoUnitFrontier.returnPat q r ws last || ExtOneRiseGap.highPat q r ws last

theorem extra_sound (q r : ℕ) : SoundX q r (extra q r) := by
  intro D V u ws last free deg hu root widths bound hit
  rcases Bool.or_eq_true_iff.mp hit with returned | discount
  · exact ExtTwoUnitFrontier.returnPat_sound q r D V u ws last free deg hu root widths bound returned
  · exact ExtOneRiseGap.highPat_sound q r D V u ws last free deg hu root widths bound discount

def registered (q r : ℕ) := ExtRestartClimb.withReturns q r (extra q r)

theorem registered_sound (q r : ℕ) : SoundX q r (registered q r) :=
  ExtRestartClimb.withReturns_sound (extra_sound q r)

theorem bound_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ShapeClimbMono.boundOf q r (floorsWith registered q r) < V.card :=
  ExtRestartClimb.measured_bound hq hr registered (registered_sound q r) free ne deg

#print axioms registered_sound
#print axioms bound_sound
end LeanCH.BR.ExtRegisteredReturn
