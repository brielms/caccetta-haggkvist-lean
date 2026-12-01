import checkpoints.laws_external_20261130.results.ext_registered_next
import checkpoints.laws_external_20261130.results.ext_next_return_cycle

namespace LeanCH.BR.ExtRegisteredCycle
open Finset BRq2 BRq3 ShapeClimbX ClaudeSweep2

def extra (q r : ℕ) (ws : List ℕ) (last : ℕ) :=
  ExtRegisteredNext.extra q r ws last || ExtNextReturnCycle.cyclePat q r ws last

theorem extra_sound (q r : ℕ) : SoundX q r (extra q r) := by
  intro D V u ws last free deg hu root widths bound hit
  rcases Bool.or_eq_true_iff.mp hit with old | wide
  · exact ExtRegisteredNext.extra_sound q r D V u ws last free deg hu root widths bound old
  · exact ExtNextReturnCycle.cyclePat_sound q r D V u ws last free deg hu root widths bound wide

def registered (q r : ℕ) := ExtRestartClimb.withReturns q r (extra q r)

theorem bound_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ShapeClimbMono.boundOf q r (floorsWith registered q r) < V.card :=
  ExtRestartClimb.measured_bound hq hr registered (ExtRestartClimb.withReturns_sound (extra_sound q r)) free ne deg

#print axioms bound_sound
end LeanCH.BR.ExtRegisteredCycle
