import checkpoints.laws_external_20261130.results.ext_registered_reverse_bank
import checkpoints.laws_external_20261130.results.ext_two_speed_pattern
import checkpoints.laws_external_20261130.results.ext_terminal_donor_pattern

namespace LeanCH.BR.ExtRegisteredTerminal
open Finset BRq2 BRq3 ShapeClimbX ClaudeSweep2

def extra (q r : ℕ) (ws : List ℕ) (last : ℕ) :=
  ExtRegisteredReverseBank.extra q r ws last || ExtTwoSpeedPattern.twoSpeedPat q r ws last || ExtTerminalDonorPattern.terminalPat q r ws last

theorem extra_sound (q r : ℕ) : SoundX q r (extra q r) := by
  intro D V u ws last free deg hu root widths bound hit
  simp only [extra,Bool.or_eq_true] at hit
  rcases hit with (old | wide) | flat
  · exact ExtRegisteredReverseBank.extra_sound q r D V u ws last free deg hu root widths bound old
  · exact ExtTwoSpeedPattern.twoSpeedPat_sound q r D V u ws last free deg hu root widths bound wide
  · exact ExtTerminalDonorPattern.terminalPat_sound q r D V u ws last free deg hu root widths bound flat

def registered (q r : ℕ) := ExtRestartClimb.withReturns q r (extra q r)

theorem bound_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ShapeClimbMono.boundOf q r (floorsWith registered q r) < V.card :=
  ExtRestartClimb.measured_bound hq hr registered (ExtRestartClimb.withReturns_sound (extra_sound q r)) free ne deg

#print axioms bound_sound
end LeanCH.BR.ExtRegisteredTerminal
