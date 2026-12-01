import checkpoints.laws_external_20261130.results.ext_inbox_joint_level
import checkpoints.laws_external_20261130.results.ext_registered_terminal

namespace LeanCH.BR.ExtInboxJointRegistered
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction

/-- Registered width rules and the area constraints are tested on one trace. -/
abbrev Level (q r k a T : ℕ) :=
  ExtInboxJointLevel.Level (ExtRegisteredTerminal.registered q r) q r k a T

theorem level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (cert : Level q r k a T) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ z ∈ V, (outN D V z).card=r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2*r-6)
    (k1 : 1 ≤ k) (half : k+2 ≤ q-q/2) (time : k+3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d<r → CHdegAt q d)
    (tri : 2*r ≤ C*(C+1)) (fit : C+T ≤ r)
    (slack : r+T+1 ≤ q) (prices : ExtInboxWindowPeak.Prices q r T) (clock : k+C+2*T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j<k+2 → r*j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k+1)).card=r*(k+1)+e) :
    r ≤ (bfs D V u (k+2)).card+(e+a) :=
  ExtInboxJointLevel.level_floor _ (ExtRestartClimb.withReturns_sound (ExtRegisteredTerminal.extra_sound q r))
    cert free hu reg r3 rq strip k1 half time ind tri fit slack prices clock low terminal

/-- info: 'LeanCH.BR.ExtInboxJointRegistered.level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_floor
end LeanCH.BR.ExtInboxJointRegistered
