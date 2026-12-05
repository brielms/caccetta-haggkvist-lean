import checkpoints.laws_external_20261130.results.ext_inbox_prefix_returns
import checkpoints.laws_external_20261130.results.ext_registered_terminal
import checkpoints.laws_external_20261130.results.ext_inbox_graph_trace

namespace LeanCH.BR.ExtInboxPrefixC2
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxPrefixWindow ExtInboxJointLevel

def direct (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  windowRule q r ws last || ExtInboxPrefixReturns.scalar q r ws last

def rule (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  closePrefixes (direct q r) ws last || closePrefixes (ExtRegisteredTerminal.registered q r) ws last

theorem rule_sound {q r : ℕ} (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d) :
    ShapeClimbX.SoundX q r (rule q r) := by
  have ds : ShapeClimbX.SoundX q r (direct q r) := by
    intro D V u ws last free deg hu root obs cap hit
    rcases Bool.or_eq_true_iff.mp hit with win|ret
    · exact windowRule_sound q r D V u ws last free deg hu root obs cap win
    · exact ExtInboxPrefixReturns.scalar_sound ind D V u ws last free deg hu root obs cap ret
  intro D V u ws last free deg hu root obs cap hit
  rcases Bool.or_eq_true_iff.mp hit with arith|registered
  · exact closePrefixes_sound ds D V u ws last free deg hu root obs cap arith
  · exact closePrefixes_sound (ExtRestartClimb.withReturns_sound (ExtRegisteredTerminal.extra_sound q r))
      D V u ws last free deg hu root obs cap registered

/-- The very same rooted trace witnesses the previous floors and passes every prefix test. -/
theorem failed_trace {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ z ∈ V, (outN D V z).card = r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (k1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2) (time : k + 3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r)
    (slack : r + T + 1 ≤ q) (prices : ExtInboxWindowPeak.Prices q r T) (clock : k + C + 2*T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (short : (bfs D V u (k + 2)).card + (e + a) < r) :
    ∃ s : Trace r k, (∀ i, i < k+2 → (puncture D V u i).card=r*i+value s i) ∧
      Survives (rule q r) q r k a T s :=
  ExtInboxGraphTrace.failed_trace _ (rule_sound ind) free hu reg r3 rq strip k1 half time
    ind tri fit slack prices clock low terminal short

/-- info: 'LeanCH.BR.ExtInboxPrefixC2.rule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rule_sound
/-- info: 'LeanCH.BR.ExtInboxPrefixC2.failed_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms failed_trace
end LeanCH.BR.ExtInboxPrefixC2
