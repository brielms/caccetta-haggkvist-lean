import checkpoints.laws_external_20261130.results.ext_inbox_prefix_c2

namespace LeanCH.BR.ExtInboxPrefixC2
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ExtInboxJointLevel

/-- Every completed terminal-only level is already a completed all-prefix level. -/
theorem inherit_level {q r k a T : ℕ}
    (old : Level (ExtRegisteredTerminal.registered q r) q r k a T) :
    Level (rule q r) q r k a T := by
  intro s live
  obtain ⟨zero,one,er,pos,order,steps,peak,areas,hit⟩ := live
  apply old s
  refine ⟨zero,one,er,pos,order,steps,peak,areas,?_⟩
  exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hit).2).1

theorem level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (cert : Level (rule q r) q r k a T)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ z ∈ V, (outN D V z).card = r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (k1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2) (time : k + 3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r)
    (slack : r + T + 1 ≤ q) (prices : ExtInboxWindowPeak.Prices q r T) (clock : k + C + 2*T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    r ≤ (bfs D V u (k+2)).card+(e+a) := by
  by_contra! short
  obtain ⟨s,_,live⟩ := failed_trace free hu reg r3 rq strip k1 half time ind
    tri fit slack prices clock low terminal short
  exact cert s live

/-- info: 'LeanCH.BR.ExtInboxPrefixC2.inherit_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inherit_level
/-- info: 'LeanCH.BR.ExtInboxPrefixC2.level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_floor
end LeanCH.BR.ExtInboxPrefixC2
