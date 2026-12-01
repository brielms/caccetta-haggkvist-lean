import checkpoints.laws_external_20261130.results.ext_inbox_degree_assembly
import checkpoints.laws_external_20261130.results.ext_residual

namespace LeanCH.BR.ExtInboxDegreeAssembly
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ExtDeepFloor
open ExtOddAllowance (allowance)

/-- An empty existing exact-width residual pays the stronger zero-allowance
    target on the same regular graph where the earlier floors hold. -/
theorem successor_of_empty_residual {q r k : ℕ} (r2 : 2≤r) (rq : r≤q)
    (strip : q≤2*r-6) (half : k+2≤q-q/2)
    (empty : ∀ ws, ¬ExtResidual.Residual q r k ws) : Successor q r k := by
  intro D V u e free hu reg low prev
  by_contra! short
  have next := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k+1)
  change (puncture D V u (k+2)).card=(puncture D V u (k+1)).card+(bfs D V u (k+2)).card at next
  obtain ⟨ws,h⟩ := ExtResidualCore.failure_profile (ExtResidual.degrees_sound rq)
    (ExtRestartClimb.withReturns_sound (ExtRegisteredTerminal.extra_sound q r)) free hu
    (fun v hv => (reg v hv).ge) (reg u hu) r2 rq strip half low
    (by rw [next,prev,Nat.mul_succ r (k+1)]; omega)
  exact empty ws h

theorem ch_of_direct_or_residual {q r : ℕ} (r3 : 3≤r) (rq : r≤q)
    (pass : ∀ k, K q r<k+2 → k+2≤q-q/2 →
      Direct q r k (allowance q (k+2)) ∨ ∀ ws, ¬ExtResidual.Residual q r k ws) :
    CHdegAt q r := by
  by_cases strip : q≤2*r-6
  · apply ch_of_successors (by omega) rq
    intro k deep half
    obtain direct | empty := pass k deep half
    · exact successor_of_direct r3 rq strip half direct
    · exact successor_of_empty_residual (by omega) rq strip half empty
  · exact ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

#print axioms successor_of_empty_residual
#print axioms ch_of_direct_or_residual
end LeanCH.BR.ExtInboxDegreeAssembly
