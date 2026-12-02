import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

namespace CH.TriangleWeights.PrimeExample
open Finset

def out : Fin 7 → Finset (Fin 7) := ![{2},{2,3},{3,5},{5},{0,1,2,3},{6},{0,1,4}]
def w : Fin 7 → ℕ := ![2,1,4,1,2,5,5]

def incoming (x : Fin 7) := ∑ u, if x∈out u then w u else 0
def outgoing (x : Fin 7) := ∑ u∈out x, w u
def neutral (x : Fin 7) := ∑ u, if u≠x ∧ x∉out u ∧ u∉out x then w u else 0

/-- Equality of the incoming and neutral masses does not imply equality of
incoming and outgoing masses, even on a strongly connected prime support. -/
theorem imbalance : (∀ u, 0<w u) ∧ (∀ u, incoming u=neutral u) ∧ outgoing 0 < incoming 0 := by decide

theorem oriented_triangle_free : (∀ u v, v∈out u → u∉out v) ∧
    (∀ u v z, v∈out u → z∈out v → u∉out z) := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- Every proper nonempty subset has an outgoing edge, and every proper
subset of size at least two is distinguished from outside. -/
theorem prime_strong :
    let labels := List.finRange 7
    labels.sublists.all (fun S => S.isEmpty || S.length==7 ||
      (S.any (fun u => labels.any (fun x => !S.contains x && decide (x∈out u))) &&
        (S.length==1 || S.any (fun u => S.any (fun v => labels.any (fun x =>
          !S.contains x && decide ((x∈out u ∧ x∉out v) ∨ (u∈out x ∧ v∉out x)))))))) = true := by decide

end CH.TriangleWeights.PrimeExample

/-- info: 'CH.TriangleWeights.PrimeExample.prime_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleWeights.PrimeExample.prime_strong
