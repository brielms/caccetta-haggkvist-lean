import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

namespace CH.TriangleWeights.Example
open Finset

/-- The eight labelled rows from the Colab search. -/
def rows : Fin 8 → Finset (Fin 8) := ![{3,7},{2,5},{4,6},{1,2},{0,6},{0,4},{0,7},{1,3}]

theorem graph_properties :
    (∀ u, (rows u).card=2) ∧ (∀ u v, v∈rows u → u∉rows v) ∧
      (∀ u v w, v∈rows u → w∈rows v → u∉rows w) := by decide

/-- These column sums are respectively incoming minus neutral weight and
incoming minus outgoing weight. Neutral vertices exclude the vertex itself. -/
def incomingMinusNeutral (u x : Fin 8) : ℤ :=
  if x∈rows u then 1 else if u≠x ∧ u∉rows x then -1 else 0

def incomingMinusOutgoing (u x : Fin 8) : ℤ :=
  (if x∈rows u then 1 else 0) - (if u∈rows x then 1 else 0)

def first : Fin 8 → ℕ := ![0,0,0,0,0,0,9,0]
def second : Fin 8 → ℕ := ![21,25,28,0,14,4,3,22]

private theorem unit_column : ∀ u : Fin 8, (∑ x,
    ((first x : ℤ)*incomingMinusNeutral u x+(second x : ℤ)*incomingMinusOutgoing u x))=1 := by decide

/-- Even relaxing strict second neighbours to all neutral vertices does not
make the two inequalities feasible with a common normalized weight. -/
theorem no_common_weights (p : Fin 8 → ℝ) (unit : ∑ u, p u=1)
    (neutral : ∀ x, ∑ u, p u*(incomingMinusNeutral u x : ℝ)≤0)
    (skew : ∀ x, ∑ u, p u*(incomingMinusOutgoing u x : ℝ)≤0) : False := by
  have bound : (∑ x, ((first x : ℝ)*(∑ u, p u*(incomingMinusNeutral u x : ℝ))+
      (second x : ℝ)*(∑ u, p u*(incomingMinusOutgoing u x : ℝ))))≤0 :=
    sum_nonpos (fun x _ => add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neutral x))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (skew x)))
  simp only [mul_sum,←sum_add_distrib] at bound
  rw [sum_comm] at bound
  have identity (u : Fin 8) : (∑ x, ((first x : ℝ)*(p u*(incomingMinusNeutral u x : ℝ))+
      (second x : ℝ)*(p u*(incomingMinusOutgoing u x : ℝ))))=p u := by
    have one : (∑ x, ((first x : ℝ)*(incomingMinusNeutral u x : ℝ)+
        (second x : ℝ)*(incomingMinusOutgoing u x : ℝ)))=1 := by exact_mod_cast unit_column u
    calc
      _ = ∑ x, p u*((first x : ℝ)*(incomingMinusNeutral u x : ℝ)+
          (second x : ℝ)*(incomingMinusOutgoing u x : ℝ)) := sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [←mul_sum,one,mul_one]
  simp_rw [identity] at bound
  linarith

end CH.TriangleWeights.Example

/-- info: 'CH.TriangleWeights.Example.no_common_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleWeights.Example.no_common_weights
