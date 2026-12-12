import checkpoints.direct_capstone.DirectCH.SelectorDual
import checkpoints.direct_capstone.DirectCH.SelectorPacking

/-! # A single step is too restrictive at cutoff five

On the directed six-cycle the Gram row is (14,6,8,0,8,6). At each
pivot, both the pivot and its successor have strictly positive score.
The three-step packing selector still works on the very same graph.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.SelectorSix
open Finset Fin.NatCast
open scoped Fin.CommRing
noncomputable section

private abbrev V := Fin 6
private abbrev D := intervalCirculant 6 1

private lemma step : ∀ i j : V, D i j ↔ i + 1 = j := by decide +kernel

theorem free : IsQFree (intervalCirculant 6 1) 5 := by
  have walk (n : ℕ) (i j : V) (h : hasWalk D n i j) : i + (n : V) = j := by
    induction n generalizing i with
    | zero => simpa using (show i = j from h)
    | succ n ih =>
      obtain ⟨u, e, a⟩ := h
      rw [Nat.cast_succ, add_comm (n : V) 1, ← add_assoc, (step i u).mp e]
      exact ih u a
  intro n lo hi i h
  have e := walk n i i h
  have zero : (n : V) = 0 := add_left_cancel (e.trans (add_zero i).symm)
  interval_cases n <;> revert zero <;> decide +kernel

private def v (i : V) : Fin 11 → ℤ :=
  let a : V → ℤ := ![1,-1,1,-1,1,-1]
  let b : V → ℤ := ![2,1,-1,-2,-1,1]
  let c : V → ℤ := ![0,1,1,0,-1,-1]
  ![2,1,1,1,a i,a i,a i,b i,c i,c i,c i]

private def G (i k : V) := ∑ t, v i t * v k t

set_option maxHeartbeats 1800000 in
private lemma data : (∀ i k, 0 ≤ G i k) ∧ ∀ i : V,
    (∑ k, G i k) = 42 ∧ G i i = 14 ∧ G i (i+1) = 6 ∧ G i (i+1+1) = 8 := by
  decide +kernel

/-- No selector supported on the diagonal and arcs can pass all
entrywise nonnegative Gram tests, even on this tight interval. -/
theorem no_local :
    ¬ ∃ B, SelectorBound 5 (intervalCirculant 6 1) B ∧
      SelectorLocal (intervalCirculant 6 1) B := by
  intro proposed
  let w := fun i t => (v i t : ℝ)
  have gram (i k) : (∑ t, w i t * w k t) = (G i k : ℝ) := by simp [w, G]
  have nn (i k) : 0 ≤ ∑ t, w i t * w k t := by
    rw [gram]
    exact_mod_cast data.1 i k
  have bad (i j : V) (ok : i = j ∨ D i j) :
      (2 : ℝ) ≤ selectorCost 5 D (fun k => ∑ t, w i t * w k t) j := by
    have eq : outN D j = {j + 1} := by
      ext k
      simp [mem_outN, step, eq_comm]
    obtain ⟨s, d, b, c⟩ := data.2 i
    have total : (∑ k, (G i k : ℝ)) = 42 := by exact_mod_cast s
    simp only [selectorCost, eq, sum_singleton, gram, total, Nat.cast_ofNat]
    rcases ok with rfl | edge
    · norm_num [d, b]
    rw [← (step i j).mp edge]
    norm_num [b, c]
  have h := selectorLocal_iff.mp proposed 11 w nn (fun _ => 2) bad
  norm_num [V] at h

theorem radius_works :
    ∃ B, SelectorBound 5 (intervalCirculant 6 1) B ∧
      SelectorRadius 5 (intervalCirculant 6 1) B :=
  ⟨_, SelectorPacking.interval (by decide) (by decide)⟩

end
end LeanCH.DirectCapstone.SelectorSix
