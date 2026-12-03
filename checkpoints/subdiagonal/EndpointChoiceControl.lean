import checkpoints.subdiagonal.ExteriorExcursion
import LeanCH.BR.BRSubstitutionWalk

namespace LeanCH.BR.FanRing.EndpointChoiceControl
open Finset BRq2 BRq3 ShenCycleSuccessor

/-- At the exact modulus qr a positive excursion starting with a smaller
advance cannot close in q steps, regardless of how its return path is chosen. -/
theorem slow_arc {D : CH.Digraph} {V : Finset ℕ} {q r x y k h : ℕ}
    (phase : ℕ → ℕ)
    (steps : ∀ u ∈ V, ∀ v ∈ V, D u v = true →
      ∃ j, 1 ≤ j ∧ j ≤ r ∧ Nat.ModEq (q*r) (phase u+j) (phase v))
    (yv : y ∈ V) (pos : 0 < k) (slow : k < r)
    (arc : Nat.ModEq (q*r) (phase x+k) (phase y))
    (back : Walk D V y x h) : q < h+1 := by
  by_contra! short
  obtain ⟨t,_,bound,trace⟩ := back.bounded_modular_steps phase steps yv
  have turn : Nat.ModEq (q*r) (phase x+(k+t)) (phase x) := by
    simpa only [Nat.add_assoc] using (arc.add_right t).trans trace
  have div : q*r ∣ k+t := by simpa using turn.symm.dvd'
  have wrap := Nat.le_of_dvd (by omega : 0 < k+t) div
  have room := Nat.mul_le_mul_right r short
  rw [Nat.add_mul,one_mul] at room
  omega

private def D : CH.Digraph := fun x y =>
  decide (x < 18 ∧ y ∈ (Icc 1 6).image (fun j => (x+j)%18))
private def M : Finset ℕ := {0,5,11,16}

private theorem steps (u) (_ : u ∈ range 18) (v) (vv : v ∈ range 18) (edge : D u v = true) :
    ∃ j, 1 ≤ j ∧ j ≤ 6 ∧ Nat.ModEq (3*6) (u+j) v := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp (of_decide_eq_true edge).2
  exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,by
    change (u+j)%18 = v%18
    rw [Nat.mod_eq_of_lt (mem_range.mp vv)]
    exact eq⟩

/-- All 18 rows have degree six. The four-cycle is induced. On the exterior
path 1→7→13 the labels at both ends have exactly the two indicated choices.
Any walk using any of those attachment arcs takes at least four steps to
close. The same exterior path, closed with 13→1, is a triangle. -/
theorem critical_four_choices :
    ∃ (G : CH.Digraph) (C : Finset ℕ),
      C = {0,5,11,16} ∧ OutEq 6 G (range 18) ∧ Cycle G (range 18) 3 C ∧
      ShenKernelHead.parents G C 1 = {0,16} ∧ outN G C 13 = {0,16} ∧
      1 ∈ range 18 \ C ∧ Walk G (range 18 \ C) 1 13 2 ∧ G 13 1 = true ∧
      (∀ i ∈ ({0,16} : Finset ℕ), ∀ h, Walk G (range 18) 1 i h → 3 < h+1) ∧
      (∀ j ∈ ({0,16} : Finset ℕ), ∀ h, Walk G (range 18) j 13 h → 3 < h+1) := by
  refine ⟨D,M,rfl,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · change ∀ x ∈ range 18, (outN D (range 18) x).card = 6
    decide
  · decide
  · decide
  · change ∀ x ∈ M, (outN D M x).card = 1
    decide
  · decide
  · decide
  · decide
  · decide
  · exact .step (b:=7) (by decide) (by decide) (.step (by decide) (by decide) (.refl 13))
  · decide
  · intro i hi h back
    rcases mem_insert.mp hi with rfl | hi
    · exact slow_arc (q:=3) (r:=6) (k:=1) id steps (by decide) (by decide) (by decide) (by decide) back
    · obtain rfl := mem_singleton.mp hi
      exact slow_arc (q:=3) (r:=6) (k:=3) id steps (by decide) (by decide) (by decide) (by decide) back
  · intro j hj h back
    rcases mem_insert.mp hj with rfl | hj
    · exact slow_arc (q:=3) (r:=6) (k:=5) id steps (by decide) (by decide) (by decide) (by decide) back
    · obtain rfl := mem_singleton.mp hj
      exact slow_arc (q:=3) (r:=6) (k:=3) id steps (by decide) (by decide) (by decide) (by decide) back

/-- info: 'LeanCH.BR.FanRing.EndpointChoiceControl.critical_four_choices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_four_choices

end LeanCH.BR.FanRing.EndpointChoiceControl
