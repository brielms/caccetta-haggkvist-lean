import checkpoints.shen_extension.TightCycleSuccessor
import LeanCH.BR.BRSubstitutionWalk
import LeanCH.BR.BRClosedNeighborhoodRepair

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

namespace MinimumTriple

def first : Finset ℕ := {0,4,8,14}
def second : Finset ℕ := {0,5,11,16}
def replacement : Finset ℕ := {0,3,8,14}
private def marked := insert 3 (first ∪ second)

private instance (G : CH.Digraph) (V C : Finset ℕ) : Decidable (Cycle G V 3 C) :=
  decidable_of_iff (C ⊆ V ∧ C.card = 4 ∧ (∀ x ∈ C, (outN G C x).card = 1) ∧
    ∀ x ∈ C, (ShenKernelHead.parents G C x).card = 1)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun c => ⟨c.sub,c.size,c.heads,c.incoming⟩⟩

/-- Exact incidences of the proposed move. The unaltered second cycle also
supplies the exterior branch 0→5→11→16→0 relative to the first cycle. -/
def Witness (G : CH.Digraph) (V : Finset ℕ) : Prop :=
  Cycle G V 3 first ∧ Cycle G V 3 second ∧ first ∩ second = {0} ∧
  G 0 5 = true ∧ G 5 11 = true ∧ G 11 16 = true ∧ G 16 0 = true ∧
  3 ∈ V \ (first ∪ second) ∧ G 0 3 = true ∧
  outN G ((first ∪ second) \ {0}) 3 = {4,5,8} ∧
  Cycle G V 3 replacement ∧ replacement ∩ second = {0} ∧
  3 ∈ replacement ∧ 4 ∈ V \ (replacement ∪ second) ∧ G 0 4 = true ∧
  outN G ((replacement ∪ second) \ {0}) 4 = {5,8} ∧
  (outN G (V \ ((first ∪ second) \ {0})) 3).card = 3

/-- Both walks use the fixed original labels required by the single-anchor branch. -/
theorem in_minimization {G V} (data : Witness G V) :
    (∃ z ∈ V \ first, ∃ p ∈ V \ first, G 0 z = true ∧ G p 0 = true ∧
      Walk G (V \ first) z p (3-1) ∧ z ∈ second ∧ p ∈ second) ∧
    Walk G (V \ (first ∪ second)) 0 3 1 ∧ 3 ≤ (outN G ((first ∪ second) \ {0}) 3).card := by
  obtain ⟨_,B,_,start,e₁,e₂,finish,yv,arc,targets,_⟩ := data
  have outside (x : ℕ) (hx : x ∈ second) (off : x ∉ first) : x ∈ V \ first :=
    mem_sdiff.mpr ⟨B.sub hx,off⟩
  have path : Walk G (V \ (first ∪ second)) 0 3 1 := .step yv arc (.refl _)
  refine ⟨⟨5,outside 5 (by decide) (by decide),
    16,outside 16 (by decide) (by decide),start,finish,?_,by decide,by decide⟩,path,?_⟩
  · exact .step (outside 11 (by decide) (by decide)) e₁
      (.step (outside 16 (by decide) (by decide)) e₂ (.refl _))
  · rw [targets]
    decide

/-- The lower bound ranges over all anchors, pairs and endpoints. Even
allowing arbitrary cycle sets cannot produce a zero-length replacement. -/
theorem no_shorter {G : CH.Digraph} {V A B : Finset ℕ} {a y h : ℕ}
    (single : A ∩ B = {a}) (ext : y ∈ V \ (A ∪ B))
    (path : Walk G (V \ (A ∪ B)) a y h) : 1 ≤ h := by
  cases path with
  | refl =>
    have both : a ∈ A ∩ B := single ▸ mem_singleton_self a
    exact False.elim ((mem_sdiff.mp ext).2 (mem_union_left _ (mem_inter.mp both).1))
  | step => omega

private theorem marked_free : QFree D marked 3 := by
  let phase (x : ℕ) := if x ≤ 14 then x else x+1
  apply qfree_of_bounded_modular_steps (N:=19) (d:=6) (by decide) phase
  have checks : ∀ u ∈ marked, ∀ v ∈ marked, D u v = true →
      ∃ j ∈ Icc 1 6, Nat.ModEq 19 (phase u+j) (phase v) := by decide
  intro u hu v hv e
  obtain ⟨j,hj,step⟩ := checks u hu v hv e
  exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,step⟩

/-- At order 18 and degree 6, even the entire marked configuration is
triangle-free, and no walk using 0→3 or any of the three target arcs can close in three.
The graph has a triangle elsewhere. Deleting the six private vertices
leaves the right order for degree four but only three heads at row 3. -/
theorem critical_stall :
    ∃ G, Witness G (range 18) ∧ OutEq 6 G (range 18) ∧ QFree G (insert 3 (first ∪ second)) 3 ∧
      (∀ h, Walk G (range 18) 3 0 h → 3 < h+1) ∧
      (∀ t ∈ ({4,5,8} : Finset ℕ), ∀ h, Walk G (range 18) t 3 h → 3 < h+1) ∧
      ((range 18) \ ((first ∪ second) \ {0})).card = 3*4 ∧ Walk G (range 18) 0 0 3 := by
  refine ⟨D,?_,?_,marked_free,?_,?_,?_,?_⟩
  · unfold Witness
    decide
  · change ∀ x ∈ range 18, (outN D (range 18) x).card = 6
    decide
  · intro h back
    exact slow_arc (q:=3) (r:=6) (k:=3) id steps (by decide) (by decide) (by decide) (by decide) back
  · intro t ht h back
    have offsets : ∀ x ∈ ({4,5,8} : Finset ℕ), ∃ j ∈ Icc 1 5, Nat.ModEq 18 (3+j) x := by decide
    obtain ⟨j,hj,shift⟩ := offsets t ht
    exact slow_arc (q:=3) (r:=6) id steps (by simpa only [mem_range] using
      (show ∀ x ∈ ({4,5,8} : Finset ℕ), x < 18 by decide) t ht) (mem_Icc.mp hj).1
      (by have := (mem_Icc.mp hj).2; omega) shift back
  · decide
  · exact .step (b:=6) (by decide) (by decide) (.step (b:=12) (by decide) (by decide)
      (.step (by decide) (by decide) (.refl 0)))

/-- The same minimum and failed replacement occur in a globally triangle-free
graph of degree six on 19 vertices, and on 18 vertices after one row-degree
unit is lost. These retain the labels of the exact-order control. -/
theorem free_stall :
    ∃ G, Witness G (range 19) ∧ OutEq 6 G (range 19) ∧ QFree G (range 19) 3 ∧
      Witness G (range 18) ∧ QFree G (range 18) 3 ∧
      (∀ x ∈ range 18, 5 ≤ (outN G (range 18) x).card) ∧ (outN G (range 18) 12).card = 5 := by
  let G := ClosedNeighborhoodRepair.graph 3 6
  have free : QFree G (range 19) 3 := ClosedNeighborhoodRepair.free 3 6
  refine ⟨G,?_,?_,free,?_,free.mono_set (by decide),?_,?_⟩
  · unfold Witness
    decide
  · change ∀ x ∈ range 19, (outN G (range 19) x).card = 6
    decide
  · unfold Witness
    decide
  · decide
  · decide

/-- info: 'LeanCH.BR.FanRing.EndpointChoiceControl.MinimumTriple.critical_stall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_stall
/-- info: 'LeanCH.BR.FanRing.EndpointChoiceControl.MinimumTriple.free_stall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms free_stall

end MinimumTriple

end LeanCH.BR.FanRing.EndpointChoiceControl
