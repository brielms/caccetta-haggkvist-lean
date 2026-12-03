import checkpoints.compromise_generic_20261201.cg_PairedLocalInterval

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Frame)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
variable {s : Frame} {y v : V}

/-- The two possible endpoint ranks of an adjacent pair of zero-return
maxima have an empty intersection at this width. -/
theorem no_arc_of_width (H : LocalMax A s y) (narrow : s.z<s.d)
    (width : s.d≤6*(s.d-s.z)+1) (other : Good A s v) : ¬A y v := by
  intro edge
  obtain ⟨lower,upper⟩ := H.interval narrow edge other
  omega

/-- The closed rows of all such maxima fit disjointly in the host.
The packing bound requires no table checks. -/
theorem packing_of_width (S : Finset V) (localData : ∀ u∈S, LocalMax A s u)
    (narrow : s.z<s.d) (width : s.d≤6*(s.d-s.z)+1) :
    S.card*(s.d+1)≤Fintype.card V := by
  have independent (u : V) (hu : u∈S) (v : V) (hv : v∈S) : ¬A u v :=
    no_arc_of_width (localData u hu) narrow width ⟨(localData v hv).full,(localData v hv).clear⟩
  have bound := independent_packing S independent (fun u hu _ _ _ => Or.inl (localData u hu).clear)
  have eq : (∑ u∈S, ((outN A u).card+1))=∑ _u∈S, (s.d+1) :=
    sum_congr rfl (fun u hu => by rw [(localData u hu).reg.degree])
  rw [eq] at bound
  simpa using bound

theorem at_most_two_at_54 (order : Fintype.card V=54) (S : Finset V)
    (localData : ∀ u∈S, LocalMax A ⟨18,20,15⟩ u) : S.card≤2 := by
  have bound := packing_of_width S localData (by decide) (by decide)
  change S.card*(18+1)≤Fintype.card V at bound
  omega

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.at_most_two_at_54' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.at_most_two_at_54
