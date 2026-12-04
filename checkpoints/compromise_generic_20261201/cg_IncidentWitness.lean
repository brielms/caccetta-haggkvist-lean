import checkpoints.compromise_generic_20261201.cg_TripleWitness

namespace CH.CompromiseGeneric.Ports
open Finset
open CH.CompromiseEleven.Flags (tripleCode reversePair canonicalKey sampleKey sampleKey_pair mode)

def present (key group orientation : Nat) :=
  (key/108%4==group && key%3==orientation) || (key/27%4==group && key/3%3==orientation)

private theorem present_code {a b c ab ac bc j m : ℕ} (hb : b<4) (hc : c<4) (h₁ : ab<3) (h₂ : ac<3) (h₃ : bc<3) :
    present (tripleCode a b c ab ac bc) j m=true ↔ (b=j ∧ ab=m) ∨ (c=j ∧ ac=m) := by
  let k := tripleCode a b c ab ac bc
  have B : k/108%4=b := by dsimp [k,tripleCode]; omega
  have C : k/27%4=c := by dsimp [k,tripleCode]; omega
  have p : k%3=ab := by dsimp [k,tripleCode]; omega
  have q : k/3%3=ac := by dsimp [k,tripleCode]; omega
  change present k j m=true ↔ _
  simp [present,B,C,p,q]

theorem incident_of_present {V : Type*} [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    (di : ∀ u v, A u v → ¬A v u) (col : V → ℕ) (T : Finset V) (size : T.card=3)
    (bound : ∀ v∈T, col v<4) {u : V} (hu : u∈T) {j m : ℕ} (hit : present (sampleKey A col T u) j m=true) :
    ∃ v∈T, v≠u ∧ col v=j ∧ mode A u v=m := by
  have two : (T.erase u).card=2 := by rw [card_erase_of_mem hu,size]
  obtain ⟨b,c,ne,eq⟩ := card_eq_two.mp two
  have mb := mem_erase.mp (show b∈T.erase u from eq ▸ by simp)
  have mc := mem_erase.mp (show c∈T.erase u from eq ▸ by simp)
  have trit (x y : V) : mode A x y<3 := by unfold mode; split_ifs <;> decide
  have r : reversePair (mode A b c)<3 := by unfold mode; split_ifs <;> decide
  rw [sampleKey_pair di col T u b c ne eq] at hit
  unfold CH.CompromiseEleven.Flags.populationKey canonicalKey at hit
  rcases le_total (tripleCode (col u) (col b) (col c) (mode A u b) (mode A u c) (mode A b c))
    (tripleCode (col u) (col c) (col b) (mode A u c) (mode A u b) (reversePair (mode A b c))) with le|le
  · rw [min_eq_left le] at hit
    rcases (present_code (bound _ mb.2) (bound _ mc.2) (trit _ _) (trit _ _) (trit _ _)).mp hit with h|h
    · exact ⟨b,mb.2,mb.1,h⟩
    · exact ⟨c,mc.2,mc.1,h⟩
  · rw [min_eq_right le] at hit
    rcases (present_code (bound _ mc.2) (bound _ mb.2) (trit _ _) (trit _ _) r).mp hit with h|h
    · exact ⟨c,mc.2,mc.1,h⟩
    · exact ⟨b,mb.2,mb.1,h⟩

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.incident_of_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.incident_of_present
