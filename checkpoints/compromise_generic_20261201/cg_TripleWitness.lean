import checkpoints.compromise_generic_20261201.cg_TwoGroupTable
import checkpoints.compromise_eleven_20261201.el_FlagPattern

namespace CH.CompromiseGeneric.TwoGroup
open Finset
open CH.CompromiseEleven.Flags (tripleCode reversePair canonicalKey sampleKey sampleKey_pair populationKey mode)

theorem sees_triple {a b c ab ac bc group : ℕ} (hb : b < 4) (hc : c < 4)
    (h₁ : ab < 3) (h₂ : ac < 3) (h₃ : bc < 3) :
    sees (tripleCode a b c ab ac bc) group = true ↔
      (b = group ∧ ab = 1) ∨ (c = group ∧ ac = 1) := by
  let k := tripleCode a b c ab ac bc
  have B : k/108%4 = b := by dsimp [k,tripleCode]; omega
  have C : k/27%4 = c := by dsimp [k,tripleCode]; omega
  have p : k%3 = ab := by dsimp [k,tripleCode]; omega
  have q : k/3%3 = ac := by dsimp [k,tripleCode]; omega
  change sees k group = true ↔ _
  simp [sees,B,C,p,q]

theorem sees_canonical {a b c ab ac bc group : ℕ} (hb : b < 4) (hc : c < 4)
    (h₁ : ab < 3) (h₂ : ac < 3) (h₃ : bc < 3)
    (witness : sees (canonicalKey a b c ab ac bc) group = true) :
    (b = group ∧ ab = 1) ∨ (c = group ∧ ac = 1) := by
  unfold canonicalKey at witness
  rcases le_total (tripleCode a b c ab ac bc) (tripleCode a c b ac ab (reversePair bc)) with le | le
  · rw [min_eq_left le] at witness
    exact (sees_triple hb hc h₁ h₂ h₃).mp witness
  · rw [min_eq_right le] at witness
    have r : reversePair bc < 3 := by
      rcases (show bc = 0 ∨ bc = 1 ∨ bc = 2 by omega) with rfl | rfl | rfl <;> decide
    exact ((sees_triple hc hb h₂ h₁ r).mp witness).symm

theorem actual_head {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    (di : ∀ x y, adj x y → ¬ adj y x) (col : V → ℕ) (T : Finset V) (size : T.card = 3)
    (bound : ∀ v ∈ T, col v < 4) {u : V} (hu : u ∈ T) {i : ℕ}
    (hit : sees (sampleKey adj col T u) i = true) : ∃ v ∈ T, adj u v ∧ col v = i := by
  have two : (T.erase u).card = 2 := by rw [card_erase_of_mem hu,size]
  obtain ⟨b,c,ne,eq⟩ := card_eq_two.mp two
  have mb : b ∈ T := (mem_erase.mp (show b ∈ T.erase u from eq ▸ by simp)).2
  have mc : c ∈ T := (mem_erase.mp (show c ∈ T.erase u from eq ▸ by simp)).2
  have trit (x y : V) : mode adj x y < 3 := by unfold mode; split_ifs <;> decide
  have arc (x y : V) : mode adj x y = 1 ↔ adj x y := by unfold mode; split_ifs <;> simp_all
  rw [sampleKey_pair di col T u b c ne eq] at hit
  rcases sees_canonical (bound _ mb) (bound _ mc) (trit u b) (trit u c) (trit b c) hit with h | h
  · exact ⟨b,mb,(arc _ _).mp h.2,h.1⟩
  · exact ⟨c,mc,(arc _ _).mp h.2,h.1⟩

end CH.CompromiseGeneric.TwoGroup
