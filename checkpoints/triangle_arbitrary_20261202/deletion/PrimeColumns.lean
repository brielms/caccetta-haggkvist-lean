import checkpoints.triangle_arbitrary_20261202.deletion.PrimeSupport
import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.TriangleWeights.PrimeExample
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot

private def mass (f : Fin 7 → Fin 3) (j : Fin 3) := ∑ i, if f i=j then w i else 0
private def allowed (f : Fin 7 → Fin 3) := ∀ i j, f i=1 → f j=2 → i∉out j
private instance (f : Fin 7 → Fin 3) : Decidable (allowed f) :=
  inferInstanceAs (Decidable (∀ i j, f i=1 → f j=2 → i∉out j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem forbidden : ∀ a b c e h : Fin 3,
    let f : Fin 7 → Fin 3 := ![a,0,b,c,2,e,h]
    allowed f → mass f 1 ≠ mass f 0 := by decide

private theorem column {f : Fin 7 → Fin 3} (ok : allowed f) (same : mass f 1=mass f 0)
    (back : f 4=2) : f 1=2 := by
  by_contra wrong
  have n1 : f 1≠1 := fun h => ok 1 4 h back (by decide)
  have z1 : f 1=0 := by omega
  have form : f=![f 0,0,f 2,f 3,2,f 5,f 6] := by funext i; fin_cases i <;> simp [back,z1]
  exact forbidden (f 0) (f 2) (f 3) (f 5) (f 6) (form ▸ ok) (form ▸ same)

/-- Balance on every column of a host forces mark 4 to have
strictly fewer parents than mark 1. There is no
degree or order restriction on this obstruction. -/
theorem different_indegrees {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (m : Fin 7 → V) (inside : ∀ i j, A (m i) (m j) ↔ j∈out i)
    (balance : ∀ x, (∑ i, if A (m i) x then w i else 0) =
      ∑ i, if x∈MaxRoot.neutral A (m i) then w i else 0) :
    (inN A (m 4)).card < (inN A (m 1)).card := by
  have sub : inN A (m 4) ⊆ inN A (m 1) := by
    intro x hx
    have b4 := (mem_inN ..).mp hx
    apply (mem_inN ..).mpr
    by_cases marked : ∃ i, m i=x
    · obtain ⟨i,rfl⟩ := marked
      exact (inside i 1).mpr ((show ∀ j : Fin 7, 4∈out j → 1∈out j by decide) i ((inside i 4).mp b4))
    · let f (i : Fin 7) : Fin 3 := if A (m i) x then 1 else if A x (m i) then 2 else 0
      have hit (i : Fin 7) : f i=1 ↔ A (m i) x := by simp [f]; split_ifs <;> simp_all
      have back (i : Fin 7) : f i=2 ↔ A x (m i) := by
        by_cases h : A (m i) x
        · simp [f,h,di _ _ h]
        · by_cases b : A x (m i) <;> simp [f,h,b]
      have none (i : Fin 7) : f i=0 ↔ x∈MaxRoot.neutral A (m i) := by
        rw [RowReplacement.neutral_iff]
        have ne : x≠m i := fun eq => marked ⟨i,eq.symm⟩
        by_cases h : A (m i) x <;> by_cases b : A x (m i) <;> simp [f,h,b,ne]
      have ok : allowed f := fun i j hi hj edge =>
        tri _ _ _ ((hit i).mp hi) ((back j).mp hj) ((inside j i).mpr edge)
      have same : mass f 1=mass f 0 := by simpa only [mass,hit,none] using balance x
      exact (back 1).mp (column ok same ((back 4).mpr b4))
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eq
  have member : m 4∈inN A (m 1) := (mem_inN ..).mpr ((inside 4 1).mpr (by decide))
  have self := (mem_inN ..).mp (show m 4∈inN A (m 4) by rw [eq]; exact member)
  exact di _ _ self self

end CH.TriangleWeights.PrimeExample

/-- info: 'CH.TriangleWeights.PrimeExample.different_indegrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleWeights.PrimeExample.different_indegrees
