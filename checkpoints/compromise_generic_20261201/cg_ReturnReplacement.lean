import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- At a root attaining a universal return-count ceiling, each of its heads
reaches each nonreturning neutral in one or two steps. The return count may
be positive, and the indegree threshold is unchanged by this replacement. -/
theorem reach_of_return_ceiling (g : Regular A d) (pos : 0<d) {y a x : V} (head : A y a)
    (outside : x∈neutral A y) (unmarked : x∉mark A y true)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      (inN E y).card=(inN A y).card → (mark E y true).card≤(mark A y true).card) :
    A a x ∨ ∃ m, A a m ∧ A m x := by
  classical
  obtain ⟨xy,noXY,noYX⟩ := (neutral_iff ..).mp outside
  have ay : a≠y := by rintro rfl; exact g.digon _ _ head head
  have xa : x≠a := by rintro rfl; exact noYX head
  have absent : ¬A x a := fun e => unmarked (mem_filter.mpr ⟨outside,Or.inr
    ⟨a,mem_inter.mpr ⟨(mem_outN ..).mpr e,(mem_outN ..).mpr head⟩⟩⟩)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(outN A x).card by rw [g.degree]; exact pos)
  by_contra! miss
  let E := replace A x b a
  have safe : Regular E d := regular_replace g ((mem_outN ..).mp hb) absent xa miss.1 miss.2
  have incoming : inN E y=inN A y := by ext u; by_cases ux : u=x <;> simp [E,replace,ux,ay.symm,noXY]
  have rows {u : V} (ux : u≠x) : outN E u=outN A u := by ext v; simp [E,replace,ux]
  have neutral_eq : neutral E y=neutral A y := by simp only [neutral,available,incoming,rows xy.symm]
  have hit : x∈mark E y true := mem_filter.mpr ⟨neutral_eq ▸ outside,Or.inr ⟨a,mem_inter.mpr
    ⟨(mem_outN ..).mpr (by simp [E,replace]),rows xy.symm ▸ (mem_outN ..).mpr head⟩⟩⟩
  have sub : insert x (mark A y true) ⊆ mark E y true := by
    intro u hu
    rcases mem_insert.mp hu with rfl|old
    · exact hit
    have ux : u≠x := by rintro rfl; exact unmarked old
    simpa only [mark,mem_filter,neutral_eq,rows ux,rows xy.symm] using old
  have more := card_le_card sub
  rw [card_insert_of_notMem unmarked] at more
  have bound := ceiling E safe (congrArg card incoming)
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.reach_of_return_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.reach_of_return_ceiling