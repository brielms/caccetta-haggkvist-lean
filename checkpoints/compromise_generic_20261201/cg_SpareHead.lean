import checkpoints.compromise_generic_20261201.cg_ReturnReplacement
import checkpoints.compromise_generic_20261201.cg_SecondBudget

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Reserve one common head for each returning neutral. If there are fewer
returns than heads, another head can be dropped without losing any return. -/
theorem spare_head {y : V} (few : (mark A y true).card<(outN A y).card) :
    ∃ a∈outN A y, ∀ x∈mark A y true, ∃ b∈outN A y, b≠a ∧ A x b := by
  classical
  let M := mark A y true
  have hits {x : V} (hx : x∈M) : (outN A x∩outN A y).Nonempty :=
    (mem_filter.mp hx).2.resolve_left (by decide)
  let pick (x : V) := if hx : x∈M then (hits hx).choose else y
  have picked (x : V) (hx : x∈M) : pick x∈outN A x∩outN A y := by
    simpa only [pick,dite_eq_left hx] using (hits hx).choose_spec
  have less : (M.image pick).card<(outN A y).card := card_image_le.trans_lt few
  obtain ⟨a,ha,unused⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨a,ha,fun x hx => ⟨pick x,(mem_inter.mp (picked x hx)).2,?_,(mem_outN ..).mp (mem_inter.mp (picked x hx)).1⟩⟩
  rintro eq
  exact unused (eq ▸ mem_image_of_mem pick hx)

/-- If the return count is maximal among regular replacements at y, every
unmarked neutral must also reach y in two steps. It suffices that every old
head has a successor in the row and that there are fewer returns than heads. -/
theorem reverse_reach_of_spare (g : Regular A d) {y x : V} (outside : x∈neutral A y)
    (unmarked : x∉mark A y true) (few : (mark A y true).card<d)
    (inside : ∀ a∈outN A y, (outN A a∩outN A y).Nonempty)
    (ceiling : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      (inN E y).card=(inN A y).card → (mark E y true).card≤(mark A y true).card) :
    ∃ p, A x p ∧ A p y := by
  classical
  obtain ⟨xy,noXY,noYX⟩ := (neutral_iff ..).mp outside
  obtain ⟨a,ha,keep⟩ := spare_head (A:=A) (y:=y) (by rwa [g.degree])
  have ya := (mem_outN ..).mp ha
  have ay : a≠y := by rintro rfl; exact g.digon _ _ ya ya
  have ax : a≠x := by rintro rfl; exact noYX ya
  by_contra! miss
  let E := replace A y a x
  have clean : Regular E d := regular_replace g ya noYX xy.symm noXY miss
  have inc : inN E y=inN A y := by ext v; by_cases vy : v=y <;> simp [E,replace,vy,xy.symm,ay.symm]
  have old {u v : V} (uy : u≠y) : E u v ↔ A u v := by simp [E,replace,uy]
  have fresh {b : V} (ba : b≠a) (yb : A y b) : E y b := by simp [E,replace,ba,yb]
  have marked : a∈mark E y true := by
    obtain ⟨b,hb⟩ := inside a ha
    obtain ⟨ab,yb⟩ := mem_inter.mp hb
    have ab' := (mem_outN ..).mp ab
    have ba : b≠a := by rintro rfl; exact g.digon _ _ ab' ab'
    have ne : a∈neutral E y := (neutral_iff ..).mpr ⟨ay,fun back => g.digon _ _ ya ((old ay).mp back),
      by simp [E,replace,ax]⟩
    exact mem_filter.mpr ⟨ne,Or.inr ⟨b,mem_inter.mpr ⟨(mem_outN ..).mpr ((old ay).mpr ab'),
      (mem_outN ..).mpr (fresh ba ((mem_outN ..).mp yb))⟩⟩⟩
  have incl : insert a (mark A y true)⊆mark E y true := by
    intro u hu
    rcases mem_insert.mp hu with rfl|prior
    · exact marked
    obtain ⟨uy,uy',yu'⟩ := (neutral_iff ..).mp (mem_filter.mp prior).1
    have ux : u≠x := by rintro rfl; exact unmarked prior
    have ne : u∈neutral E y := (neutral_iff ..).mpr ⟨uy,fun back => uy' ((old uy).mp back),
      by simp [E,replace,ux,yu']⟩
    obtain ⟨b,hb,ba,ub⟩ := keep u prior
    exact mem_filter.mpr ⟨ne,Or.inr ⟨b,mem_inter.mpr ⟨(mem_outN ..).mpr ((old uy).mpr ub),
      (mem_outN ..).mpr (fresh ba ((mem_outN ..).mp hb))⟩⟩⟩
  have na : a∉mark A y true := fun m => ((neutral_iff ..).mp (mem_filter.mp m).1).2.2 ya
  have lower := card_le_card incl
  rw [card_insert_of_notMem na] at lower
  have upper := ceiling E clean (congrArg card inc)
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.reverse_reach_of_spare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.reverse_reach_of_spare
