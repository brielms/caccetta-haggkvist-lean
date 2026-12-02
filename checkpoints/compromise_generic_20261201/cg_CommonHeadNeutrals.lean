import checkpoints.compromise_generic_20261201.cg_PartnerPaths
import checkpoints.compromise_generic_20261201.cg_PartialBudget

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Every common head must avoid the intermediate vertices on two-step
paths from y to x. Its row therefore uses at least one more neutral of y
than there are such intermediate vertices. -/
theorem common_head_neutral_count (g : RowReplacement.Regular A d) {y x w : V}
    (yw : A y w) (xw : A x w) :
    (inN A x∩outN A y).card+1≤(outN A w∩neutral A y).card := by
  let R := outN A y
  let P := inN A x∩R
  let T := outN A w∩R
  have wP : w∉P := fun hw => g.digon _ _ xw ((mem_inN ..).mp (mem_inter.mp hw).1)
  have wT : w∉T := fun hw => (fun e => g.digon w w e e) ((mem_outN ..).mp (mem_inter.mp hw).1)
  have dis : Disjoint P T := disjoint_left.mpr fun u up ut =>
    g.triangle x w u xw ((mem_outN ..).mp (mem_inter.mp ut).1) ((mem_inN ..).mp (mem_inter.mp up).1)
  have inside : insert w (P∪T)⊆R := insert_subset_iff.mpr ⟨(mem_outN ..).mpr yw,union_subset inter_subset_right inter_subset_right⟩
  have cap := card_le_card inside
  rw [card_insert_of_notMem (by simpa only [mem_union,not_or] using And.intro wP wT),card_union_of_disjoint dis] at cap
  have av := row_heads_available g.digon g.triangle y ((mem_outN ..).mpr yw)
  have partition : T∪(outN A w∩neutral A y)=outN A w := by
    ext u
    simp only [T,mem_union,mem_inter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h; by_cases r : u∈R
      · exact Or.inl ⟨h,r⟩
      · exact Or.inr ⟨h,mem_sdiff.mpr ⟨av h,r⟩⟩
  have apart : Disjoint T (outN A w∩neutral A y) :=
    disjoint_left.mpr fun _ hr hz => (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_inter.mp hr).2
  have count := congrArg card partition
  rw [card_union_of_disjoint apart,g.degree] at count
  have root : R.card=d := g.degree y
  change P.card+1≤_
  omega

theorem common_head_unmarked_count (g : RowReplacement.Regular A d) {y x w : V}
    (yw : A y w) (xw : A x w) (single : mark A y true={x}) :
    (inN A x∩outN A y).card+1≤(outN A w∩unmarked A y).card := by
  have eq : outN A w∩unmarked A y=outN A w∩neutral A y := by
    ext u
    simp only [unmarked,single,mem_inter,mem_sdiff,mem_singleton]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun e => g.digon _ _ xw (e ▸ (mem_outN ..).mp h.1)⟩⟩
  rw [eq]
  exact common_head_neutral_count g yw xw

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.common_head_unmarked_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.common_head_unmarked_count
