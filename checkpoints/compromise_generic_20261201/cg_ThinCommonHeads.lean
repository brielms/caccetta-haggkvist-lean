import checkpoints.compromise_generic_20261201.cg_ThinPreserving

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d h t : ℕ}

/-- Preserve the indegree of one anchor and any prescribed common heads
of a neutral pair when reducing all rows to the minimum degree. -/
theorem thin_common_heads (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (positive : 0<d) {y x : V} (non : x∈neutral A y)
    (W : Finset V) (sub : W⊆outN A x∩outN A y) (size : W.card≤d) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧ inN E y=inN A y ∧
      x∈neutral E y ∧ W⊆outN E x∩outN E y := by
  obtain ⟨xy,noXY,noYX⟩ := (neutral_iff ..).mp non
  let P := fun u => if u=x ∨ u=y then W else if A u y then {y} else ∅
  have below (u : V) : P u⊆outN A u := by
    dsimp only [P]; split_ifs with inPair arc
    · rcases inPair with rfl|rfl
      · exact sub.trans inter_subset_left
      · exact sub.trans inter_subset_right
    · exact singleton_subset_iff.mpr ((mem_outN ..).mpr arc)
    · exact empty_subset _
  have width (u : V) : (P u).card≤d := by
    dsimp only [P]; split_ifs
    · exact size
    · rw [card_singleton]; omega
    · simp
  obtain ⟨E,dec,g,off,keep⟩ := thin_preserving di tri degree P below width
  let _ := dec
  refine ⟨E,dec,g,?_,(neutral_iff ..).mpr ⟨xy,fun e => noXY (off _ _ e),fun e => noYX (off _ _ e)⟩,?_⟩
  · ext u; simp only [mem_inN]
    refine ⟨off _ _,fun e => (mem_outN ..).mp (keep u ?_)⟩
    have ux : u≠x := by rintro rfl; exact noXY e
    have uy : u≠y := by rintro rfl; exact di _ _ e e
    simp [P,ux,uy,e]
  · intro a m
    exact mem_inter.mpr ⟨keep x (by simp [P,m]),keep y (by simp [P,m])⟩

theorem transfer_common_bound (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (room : t<d)
    (bound : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d → ∀ u v, (inN E u).card=h →
      v∈neutral E u → (outN E v∩outN E u).card≤t) {y x : V} (full : (inN A y).card=h) (non : x∈neutral A y) :
    (outN A x∩outN A y).card≤t := by
  by_contra! more
  obtain ⟨W,sub,size⟩ := exists_subset_card_eq more
  obtain ⟨E,dec,g,inc,ne,keep⟩ := thin_common_heads di tri degree (by omega) non W sub (by omega)
  let _ := dec
  have cap := bound E g y x (by rw [inc,full]) ne
  have lower := card_le_card keep
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.transfer_common_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.transfer_common_bound
