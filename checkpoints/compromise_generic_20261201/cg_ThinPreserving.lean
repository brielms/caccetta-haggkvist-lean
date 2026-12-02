import checkpoints.compromise_generic_20261201.cg_ReturnCeiling
import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d h r : ℕ}

/-- Thin every outgoing row to degree d while preserving a prescribed set
of at most d heads at each vertex. -/
theorem thin_preserving (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (P : V → Finset V) (sub : ∀ u, P u⊆outN A u)
    (width : ∀ u, (P u).card≤d) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧ (∀ u v, E u v → A u v) ∧ ∀ u, P u⊆outN E u := by
  classical
  choose R keep bound size using fun u => exists_subsuperset_card_eq (sub u) (width u) (degree u)
  let E := fun u v => v∈R u
  have eq (u : V) : outN E u=R u := by ext v; simp [E]
  have below (u v : V) (e : E u v) : A u v := (mem_outN ..).mp (bound u e)
  exact ⟨E,inferInstance,⟨fun u v a b => di _ _ (below _ _ a) (below _ _ b),
    fun u v w a b c => tri _ _ _ (below _ _ a) (below _ _ b) (below _ _ c),
    fun u => (congrArg card (eq u)).trans (size u)⟩,below,fun u => eq u ▸ keep u⟩

/-- Preserve all parents of y and one shared-head witness for each vertex in
W. The original graph may have arbitrary excess outdegree. -/
theorem thin_witnesses (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (pos : 0<d) (y : V) (W : Finset V)
    (visible : W⊆mark A y true) (width : W.card≤d) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧ inN E y=inN A y ∧ W⊆mark E y true := by
  classical
  have common (u : V) (hu : u∈W) : (outN A u∩outN A y).Nonempty := by
    simpa using (mem_filter.mp (visible hu)).2
  let f := fun u => if hu : u∈W then (common u hu).choose else y
  have hits (u : V) (hu : u∈W) : f u∈outN A u∩outN A y := by
    simpa [f,hu] using (common u hu).choose_spec
  have non (u : V) (hu : u∈W) := (neutral_iff ..).mp (mem_filter.mp (visible hu)).1
  let P := fun u => if u=y then W.image f else if u∈W then {f u} else if A u y then {y} else ∅
  have sub (u : V) : P u⊆outN A u := by
    dsimp only [P]; split_ifs with eq hu e
    · subst u; exact fun x hx => by obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact (mem_inter.mp (hits v hv)).2
    · exact singleton_subset_iff.mpr (mem_inter.mp (hits u hu)).1
    · exact singleton_subset_iff.mpr ((mem_outN ..).mpr e)
    · exact empty_subset _
  have size (u : V) : (P u).card≤d := by
    dsimp only [P]; split_ifs
    · exact card_image_le.trans width
    · rw [card_singleton]; omega
    · rw [card_singleton]; omega
    · simp
  obtain ⟨E,dec,ok,below,keep⟩ := thin_preserving di tri degree P sub size
  let _ := dec
  have inc : inN E y=inN A y := by
    ext u; simp only [mem_inN]
    refine ⟨below u y,fun e => (mem_outN ..).mp (keep u ?_)⟩
    have uy : u≠y := by rintro rfl; exact di _ _ e e
    have off : u∉W := fun hu => (non u hu).2.1 e
    simp [P,uy,off,e]
  refine ⟨E,dec,ok,inc,?_⟩
  intro u hu
  have n := non u hu
  have root : f u∈outN E y := keep y (by simp [P,mem_image_of_mem f hu])
  have head : f u∈outN E u := keep u (by simp [P,n.1,hu])
  exact mem_filter.mpr ⟨(neutral_iff ..).mpr ⟨n.1,fun e => n.2.1 (below _ _ e),fun e => n.2.2 (below _ _ e)⟩,
    Or.inr ⟨f u,mem_inter.mpr ⟨head,root⟩⟩⟩

/-- A return ceiling for regular graphs applies unchanged to arbitrary graphs
of minimum outdegree d whenever r+1 witnesses can be protected in one row. -/
theorem transfer_returns (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (room : r<d)
    (bound : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      ∀ v, (inN E v).card=h → (mark E v true).card≤r) (y : V) (full : (inN A y).card=h) :
    (mark A y true).card≤r := by
  by_contra! more
  obtain ⟨W,sub,size⟩ := exists_subset_card_eq more
  obtain ⟨E,dec,g,inc,keep⟩ := thin_witnesses di tri degree (by omega) y W sub (by omega)
  let _ := dec
  have cap := bound E g y (by rw [inc,full])
  have l := card_le_card keep
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.transfer_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.transfer_returns
