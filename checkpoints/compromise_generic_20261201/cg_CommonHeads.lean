import checkpoints.compromise_generic_20261201.cg_Frame

namespace CH.CompromiseGeneric.CommonHeads
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- If the outgoing arcs of Q avoid P, a low internal degree in Q gives
a packing inequality at every cutoff. P and Q may be arbitrary finite sets. -/
theorem packing {q d : ℕ} (P Q : Finset V) (sep : Disjoint P Q)
    (avoid : ∀ v∈Q, Disjoint (outN A v) P) (degree : ∀ v∈Q, d≤(outN A v).card)
    (low : ∃ v∈Q, q*(outN A v ∩ Q).card<Q.card) (pos : 0<q) :
    q*(P.card+d)+(q-1)*Q.card+1 ≤ q*Fintype.card V := by
  obtain ⟨v,hv,small⟩ := low
  let R := univ\(P∪Q)
  have sub : outN A v ⊆ Q∪R := by
    intro x hx
    by_cases inQ : x∈Q
    · exact mem_union_left _ inQ
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim
        (disjoint_left.mp (avoid v hv) hx) inQ⟩)
  have bound := (degree v hv).trans (degree_bound (outN A v) Q R sub)
  have count := card_sdiff_add_card_eq_card (s:=P∪Q) (subset_univ _)
  rw [card_union_of_disjoint sep,card_univ] at count
  change R.card+(P.card+Q.card)=Fintype.card V at count
  have scaled := Nat.mul_le_mul_left q bound
  have total := congrArg (fun x => q*x) count
  have offset := Nat.sub_add_cancel (show 1≤q by omega)
  nlinarith only [scaled,total,small,congrArg (fun x => x*Q.card) offset]

def closedParents (A : V → V → Prop) [DecidableRel A] (S : Finset V) := S ∪ S.biUnion (inN A)

/-- Every set of common heads avoids the entire closed in-neighbourhood of
its sources, both at the heads themselves and after their next arc. -/
theorem common_packing {q d : ℕ} (lo : ∀ u, ¬A u u) (di : ∀ a b, A a b → ¬A b a)
    (tri : ∀ a b c, A a b → A b c → ¬A c a) (S Q : Finset V)
    (all : ∀ s∈S, ∀ v∈Q, A s v) (degree : ∀ v∈Q, d≤(outN A v).card)
    (low : ∃ v∈Q, q*(outN A v ∩ Q).card<Q.card) (pos : 0<q) :
    q*((closedParents A S).card+d)+(q-1)*Q.card+1≤q*Fintype.card V := by
  apply packing _ Q _ _ degree low pos
  · apply disjoint_left.mpr
    intro x hx xq
    rcases mem_union.mp hx with xs|hp
    · exact lo x (all x xs x xq)
    · obtain ⟨s,hs,ps⟩ := mem_biUnion.mp hp
      exact di s x (all s hs x xq) ((mem_inN ..).mp ps)
  · intro v vq
    apply disjoint_left.mpr
    intro x ho hp
    have vx := (mem_outN ..).mp ho
    rcases mem_union.mp hp with xs|pr
    · exact di x v (all x xs v vq) vx
    · obtain ⟨s,hs,ps⟩ := mem_biUnion.mp pr
      exact tri s v x (all s hs v vq) vx ((mem_inN ..).mp ps)

/-- The triangle-row test for a common-head set of any positive size up to d.
Neither the number of sources nor the order is prescribed. -/
theorem triangle {d : ℕ} (lo : ∀ u, ¬A u u) (di : ∀ a b, A a b → ¬A b a)
    (tri : ∀ a b c, A a b → A b c → ¬A c a) (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d)
    (S Q : Finset V) (live : Q.Nonempty) (width : Q.card≤d) (all : ∀ s∈S, ∀ v∈Q, A s v) :
    3*((closedParents A S).card+d)+2*Q.card+1≤3*Fintype.card V := by
  obtain ⟨v,hv,low⟩ := small Q live width
  have ne := card_pos.mpr live
  exact common_packing (q:=3) lo di tri S Q all (fun x _ => (reg x).ge) ⟨v,hv,by omega⟩ (by decide)

end CH.CompromiseGeneric.CommonHeads

/-- info: 'CH.CompromiseGeneric.CommonHeads.common_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.CommonHeads.common_packing
