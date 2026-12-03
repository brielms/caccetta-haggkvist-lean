import checkpoints.triangle_arbitrary_20261202.deletion.CopyCut

namespace LeanCH.BR.TriangleDeletion
open Finset BRq3 BR45

/-- All surviving rows lose at most one head on deletion of S. -/
def Removable (D : CH.Digraph) (W S : Finset ℕ) : Prop :=
  ∀ x ∈ W \ S, (outN D S x).card ≤ 1

/-- Split an ambient row between the removed labels and the survivors. -/
theorem row_loss_bound {D : CH.Digraph} {W S : Finset ℕ} (v : ℕ) :
    (outN D W v).card ≤ (outN D (W\S) v).card + (outN D S v).card := by
  apply (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  obtain ⟨uw,vu⟩ := mem_outN.mp hu
  by_cases gone : u∈S
  · exact mem_union_right _ (mem_outN.mpr ⟨gone,vu⟩)
  · exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨uw,gone⟩,vu⟩)

theorem survivor_degree {D : CH.Digraph} {W S : Finset ℕ} {r : ℕ}
    (degrees : ∀ v∈W, r≤(outN D W v).card) (cap : Removable D W S)
    (v : ℕ) (hv : v∈W\S) : r-1≤(outN D (W\S) v).card := by
  have total := (degrees v (mem_sdiff.mp hv).1).trans (row_loss_bound (S:=S) v)
  have loss := cap v hv
  omega

theorem three_hits {D : CH.Digraph} {a b c x : ℕ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (outN D {a,b,c} x).card ≤ 1 ↔
    ¬(D x a = true ∧ D x b = true) ∧
    ¬((D x a = true ∨ D x b = true) ∧ D x c = true) := by
  cases e : D x a <;> cases f : D x b <;> cases h : D x c <;>
    simp [outN, card_filter, -sum_boole, ab, ac, bc, e, f, h]

/-- Exact completion test for two anchors. Common parents must be the third
vertex, and the other parents outside the anchors must all miss that vertex. -/
theorem rooted_completion {D : CH.Digraph} {W : Finset ℕ} {b a c : ℕ}
    (loop : ∀ x ∈ W, D x x = false) (ba : b ≠ a) (bc : b ≠ c) (ac : a ≠ c) :
    Removable D W {b,a,c} ↔
    (inN D W b ∩ inN D W a ⊆ {c}) ∧
    ∀ u ∈ (inN D W b ∪ inN D W a) \ {b,a}, D u c = false := by
  constructor
  · intro cap
    constructor
    · intro x hx
      obtain ⟨⟨xw,xb⟩,_,xa⟩ := (show (x∈W ∧ D x b=true) ∧ (x∈W ∧ D x a=true) from
        ⟨mem_inN.mp (mem_inter.mp hx).1,mem_inN.mp (mem_inter.mp hx).2⟩)
      by_contra off
      have mb : x ≠ b := by rintro rfl; rw [loop _ xw] at xb; contradiction
      have ma : x ≠ a := by rintro rfl; rw [loop _ xw] at xa; contradiction
      have mc : x ≠ c := by simpa using off
      exact ((three_hits ba bc ac).mp (cap x (mem_sdiff.mpr ⟨xw,by simp [mb,ma,mc]⟩))).1 ⟨xb,xa⟩
    · intro u hu
      obtain ⟨par,un⟩ := mem_sdiff.mp hu
      have pair : u ∈ W ∧ (D u b=true ∨ D u a=true) := by
        rcases mem_union.mp par with h|h
        · exact ⟨(mem_inN.mp h).1, Or.inl (mem_inN.mp h).2⟩
        · exact ⟨(mem_inN.mp h).1, Or.inr (mem_inN.mp h).2⟩
      by_cases eq : u=c
      · exact eq ▸ loop u pair.1
      · have ou : u ∈ W \ {b,a,c} := by
          simp only [mem_insert,mem_singleton,not_or] at un
          exact mem_sdiff.mpr ⟨pair.1,by simp [un.1,un.2,eq]⟩
        exact Bool.eq_false_iff.mpr (fun h => ((three_hits ba bc ac).mp (cap u ou)).2 ⟨pair.2,h⟩)
  · rintro ⟨meet,miss⟩ x hx
    obtain ⟨xw,xout⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton,not_or] at xout
    apply (three_hits ba bc ac).mpr
    constructor
    · rintro ⟨xb,xa⟩
      exact xout.2.2 (mem_singleton.mp (meet (mem_inter.mpr ⟨mem_inN.mpr ⟨xw,xb⟩,mem_inN.mpr ⟨xw,xa⟩⟩)))
    · rintro ⟨par,xc⟩
      have hit : x ∈ inN D W b ∪ inN D W a :=
        mem_union.mpr (par.imp (fun h => mem_inN.mpr ⟨xw,h⟩) (fun h => mem_inN.mpr ⟨xw,h⟩))
      have off := miss x (mem_sdiff.mpr ⟨hit,by simp [xout.1,xout.2.1]⟩)
      rw [off] at xc
      contradiction

/-- Start with any root b. At least one partner has at most the average
number of common parents, counted only through the minimum vertex's row of
parents when b is chosen with minimum indegree. -/
theorem sparse_partner {D : CH.Digraph} {W : Finset ℕ} {b r : ℕ}
    (bw : b ∈ W) (room : 1 < W.card)
    (upper : ∀ u ∈ inN D W b, (outN D W u).card ≤ r) :
    ∃ a ∈ W.erase b, (W.card-1)*(inN D W b ∩ inN D W a).card ≤
      (inN D W b).card*(r-1) := by
  classical
  let P := inN D W b
  let U := W.erase b
  have split (u : ℕ) : outN D U u = (outN D W u).erase b := by
    ext v
    simp only [U,mem_outN,mem_erase]
    tauto
  have per (u : ℕ) (hu : u ∈ P) : (outN D U u).card ≤ r-1 := by
    rw [split,card_erase_of_mem (mem_outN.mpr ⟨bw,(mem_inN.mp hu).2⟩)]
    exact Nat.sub_le_sub_right (upper u hu) 1
  have counts := dcount P U (fun x y => D x y=true)
  change (∑ x ∈ P, (outN D U x).card) = ∑ y ∈ U, (inN D P y).card at counts
  have income := sum_le_sum per
  rw [counts] at income
  have size : U.card=W.card-1 := card_erase_of_mem bw
  obtain ⟨a,ha,least⟩ := exists_min_image U (fun y => (inN D P y).card)
    (card_pos.mp (by omega))
  have bound := sum_le_sum least
  simp only [sum_const,smul_eq_mul] at bound income
  have eq : inN D P a = inN D W b ∩ inN D W a := by
    ext x
    simp only [P,mem_inN,mem_inter]
    tauto
  exact ⟨a,ha,by rw [←eq,←size]; exact bound.trans income⟩

/-- If exactly one surviving row blocks S, removing that row as well works
precisely when no other surviving row points both to it and into S. -/
theorem absorb_blocker {D : CH.Digraph} {W S : Finset ℕ} {u : ℕ} (un : u ∉ S)
    (only : ∀ x ∈ W \ insert u S, (outN D S x).card ≤ 1) :
    Removable D W (insert u S) ↔
      ∀ x ∈ W \ insert u S, D x u=true → outN D S x=∅ := by
  have row (x : ℕ) (e : D x u=true) : outN D (insert u S) x=insert u (outN D S x) := by
    ext y; simp only [mem_outN,mem_insert]; grind
  have off (x : ℕ) (e : D x u≠true) : outN D (insert u S) x=outN D S x := by
    ext y; simp only [mem_outN,mem_insert]; grind
  have fresh (x : ℕ) : u ∉ outN D S x := fun hx => un (mem_outN.mp hx).1
  constructor
  · intro h x hx e
    have c := h x hx
    rw [row x e, card_insert_of_notMem (fresh x)] at c
    exact card_eq_zero.mp (by omega)
  · intro h x hx
    by_cases e : D x u=true
    · rw [row x e,h x hx e]; simp
    · rw [off x e]; exact only x hx

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.rooted_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.rooted_completion
/-- info: 'LeanCH.BR.TriangleDeletion.sparse_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.sparse_partner
/-- info: 'LeanCH.BR.TriangleDeletion.absorb_blocker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.absorb_blocker