import checkpoints.compromise_generic_20261201.cg_Frame

namespace CH.CompromiseGeneric
open Finset CH.CompromiseSeven

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- Let a vertex point to a set of labels inside B. A member with few heads in that
set forces its other heads in B to avoid the vertex, its parents, and the whole set. -/
theorem neighbourhood_budget (loops : ∀ v, ¬ adj v v)
    (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (B Q : Finset V) (u v : V) (within : Q ⊆ B) (heads : Q ⊆ outN adj u)
    (member : v ∈ Q) :
    (inN adj u ∩ B).card + Q.card + (outN adj v ∩ B).card ≤
      (B.erase u).card + (outN adj v ∩ Q).card := by
  let P := inN adj u ∩ B
  let O := (outN adj v ∩ B) \ Q
  have arc := (mem_outN _ _ _).mp (heads member)
  have pq : Disjoint P Q := disjoint_left.mpr fun x hx hq =>
    digon u x ((mem_outN _ _ _).mp (heads hq)) ((mem_inN _ _ _).mp (mem_inter.mp hx).1)
  have po : Disjoint P O := disjoint_left.mpr fun x hx ho =>
    triangle u v x arc ((mem_outN _ _ _).mp (mem_inter.mp (mem_sdiff.mp ho).1).1)
      ((mem_inN _ _ _).mp (mem_inter.mp hx).1)
  have qo : Disjoint Q O := disjoint_left.mpr fun _ hq ho => (mem_sdiff.mp ho).2 hq
  have inside : (P ∪ Q) ∪ O ⊆ B.erase u := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with p | q
      · exact mem_erase.mpr ⟨by rintro rfl; exact loops _ ((mem_inN _ _ _).mp (mem_inter.mp p).1),
          (mem_inter.mp p).2⟩
      · exact mem_erase.mpr ⟨by rintro rfl; exact loops _ ((mem_outN _ _ _).mp (heads q)), within q⟩
    · exact mem_erase.mpr ⟨fun e => digon u v arc (e ▸ (mem_outN _ _ _).mp
        (mem_inter.mp (mem_sdiff.mp h).1).1), (mem_inter.mp (mem_sdiff.mp h).1).2⟩
  have count := card_le_card inside
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨po,qo⟩),card_union_of_disjoint pq] at count
  have split := card_sdiff_add_card_inter (outN adj v ∩ B) Q
  rw [inter_assoc,inter_eq_right.mpr within] at split
  change O.card + (outN adj v ∩ Q).card = _ at split
  change P.card + Q.card + _ ≤ _
  omega

/-- If all rows have at least d heads inside B, the parents in B of any vertex
which hits a row and its row heads satisfy one joint budget. The divisor is free. -/
theorem row_parent_budget (loops : ∀ v, ¬ adj v v)
    (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (A B : Finset V) (incl : A ⊆ B) (d q : ℕ)
    (degree : ∀ v ∈ A, d ≤ (outN adj v ∩ B).card)
    (small : ∀ Q ⊆ A, Q.Nonempty → ∃ v ∈ Q, (outN adj v ∩ Q).card ≤ (Q.card-1)/q)
    (u : V) (hit : (outN adj u ∩ A).Nonempty) :
    (inN adj u ∩ B).card + (outN adj u ∩ A).card + d ≤
      (B.erase u).card + ((outN adj u ∩ A).card-1)/q := by
  obtain ⟨v,hv,low⟩ := small _ inter_subset_right hit
  have pack := neighbourhood_budget loops digon triangle B (outN adj u ∩ A) u v
    (inter_subset_right.trans incl) inter_subset_left hv
  have high := degree v (mem_inter.mp hv).2
  omega

/-- Throughout a root's first two layers, row and column parents can be charged together.
At a returning column this gives the return-cost inequality. At a row it also counts
parents in the second layer. The same estimate applies at every degree. -/
theorem frame_parent_budget (loops : ∀ v, ¬ adj v v)
    (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y u : V) (inside : u ∈ outN adj y ∪ second adj y)
    (hit : (outN adj u ∩ outN adj y).Nonempty) :
    3*(inN adj u ∩ (outN adj y ∪ second adj y)).card +
      2*(outN adj u ∩ outN adj y).card + 4 ≤ 3*(second adj y).card := by
  let A := outN adj y
  let Z := second adj y
  have allHeads (v : V) (hv : v ∈ A) : d ≤ (outN adj v ∩ (A ∪ Z)).card := by
    rw [inter_eq_left.mpr (row_heads adj digon hv), regular]
  have localTest (Q : Finset V) (hq : Q ⊆ A) (live : Q.Nonempty) :=
    small Q live ((card_le_card hq).trans (le_of_eq (regular y)))
  have h := row_parent_budget loops digon triangle A (A ∪ Z) subset_union_left d 3
    allHeads localTest u hit
  have disj : Disjoint A Z := disjoint_left.mpr (fun x hx hz =>
    ((mem_second adj y x).mp hz).2.1 ((mem_outN adj y x).mp hx))
  rw [card_erase_of_mem inside,card_union_of_disjoint disj] at h
  have nA : A.card = d := regular y
  have pos := card_pos.mpr hit
  change 0 < (outN adj u ∩ A).card at pos
  change 3*(inN adj u ∩ (A ∪ Z)).card + 2*(outN adj u ∩ A).card + 4 ≤ 3*Z.card
  omega

/-- Bound every indegree in terms of the order and the common outdegree. Only a
small-set test on the out-neighbourhood of the selected vertex is needed. -/
theorem indegree_order_budget (loops : ∀ v, ¬ adj v v)
    (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (positive : 0 < d) (regular : ∀ v, (outN adj v).card = d)
    (small : SmallUpTo adj d) (u : V) :
    3*(inN adj u).card + 5*d + 4 ≤ 3*Fintype.card V := by
  obtain ⟨v,mem,low⟩ := small (outN adj u) (card_pos.mp ((regular u).symm ▸ positive))
    (le_of_eq (regular u))
  have pack := neighbourhood_budget loops digon triangle univ (outN adj u) u v
    (subset_univ _) Subset.rfl mem
  rw [inter_univ,inter_univ,card_erase_of_mem (mem_univ u),card_univ,regular,regular] at pack
  rw [regular] at low
  have nonempty : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.row_parent_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.row_parent_budget

/-- info: 'CH.CompromiseGeneric.indegree_order_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.indegree_order_budget
