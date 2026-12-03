import checkpoints.compromise_generic_20261201.cg_NeighbourhoodBudget

namespace CH.CompromiseGeneric
open Finset CH.CompromiseSeven

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- A head b of u whose own heads lie in K and a second head t of u force
disjoint second neighbours inside and outside K. The intersection loss from the
heads of u cancels when the two sides are added. -/
theorem confined_growth (digon : ∀ a b, adj a b → ¬adj b a) (d : ℕ)
    (reg : ∀ v, (outN adj v).card = d) (Q K : Finset V) (u b t : V)
    (qk : Q ⊆ K) (qo : Q ⊆ outN adj u) (ub : adj u b) (ut : adj u t) (inside : outN adj b ⊆ K) :
    d + Q.card ≤ (second adj u).card + (outN adj t ∩ K).card + (outN adj b ∩ Q).card := by
  let O := outN adj u
  let H := outN adj b
  let T := outN adj t
  let X := H \ O
  let Y := (T \ K) \ O
  have two {v x : V} (uv : adj u v) (vx : x ∈ outN adj v) (miss : x ∉ O) : x ∈ second adj u := by
    have edge := (mem_outN _ _ _).mp vx
    exact (mem_second _ _ _).mpr ⟨by rintro rfl; exact digon _ v uv edge,
      fun a => miss ((mem_outN _ _ _).mpr a),v,uv,edge⟩
  have sx : X ⊆ second adj u := fun _ m => two ub (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
  have sy : Y ⊆ second adj u := fun _ m => two ut (mem_sdiff.mp (mem_sdiff.mp m).1).1 (mem_sdiff.mp m).2
  have apart : Disjoint X Y := disjoint_left.mpr fun _ x y =>
    (mem_sdiff.mp (mem_sdiff.mp y).1).2 (inside (mem_sdiff.mp x).1)
  have total := card_le_card (union_subset sx sy)
  rw [card_union_of_disjoint apart] at total
  have sa := card_sdiff_add_card_inter H O
  have sb := card_sdiff_add_card_inter (T \ K) O
  have sc := card_sdiff_add_card_inter T K
  have so := card_sdiff_add_card_inter O K
  have cover : H ∩ O ⊆ (H ∩ Q) ∪ ((O ∩ K) \ Q) := by
    intro x hx
    by_cases q : x ∈ Q
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,q⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).2,inside (mem_inter.mp hx).1⟩,q⟩)
  have overlap := (card_le_card cover).trans (card_union_le _ _)
  have qsub : Q ⊆ O ∩ K := subset_inter qo qk
  rw [card_sdiff_of_subset qsub] at overlap
  have olen := card_le_card qsub
  have outside : (T \ K) ∩ O ⊆ O \ K := fun _ m =>
    mem_sdiff.mpr ⟨(mem_inter.mp m).2,(mem_sdiff.mp (mem_inter.mp m).1).2⟩
  have other := card_le_card outside
  have ho : O.card = d := reg u
  have hh : H.card = d := reg b
  have ht : T.card = d := reg t
  change X.card+(H ∩ O).card = H.card at sa
  change Y.card+((T \ K) ∩ O).card = (T \ K).card at sb
  change d + Q.card ≤ (second adj u).card + (T ∩ K).card + (H ∩ Q).card
  omega

/-- A pointed inequality at any edge. Every row has all d heads inside K. The
numeral three appears only in the small-set rule and its integer normalization. -/
theorem confined_edge_budget (digon : ∀ a b, adj a b → ¬adj b a) (d : ℕ)
    (reg : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (cap : ∀ u, (second adj u).card + (inN adj u).card ≤ 2*d-1)
    (A K : Finset V) (incl : A ⊆ K) (width : A.card ≤ d) (confined : ∀ x ∈ A, outN adj x ⊆ K)
    (u t : V) (edge : adj u t) (hit : (outN adj u ∩ A).Nonempty) :
    3*(inN adj u).card + 2*(outN adj u ∩ A).card + 4 ≤ 3*d+3*(outN adj t ∩ K).card := by
  let Q := outN adj u ∩ A
  have sub : Q ⊆ A := inter_subset_right
  obtain ⟨b,hb,low⟩ := small Q hit ((card_le_card sub).trans width)
  have h := confined_growth digon d reg Q K u b t (sub.trans incl) inter_subset_left
    ((mem_outN _ _ _).mp (mem_inter.mp hb).1) edge (confined b (sub hb))
  have pos := card_pos.mpr hit
  have degree := card_le_card (inter_subset_left : Q ⊆ outN adj u)
  rw [reg] at degree
  have bad := cap u
  change 0 < Q.card at pos
  have positive : 0 < d := lt_of_lt_of_le pos degree
  have tight : (second adj u).card+(inN adj u).card+1 ≤ 2*d := by omega
  change 3*(inN adj u).card+2*Q.card+4 ≤ _
  omega

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.confined_edge_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.confined_edge_budget
