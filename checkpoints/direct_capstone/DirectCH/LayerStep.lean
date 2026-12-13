import checkpoints.direct_capstone.DirectCH.DenseThree

/-! # Counting thresholds of contacts from the same group of vertices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

/-- The vertices in A reached directly by at least p members of Y. -/
def tier (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) (p : ℕ) :=
  A.filter fun i => p ≤ (inN D i ∩ Y).card

/-- The first t positions of a sink order have internal degree below t.
Only the degree counts themselves are used. -/
def Front (D : V → V → Prop) [DecidableRel D] (A : Finset V) (l : ℕ) :=
  ∀ t ≤ l, t ≤ (A.filter fun i => (outN D i ∩ A).card < t).card

theorem Peel.front (peel : Peel D A (fun _ => 0)) : Front D A A.card := by
  intro t le
  let L := A.filter fun i => (outN D i ∩ A).card < t
  by_contra! bad
  change L.card < t at bad
  have ne : (A \ L).Nonempty :=
    sdiff_nonempty.mpr fun sub => bad.not_ge (le.trans (card_le_card sub))
  obtain ⟨x, hx, low⟩ := peel _ sdiff_subset ne
  have sub : outN D x ∩ A ⊆ L := by
    intro j hj
    by_contra off
    have pos : 0 < (outN D x ∩ (A \ L)).card :=
      card_pos.mpr ⟨j, mem_inter.mpr ⟨(mem_inter.mp hj).1,
        mem_sdiff.mpr ⟨(mem_inter.mp hj).2, off⟩⟩⟩
    exact pos.not_ge low
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1, (card_le_card sub).trans_lt bad⟩)

private lemma shield (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (dis : Disjoint A Y) {x : V} (hx : x ∈ tier D A Y p)
    (y : V) (edge : x = y ∨ D x y) :
    r + p + A.card ≤ Fintype.card V + (outN D y ∩ A).card := by
  have away : Disjoint (inN D x ∩ Y) (outN D y) := by
    refine disjoint_left.mpr fun z hz hy => ?_
    have a := mem_inN.mp (mem_inter.mp hz).1
    have b := mem_outN.mp hy
    rcases edge with rfl | e
    · exact isQFree_asym (by decide) hf a b
    exact isQFree_no_tri le_rfl hf a e b
  have free : Disjoint (inN D x ∩ Y) (outN D y ∪ A) :=
    disjoint_union_right.mpr ⟨away, dis.symm.mono_left inter_subset_right⟩
  have u := card_le_univ ((inN D x ∩ Y) ∪ (outN D y ∪ A))
  rw [card_union_of_disjoint free] at u
  have := card_union_add_card_inter (outN D y) A
  have a := (mem_filter.mp hx).2
  have b := deg y
  omega

/-- A vertex may pay with exits inside its own tier or with exits
outside both A and Y. -/
def toll (D : V → V → Prop) [DecidableRel D] (A Y : Finset V) (p : ℕ) (x : V) :=
  (outN D x ∩ tier D A Y p).card + (outN D x \ (A ∪ Y)).card

/-- Parents in Y block their own parents as well. -/
def closureIn (D : V → V → Prop) [DecidableRel D] (Y P : Finset V) :=
  P ∪ ((P.biUnion (inN D)) ∩ Y)

theorem tier_closed (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V)) (le : p ≤ Y.card)
    {x : V} (hx : x ∈ tier D A Y p) :
    (tier D A Y p).card + p + (closureIn D Y (inN D x ∩ Y)).card ≤ r + Y.card + toll D A Y p x := by
  let t := r + p + A.card - Fintype.card V
  let L := A.filter fun i => (outN D i ∩ A).card < t
  let S := tier D A Y p
  have lt : t ≤ L.card := front t (by unfold t; omega)
  have low (j) (hj : j ∈ L) := (mem_filter.mp hj).2
  have sl : Disjoint S L := by
    refine disjoint_left.mpr fun j hj jl => ?_
    have a := shield hf deg dis hj j (.inl rfl)
    have b := low j jl
    unfold t at b
    omega
  have ol : Disjoint (outN D x ∩ A) L := by
    refine disjoint_left.mpr fun j hj jl => ?_
    have a := shield hf deg dis hx j (.inr (mem_outN.mp (mem_inter.mp hj).1))
    have b := low j jl
    unfold t at b
    omega
  have sub : (outN D x ∩ A ∪ S) ∪ L ⊆ A :=
    union_subset (union_subset inter_subset_right (filter_subset _ _)) (filter_subset _ _)
  have a := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ol, sl⟩)] at a
  have b := card_union_add_card_inter (outN D x ∩ A) S
  have eq : (outN D x ∩ A) ∩ S = outN D x ∩ S := by
    rw [inter_assoc, inter_eq_right.mpr (show S ⊆ A from filter_subset _ _)]
  rw [eq] at b
  have cap : (outN D x ∩ Y).card + (closureIn D Y (inN D x ∩ Y)).card ≤ Y.card := by
    have e : Disjoint (outN D x ∩ Y) (closureIn D Y (inN D x ∩ Y)) := by
      refine disjoint_left.mpr fun z h k => ?_
      have xz := mem_outN.mp (mem_inter.mp h).1
      rcases mem_union.mp k with back | indirect
      · exact isQFree_asym (by decide) hf xz (mem_inN.mp (mem_inter.mp back).1)
      obtain ⟨y, hy, zy⟩ := mem_biUnion.mp (mem_inter.mp indirect).1
      exact isQFree_no_tri le_rfl hf xz (mem_inN.mp zy) (mem_inN.mp (mem_inter.mp hy).1)
    rw [← card_union_of_disjoint e]
    exact card_le_card (union_subset inter_subset_right
      (union_subset inter_subset_right inter_subset_right))
  have cnt := card_inter_add_card_sdiff (outN D x) (A ∪ Y)
  rw [inter_union_distrib_left, card_union_of_disjoint
    (dis.mono inter_subset_right inter_subset_right)] at cnt
  have g := deg x
  unfold t at lt
  change S.card + p + (closureIn D Y (inN D x ∩ Y)).card ≤ r + Y.card + ((outN D x ∩ S).card + (outN D x \ (A ∪ Y)).card)
  omega

theorem tier_bound (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y)
    (front : Front D A (r + Y.card + A.card - Fintype.card V)) (le : p ≤ Y.card)
    {x : V} (hx : x ∈ tier D A Y p) :
    (tier D A Y p).card + 2 * p ≤ r + Y.card + toll D A Y p x := by
  have b := tier_closed hf deg size dis front le hx
  have c : p ≤ (closureIn D Y (inN D x ∩ Y)).card :=
    (mem_filter.mp hx).2.trans (card_le_card subset_union_left)
  omega

end
end LeanCH.DirectCapstone.RankOrder
