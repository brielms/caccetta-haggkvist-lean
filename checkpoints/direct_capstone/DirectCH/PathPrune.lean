import checkpoints.direct_capstone.DirectCH.PathCuts

/-! # Two path inequalities by ordered-pair pruning

A conflict between the transposed left arcs and the right arcs traces
a directed square. Its opposite corner avoids the selected gaps and its
center is itself a gap. The pruning bound charges the deleted roots to
these two sets of corners. The remaining images occupy disjoint gaps.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}

open OAI.SeymourSecondNeighborhood.Pruning

private def turn (U : Finset (V × V)) :=
  U.map (Equiv.prodComm V V).toEmbedding

omit [DecidableEq V] [Fintype V] in
@[simp] private lemma mem_turn : (i, j) ∈ turn U ↔ (j, i) ∈ U :=
  mem_map_equiv

omit [DecidableEq V] [Fintype V] in
private lemma turn_card (U : Finset (V × V)) : (turn U).card = U.card := card_map _

omit [Fintype V] in
private lemma count_three (a : Disjoint U W) (b : Disjoint U X) (c : Disjoint W X)
    (hu : U ⊆ E) (hw : W ⊆ E) (hx : X ⊆ E) :
    U.card + W.card + X.card ≤ E.card := by
  rw [← card_union_of_disjoint a, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨b, c⟩)]
  exact card_le_card (union_subset (union_subset hu hw) hx)

private lemma diagonal_gap (hf : IsQFree D 3) {a b c d : V}
    (ab : D a b) (bc : D b c) (cd : D c d) (da : D d a) :
    (a, c) ∈ gaps D := by
  refine mem_gaps.mpr ⟨fun e => isQFree_asym (by decide) hf ab (e ▸ bc), ?_, ?_⟩
  · exact isQFree_no_tri le_rfl hf cd da
  exact isQFree_no_tri le_rfl hf ab bc

/-- The two selected gap masks and the opposite corners of the
original conflicts are disjoint subsets of the allowed mask. -/
private lemma corner_count
    (square : ∀ i j k l, D i j → D j k → D k l → D l i → (i, k) ∈ E)
    (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E) (sep : separate X Y) :
    X.card + Y.card + (H D (turn (arrows D \ charge D X)) (arrows D \ charge D Y)).card ≤
      E.card := by
  let L := turn (arrows D \ charge D X)
  let R := arrows D \ charge D Y
  have hit {y v : V} (hv : (y, v) ∈ H D L R) :
      (y, v) ∈ E ∧ (y, v) ∉ X ∧ (v, y) ∉ Y := by
    obtain ⟨z, i, hi, hz, yz, vi⟩ := mem_H.mp hv
    obtain ⟨iy, offX⟩ := mem_sdiff.mp (mem_turn.mp hi)
    obtain ⟨zv, offY⟩ := mem_sdiff.mp hz
    exact ⟨square _ _ _ _ yz (mem_arrows.mp zv) vi (mem_arrows.mp iy),
      fun h => offX (mem_charge.mpr ⟨iy, v, h, vi⟩),
      fun h => offY (mem_charge.mpr ⟨zv, y, h, yz⟩)⟩
  rw [← turn_card Y]
  refine count_three ?_ ?_ ?_ sx ?_ ?_
  · exact disjoint_left.mpr fun ⟨a, b⟩ h k => sep a b h (mem_turn.mp k)
  · exact disjoint_left.mpr fun ⟨_, _⟩ h k => (hit k).2.1 h
  · exact disjoint_left.mpr fun ⟨_, _⟩ h k => (hit k).2.2 (mem_turn.mp h)
  · exact fun ⟨_, _⟩ h => sym _ _ (sy (mem_turn.mp h))
  exact fun ⟨_, _⟩ h => (hit h).1

private lemma second_in (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (su : U ⊆ arrows D) : second D U ⊆ E := by
  rintro ⟨i, k⟩ h
  obtain ⟨gap, j, ij, jk⟩ := mem_second.mp h
  exact closed i j k (mem_arrows.mp (su ij)) jk gap

/-- Surviving paths and uncovered centers occupy three disjoint
parts of the allowed mask. -/
private lemma center_count (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    {L R L' R' : Finset (V × V)}
    (sl : turn L ⊆ arrows D) (sr : R ⊆ arrows D)
    (p : PruningResult D L R L' R') :
    (second D (turn L')).card + (second D R').card + (uncoveredZ D L R L' R').card ≤
      E.card := by
  have sl' : turn L' ⊆ arrows D := by
    rintro ⟨i, y⟩ hi
    exact sl (mem_turn.mpr (p.subset_left (mem_turn.mp hi)))
  have sr' := p.subset_right.trans sr
  have left : turn (second D (turn L')) ⊆ leftImage D L' := by
    rintro ⟨z, i⟩ h
    obtain ⟨_, y, iy, yz⟩ := mem_second.mp (mem_turn.mp h)
    exact mem_leftImage.mpr ⟨y, mem_turn.mp iy, yz⟩
  have right : second D R' ⊆ rightImage D R' := by
    rintro ⟨z, i⟩ h
    obtain ⟨_, v, zv, vi⟩ := mem_second.mp h
    exact mem_rightImage.mpr ⟨v, zv, vi⟩
  rw [← turn_card (second D (turn L'))]
  refine count_three ((conflictFree_iff_disjoint.mp p.no_conflicts).mono left right)
    ?_ ?_ ?_ (second_in closed sr') ?_
  · exact disjoint_left.mpr fun _ h k => (mem_uncoveredZ.mp k).2 (.inl (left h))
  · exact disjoint_left.mpr fun _ h k => (mem_uncoveredZ.mp k).2 (.inr (right h))
  · exact fun ⟨_, _⟩ h => sym _ _ (second_in closed sl' (mem_turn.mp h))
  rintro ⟨z, i⟩ h
  obtain ⟨y, v, yi, zv, yz, vi⟩ := mem_Z.mp (mem_uncoveredZ.mp h).1
  have iy := mem_arrows.mp (sl (mem_turn.mpr yi))
  have e := mem_arrows.mp (sr zv)
  exact closed z v i e vi (diagonal_gap hf e vi iy yz)

/-- A directed mask suffices, provided both orientations of each
selected pair are present. Opposite corners use its intersection with
its transpose, and centers use their union. -/
theorem prune_linked (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E)
    (sx' : ∀ i j, (i, j) ∈ X → (j, i) ∈ E)
    (sy' : ∀ i j, (i, j) ∈ Y → (j, i) ∈ E) (sep : separate X Y) :
    ∃ U W, U ⊆ arrows D \ charge D X ∧ W ⊆ arrows D \ charge D Y ∧
      separate (second D U) (second D W) ∧
      2 * (arrows D).card + X.card + Y.card + (second D U).card + (second D W).card ≤
        2 * E.card + (charge D X).card + (charge D Y).card + U.card + W.card := by
  let L := turn (arrows D \ charge D X)
  let R := arrows D \ charge D Y
  obtain ⟨L', R', p⟩ := pruning D L R
  have sl : turn L ⊆ arrows D := by
    rintro ⟨_, _⟩ h
    exact (mem_sdiff.mp (mem_turn.mp (mem_turn.mp h))).1
  have sr : R ⊆ arrows D := sdiff_subset
  refine ⟨turn L', R', ?_, p.subset_right, ?_, ?_⟩
  · rintro ⟨_, _⟩ h
    exact mem_turn.mp (p.subset_left (mem_turn.mp h))
  · intro i k ik ki
    obtain ⟨_, j, ij, jk⟩ := mem_second.mp ik
    obtain ⟨_, l, kl, li⟩ := mem_second.mp ki
    exact p.no_conflicts (j,i) (mem_turn.mp ij) (k,l) kl ⟨jk, li⟩
  have left : L.card + (charge D X).card = (arrows D).card := by
    rw [show L = turn (arrows D \ charge D X) from rfl, turn_card]
    exact card_sdiff_add_card_eq_card charge_subset
  have right : R.card + (charge D Y).card = (arrows D).card :=
    card_sdiff_add_card_eq_card charge_subset
  have square (i j k l : V) (ij : D i j) (jk : D j k) (kl : D k l) (li : D l i) :
      (i, k) ∈ E ∩ turn E :=
    mem_inter.mpr ⟨closed i j k ij jk (diagonal_gap hf ij jk kl li),
      mem_turn.mpr (closed k l i kl li (diagonal_gap hf kl li ij jk))⟩
  have si (i j) (h : (i, j) ∈ E ∩ turn E) : (j, i) ∈ E ∩ turn E :=
    mem_inter.mpr ⟨mem_turn.mp (mem_inter.mp h).2, mem_turn.mpr (mem_inter.mp h).1⟩
  have su (i j) (h : (i, j) ∈ E ∪ turn E) : (j, i) ∈ E ∪ turn E :=
    (mem_union.mp h).elim (fun k => mem_union_right _ (mem_turn.mpr k))
      (fun k => mem_union_left _ (mem_turn.mp k))
  have corner : X.card + Y.card + (H D L R).card ≤ (E ∩ turn E).card :=
    corner_count square si
      (subset_inter sx (fun ⟨_, _⟩ h => mem_turn.mpr (sx' _ _ h)))
      (subset_inter sy (fun ⟨_, _⟩ h => mem_turn.mpr (sy' _ _ h))) sep
  have center := center_count hf
    (fun i j k a b h => mem_union_left _ (closed i j k a b h)) su sl sr p
  have budget := card_union_add_card_inter E (turn E)
  rw [turn_card E] at budget
  have del := p.deletion_bound
  have a := card_sdiff_add_card_eq_card p.subset_left
  have b := card_sdiff_add_card_eq_card p.subset_right
  rw [turn_card L']
  omega

theorem prune_directed (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E)
    (sx' : ∀ i j, (i, j) ∈ X → (j, i) ∈ E)
    (sy' : ∀ i j, (i, j) ∈ Y → (j, i) ∈ E) (sep : separate X Y) :
    ∃ U W, U ⊆ arrows D ∧ W ⊆ arrows D ∧
      2 * (arrows D).card + X.card + Y.card + (second D U).card + (second D W).card ≤
        2 * E.card + (charge D X).card + (charge D Y).card + U.card + W.card := by
  obtain ⟨U, W, su, sw, _, bound⟩ := prune_linked hf closed sx sy sx' sy' sep
  exact ⟨U, W, su.trans sdiff_subset, sw.trans sdiff_subset, bound⟩

/-- The two path costs with any symmetric mask containing all missing
endpoints of two-step paths. -/
theorem prune_on (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E) (sep : separate X Y) :
    ∃ U W, U ⊆ arrows D ∧ W ⊆ arrows D ∧
      2 * (arrows D).card + X.card + Y.card + (second D U).card + (second D W).card ≤
        2 * E.card + (charge D X).card + (charge D Y).card + U.card + W.card :=
  prune_directed hf closed sx sy (fun i j h => sym i j (sx h)) (fun i j h => sym i j (sy h)) sep

/-- In particular one can take all ordered nonedges as the mask. -/
theorem prune (hf : IsQFree D 3) (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y) :
    ∃ U W, U ⊆ arrows D ∧ W ⊆ arrows D ∧
      2 * (arrows D).card + X.card + Y.card + (second D U).card + (second D W).card ≤
        2 * (gaps D).card + (charge D X).card + (charge D Y).card + U.card + W.card := by
  refine prune_on hf (fun _ _ _ _ _ h => h) ?_ sx sy sep
  intro i j h
  obtain ⟨ne, a, b⟩ := mem_gaps.mp h
  exact mem_gaps.mpr ⟨ne.symm, b, a⟩

end
end LeanCH.DirectCapstone.PathPrune
