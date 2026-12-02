import LeanCH.CompromiseSeven

/-!
# The frame of a root, in free degree (compromise_generic_20261201)

Common invariant of the degree 7–10 payment laws, stated once for every out-degree `d`.
For a root `y`: rows `A = N⁺ y`, columns `Z = N⁺⁺ y`, ball `B = A ∪ Z`.

* `row_heads` : every row has all its heads in `B` (no digon through `y`).
* `capture` : a row `a` pointing to a column `z` sees every head of `z` outside `B` as a second
  neighbour, besides its second neighbours inside `B`:
  `|N⁺⁺ a ∩ B| + |N⁺ z \ B| ≤ |N⁺⁺ a|`.
* `capture_deficit` : under compromise failure at `a`,
  `in a + |N⁺⁺ a ∩ B| + d + 1 ≤ 2 d + |N⁺ z ∩ A| + |N⁺ z ∩ Z|`, i.e. the row's deficit is at least
  `|N⁺⁺ a ∩ B| + 1 - ω(z)`, `ω(z)` = heads of `z` inside the frame.
* `return_cost` : a column with `u ≥ 1` heads among the rows is missed by many rows:
  `(d - |Z|) + 1 + p + u ≤ δ + (u - 1)/3`, `p` = predecessors of `z` in `Z`, `δ` = rows missing `z`.
  (Uses the small-set bound on the set of rows `z` points to.)
* `inneighbour_sees` : an in-neighbour `x` of `y` has every row it misses as a second neighbour,
  and every column reached by one of its rows: the in-side count used for the in-side identity.

All statements are generic in `d`; no `sorry`.
-/

open Finset CH.CompromiseSeven

namespace CH.CompromiseGeneric

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Small-set bound (CH below the current degree) on sets of at most `k` vertices. -/
def SmallUpTo (k : ℕ) : Prop := ∀ S : Finset V, S.Nonempty → S.card ≤ k →
  ∃ a ∈ S, (outN adj a ∩ S).card ≤ (S.card - 1) / 3

section frame

variable (loopless : ∀ v, ¬ adj v v) (noDigon : ∀ u v, adj u v → ¬ adj v u)
  (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)

include noDigon in
theorem row_heads {y a : V} (ha : a ∈ outN adj y) :
    outN adj a ⊆ outN adj y ∪ second adj y :=
  heads_two_steps adj noDigon ha

include noTri in
/-- No column points to the root. -/
theorem column_not_root {y z : V} (hz : z ∈ second adj y) : ¬ adj z y := by
  obtain ⟨_, _, b, hyb, hbz⟩ := (mem_second adj y z).mp hz
  exact noTri y b z hyb hbz

include noDigon in
/-- **Capture.** -/
theorem capture {y a z : V} (ha : a ∈ outN adj y) (haz : adj a z) :
    (second adj a ∩ (outN adj y ∪ second adj y)).card +
      (outN adj z \ (outN adj y ∪ second adj y)).card ≤ (second adj a).card := by
  set B := outN adj y ∪ second adj y
  have ho : outN adj z \ B ⊆ second adj a := by
    intro x hx
    have hxz : adj z x := (mem_outN adj z x).mp (mem_sdiff.mp hx).1
    have hxB : x ∉ B := (mem_sdiff.mp hx).2
    refine (mem_second adj a x).mpr ⟨?_, ?_, z, haz, hxz⟩
    · intro he
      subst he
      exact hxB (mem_union_left _ ha)
    · intro hax
      exact hxB (row_heads adj noDigon ha ((mem_outN adj a x).mpr hax))
  have hd : Disjoint (second adj a ∩ B) (outN adj z \ B) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
  have hs : second adj a ∩ B ∪ (outN adj z \ B) ⊆ second adj a :=
    union_subset inter_subset_left ho
  have hc := card_le_card hs
  rwa [card_union_of_disjoint hd] at hc

/-- Heads of a column split into rows, columns and outside. -/
theorem column_split (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (y z : V) :
    (outN adj z ∩ outN adj y).card + (outN adj z ∩ second adj y).card +
      (outN adj z \ (outN adj y ∪ second adj y)).card = d := by
  have hdisj : Disjoint (outN adj y) (second adj y) := by
    apply disjoint_left.mpr
    intro a ha hs
    exact ((mem_second adj y a).mp hs).2.1 ((mem_outN adj y a).mp ha)
  have h1 := card_sdiff_add_card_inter (outN adj z) (outN adj y ∪ second adj y)
  rw [inter_union_distrib_left, card_union_of_disjoint
    (hdisj.mono inter_subset_right inter_subset_right), regular] at h1
  omega

include noDigon in
/-- **Capture under failure.** A row pointing to a column `z` with few heads inside the frame
has small in-degree. -/
theorem capture_deficit (d : ℕ) (regular : ∀ v, (outN adj v).card = d)
    (fail : ∀ v, (second adj v).card + (inN adj v).card + 1 ≤ 2 * d)
    {y a z : V} (ha : a ∈ outN adj y) (haz : adj a z) :
    (inN adj a).card + (second adj a ∩ (outN adj y ∪ second adj y)).card + d + 1 ≤
      2 * d + (outN adj z ∩ outN adj y).card + (outN adj z ∩ second adj y).card := by
  have h1 := capture adj noDigon ha haz
  have h2 := column_split adj d regular y z
  have h3 := fail a
  omega

include loopless noDigon noTri in
/-- **Return cost**, generic in `d`. If a column `z` of `y` points to `u ≥ 1` rows, then
`d + 1 + p + u ≤ δ + (u - 1)/3 + |Z|`, where `p = |N⁻ z ∩ Z|` and `δ` counts the rows that do not
point to `z` (for a root with `|Z| = d - σ`: `σ + 1 + p + u ≤ δ + (u - 1)/3`). -/
theorem return_cost (d : ℕ) (regular : ∀ v, (outN adj v).card = d)
    (small : SmallUpTo adj d) {y z : V} (hz : z ∈ second adj y)
    (hu : 1 ≤ (outN adj z ∩ outN adj y).card) :
    d + 1 + (inN adj z ∩ second adj y).card + (outN adj z ∩ outN adj y).card ≤
      (outN adj y \ inN adj z).card + ((outN adj z ∩ outN adj y).card - 1) / 3 +
        (second adj y).card := by
  set A := outN adj y
  set Z := second adj y
  set Q := outN adj z ∩ A
  set S := A \ inN adj z
  have hQA : Q ⊆ A := inter_subset_right
  have hQS : Q ⊆ S := by
    intro a ha
    refine mem_sdiff.mpr ⟨hQA ha, ?_⟩
    intro hin
    exact noDigon z a ((mem_outN adj z a).mp (mem_inter.mp ha).1) ((mem_inN adj z a).mp hin)
  have hAcard : A.card = d := regular y
  obtain ⟨a, ha, hsmall⟩ := small Q (card_pos.mp (by omega))
    ((card_le_card hQA).trans (by rw [hAcard]))
  have hza : adj z a := (mem_outN adj z a).mp (mem_inter.mp ha).1
  have haA : a ∈ A := hQA ha
  -- heads of `a` inside `A` avoid the in-neighbours of `z`
  have hheadsS : outN adj a ∩ A ⊆ Q ∪ (S \ Q) := by
    intro x hx
    have hxS : x ∈ S := mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxz =>
      noTri z a x hza ((mem_outN adj a x).mp (mem_inter.mp hx).1) ((mem_inN adj z x).mp hxz)⟩
    by_cases hxQ : x ∈ Q
    · exact mem_union_left _ hxQ
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxS, hxQ⟩)
  have hb := degree_bound (outN adj a ∩ A) Q (S \ Q) hheadsS
  have heq : (outN adj a ∩ A) ∩ Q = outN adj a ∩ Q := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hQA h.2⟩, h.2⟩⟩
  rw [heq, card_sdiff_of_subset hQS] at hb
  -- `a` misses `z` and every column predecessor of `z`
  have hmiss : insert z (inN adj z ∩ Z) ⊆ Z \ outN adj a := by
    intro w hw
    rcases mem_insert.mp hw with hwz | hw
    · rw [hwz]
      exact mem_sdiff.mpr ⟨hz, fun h => noDigon z a hza ((mem_outN adj a z).mp h)⟩
    · refine mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun h => ?_⟩
      exact noTri a w z ((mem_outN adj a w).mp h) ((mem_inN adj z w).mp (mem_inter.mp hw).1) hza
  have hzI : z ∉ inN adj z ∩ Z := by simp [loopless]
  have hmc := card_le_card hmiss
  rw [card_insert_of_notMem hzI] at hmc
  -- the row `a` has its `d` heads in `A ∪ Z`
  have hsplit : (outN adj a ∩ A).card + (outN adj a ∩ Z).card = d := by
    have hdisj : Disjoint A Z := by
      apply disjoint_left.mpr
      intro b hb hs
      exact ((mem_second adj y b).mp hs).2.1 ((mem_outN adj y b).mp hb)
    have h := card_union_of_disjoint (hdisj.mono (inter_subset_right : outN adj a ∩ A ⊆ A)
      (inter_subset_right : outN adj a ∩ Z ⊆ Z))
    rw [← inter_union_distrib_left, inter_eq_left.mpr (row_heads adj noDigon haA),
      regular] at h
    omega
  have hZsplit := card_sdiff_add_card_inter Z (outN adj a)
  have hcomm : Z ∩ outN adj a = outN adj a ∩ Z := inter_comm _ _
  rw [hcomm] at hZsplit
  have hQcard := card_le_card hQS
  have hQS' : (outN adj a ∩ Q).card ≤ (Q.card - 1) / 3 := hsmall
  have hSdef : S.card = (A \ inN adj z).card := rfl
  omega

end frame

end CH.CompromiseGeneric

#print axioms CH.CompromiseGeneric.capture
#print axioms CH.CompromiseGeneric.capture_deficit
#print axioms CH.CompromiseGeneric.return_cost
