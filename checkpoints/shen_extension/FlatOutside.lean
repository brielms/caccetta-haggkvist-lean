import checkpoints.shen_extension.FlatBackward

/-!
# Backward arcs exist

`U` is a triangle-free digraph on at most `3t` labels; `x` has `t - 1` heads and `t - 1` parents
and every other label has in-degree and out-degree at least `t`. A label not adjacent to `x` is
outside. Then some outside label points to a head of `x`, or is pointed to by a parent of `x`.

Proof. Otherwise take a second-neighbourhood witness `e` of the outside class (at most `t + 1`
labels): `2·o + i ≤ t` for its out- and in-degree inside the class. Its other out-neighbours are
parents (`C`, at least `t - o`) and its other in-neighbours are heads (`B`, at least `t - i`). A
head `h ∈ B` with at most `(|B| - 1)/2` in-neighbours inside `B` has no in-neighbour in `C` and
none outside, so `t ≤ 1 + (|B| - 1)/2 + (t - 1 - |B|) + (t - 1 - |C|)`, i.e.
`|B| + 2|C| ≤ 2t - 3`. With the two lower bounds this gives `i + 2·o ≥ t + 3`.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- Some label of an oriented graph has at most half of the other labels as in-neighbours. -/
theorem low_in {D S q} (free : QFree D S q) (cut : 3 ≤ q) (live : S.Nonempty) :
    ∃ h ∈ S, 2 * (inN D S h).card + 1 ≤ S.card := by
  classical
  let E : CH.Digraph := fun i j => D j i
  have rev : QFree E S q := free.reverse
  obtain ⟨h, hm, good⟩ := witness rev (by omega) live
  refine ⟨h, hm, ?_⟩
  have dis : Disjoint (outN E S h) (second E S h) :=
    disjoint_left.mpr (fun z zo zs => (mem_filter.mp zs).2.2.1 (mem_outN.mp zo).2)
  have n1 : h ∉ outN E S h := fun hh => loopfree rev (by omega) hm (mem_outN.mp hh).2
  have n2 : h ∉ second E S h := fun hh => (mem_filter.mp hh).2.1 rfl
  have sub : insert h (outN E S h ∪ second E S h) ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hm
    · rcases mem_union.mp hz with a | b
      · exact outN_subset a
      · exact (mem_filter.mp b).1
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [n1, n2]), card_union_of_disjoint dis] at c
  change 2 * (outN E S h).card + 1 ≤ S.card
  omega

/-- **Backward arcs exist.** -/
theorem backward_exists {D U q t x} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (two : 2 ≤ t) (xm : x ∈ U)
    (heads : (outN D U x).card + 1 = t) (parents : (inN D U x).card + 1 = t)
    (outs : ∀ v ∈ U, v ≠ x → t ≤ (outN D U v).card)
    (ins : ∀ v ∈ U, v ≠ x → t ≤ (inN D U v).card) :
    ∃ e ∈ U, e ≠ x ∧ D x e ≠ true ∧ D e x ≠ true ∧
      ((∃ h ∈ outN D U x, D e h = true) ∨ ∃ p ∈ inN D U x, D p e = true) := by
  classical
  by_contra none
  push Not at none
  let Hs := outN D U x
  let Ps := inN D U x
  let Es := U.filter (fun e => e ≠ x ∧ D x e ≠ true ∧ D e x ≠ true)
  have memE {z} : z ∈ Es ↔ z ∈ U ∧ z ≠ x ∧ D x z ≠ true ∧ D z x ≠ true := mem_filter
  have noHead {e} (he : e ∈ Es) {h} (hh : h ∈ Hs) : D e h ≠ true :=
    (none e (memE.mp he).1 (memE.mp he).2.1 (memE.mp he).2.2.1 (memE.mp he).2.2.2).1 h hh
  have noParent {e} (he : e ∈ Es) {p} (hp : p ∈ Ps) : D p e ≠ true :=
    (none e (memE.mp he).1 (memE.mp he).2.1 (memE.mp he).2.2.1 (memE.mp he).2.2.2).2 p hp
  have classify {z} (zm : z ∈ U) : z = x ∨ z ∈ Hs ∨ z ∈ Ps ∨ z ∈ Es := by
    by_cases a : z = x
    · exact Or.inl a
    by_cases b : D x z = true
    · exact Or.inr (Or.inl (mem_outN.mpr ⟨zm, b⟩))
    by_cases c : D z x = true
    · exact Or.inr (Or.inr (Or.inl (mem_inN.mpr ⟨zm, c⟩)))
    · exact Or.inr (Or.inr (Or.inr (memE.mpr ⟨zm, a, b, c⟩)))
  have xH : x ∉ Hs := fun h => loopfree free (by omega) xm (mem_outN.mp h).2
  have xP : x ∉ Ps := fun h => loopfree free (by omega) xm (mem_inN.mp h).2
  have HP : Disjoint Hs Ps := disjoint_left.mpr (fun z zh zp =>
    digonfree free (by omega) xm (outN_subset zh) (mem_outN.mp zh).2 (mem_inN.mp zp).2)
  -- the outside class has at most `t + 1` labels
  have sizeE : Es.card ≤ t + 1 := by
    have dE : Disjoint Es (insert x (Hs ∪ Ps)) := disjoint_left.mpr (fun z ze zr => by
      obtain ⟨_, a, b, c⟩ := memE.mp ze
      rcases mem_insert.mp zr with e | zr
      · exact a e
      · rcases mem_union.mp zr with h | p
        · exact b (mem_outN.mp h).2
        · exact c (mem_inN.mp p).2)
    have sub : Es ∪ insert x (Hs ∪ Ps) ⊆ U := by
      intro z hz
      rcases mem_union.mp hz with ze | zr
      · exact (memE.mp ze).1
      · rcases mem_insert.mp zr with rfl | zr
        · exact xm
        · rcases mem_union.mp zr with h | p
          · exact outN_subset h
          · exact (mem_inN.mp p).1
    have c := card_le_card sub
    rw [card_union_of_disjoint dE, card_insert_of_notMem (by simp [xH, xP]),
      card_union_of_disjoint HP] at c
    change Es.card + ((outN D U x).card + (inN D U x).card + 1) ≤ U.card at c
    omega
  -- a head exists and points into the outside class
  have liveE : Es.Nonempty := by
    obtain ⟨h, hh⟩ : Hs.Nonempty := card_pos.mp (by change 0 < (outN D U x).card; omega)
    have hu := outN_subset hh
    have hne : h ≠ x := fun e => xH (e ▸ hh)
    have deg := outs h hu hne
    have sub : outN D U h ⊆ Hs.erase h ∪ Es := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_outN.mp hz
      rcases classify zm with rfl | zh | zp | ze
      · exact (digonfree free (by omega) hu xm arc (mem_outN.mp hh).2).elim
      · exact mem_union_left _ (mem_erase.mpr ⟨fun e => loopfree free (by omega) hu (e ▸ arc), zh⟩)
      · exact (no_triangle free cut xm hu zm (mem_outN.mp hh).2 arc (mem_inN.mp zp).2).elim
      · exact mem_union_right _ ze
    have c := (card_le_card sub).trans (card_union_le _ _)
    rw [card_erase_of_mem hh] at c
    by_contra empty
    rw [not_nonempty_iff_eq_empty] at empty
    rw [empty, card_empty] at c
    change (outN D U h).card ≤ (outN D U x).card - 1 + 0 at c
    omega
  have subEU : Es ⊆ U := filter_subset _ _
  obtain ⟨e, eE, good⟩ := witness (free.mono_set subEU) (by omega) liveE
  obtain ⟨eU, ex, xe, e_x⟩ := memE.mp eE
  -- inside the outside class: 2·out + in + 1 ≤ |E|
  have inside : 2 * (outN D Es e).card + (inN D Es e).card + 1 ≤ Es.card := by
    have d1 : Disjoint (outN D Es e) (second D Es e) :=
      disjoint_left.mpr (fun z zo zs => (mem_filter.mp zs).2.2.1 (mem_outN.mp zo).2)
    have d2 : Disjoint (outN D Es e ∪ second D Es e) (inN D Es e) :=
      disjoint_left.mpr (fun z zl zi => by
        obtain ⟨zm, arc⟩ := mem_inN.mp zi
        rcases mem_union.mp zl with zo | zs
        · exact digonfree free (by omega) eU (subEU zm) (mem_outN.mp zo).2 arc
        · obtain ⟨_, _, _, j, jm, ej, jz⟩ := mem_filter.mp zs
          exact no_triangle free cut eU (subEU jm) (subEU zm) ej jz arc)
    have n1 : e ∉ outN D Es e ∪ second D Es e ∪ inN D Es e := by
      intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact loopfree free (by omega) eU (mem_outN.mp h).2
        · exact (mem_filter.mp h).2.1 rfl
      · exact loopfree free (by omega) eU (mem_inN.mp h).2
    have sub : insert e (outN D Es e ∪ second D Es e ∪ inN D Es e) ⊆ Es := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact eE
      · rcases mem_union.mp hz with h | h
        · rcases mem_union.mp h with h | h
          · exact outN_subset h
          · exact (mem_filter.mp h).1
        · exact (mem_inN.mp h).1
    have c := card_le_card sub
    rw [card_insert_of_notMem n1, card_union_of_disjoint d2, card_union_of_disjoint d1] at c
    omega
  -- the parents `e` points to and the heads pointing to `e`
  let C := Ps.filter (fun p => D e p = true)
  let B := Hs.filter (fun h => D h e = true)
  have outBound : t ≤ (outN D Es e).card + C.card := by
    have sub : outN D U e ⊆ outN D Es e ∪ C := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_outN.mp hz
      rcases classify zm with rfl | zh | zp | ze
      · exact (e_x arc).elim
      · exact (noHead eE zh arc).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨zp, arc⟩)
      · exact mem_union_left _ (mem_outN.mpr ⟨ze, arc⟩)
    exact (outs e eU ex).trans ((card_le_card sub).trans (card_union_le _ _))
  have inBound : t ≤ (inN D Es e).card + B.card := by
    have sub : inN D U e ⊆ inN D Es e ∪ B := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_inN.mp hz
      rcases classify zm with rfl | zh | zp | ze
      · exact (xe arc).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨zh, arc⟩)
      · exact (noParent eE zp arc).elim
      · exact mem_union_left _ (mem_inN.mpr ⟨ze, arc⟩)
    exact (ins e eU ex).trans ((card_le_card sub).trans (card_union_le _ _))
  have capC : C.card ≤ (inN D U x).card := card_le_card (filter_subset _ _)
  have capB : B.card ≤ (outN D U x).card := card_le_card (filter_subset _ _)
  have liveB : B.Nonempty := card_pos.mp (by omega)
  have subBU : B ⊆ U := (filter_subset _ _).trans outN_subset
  obtain ⟨h, hB, lowh⟩ := low_in (free.mono_set subBU) cut liveB
  obtain ⟨hH, he⟩ := mem_filter.mp hB
  have hU := subBU hB
  have hne : h ≠ x := fun eq => xH (eq ▸ hH)
  -- in-neighbours of that head
  have headIn : inN D U h ⊆ insert x (inN D B h ∪ (Hs \ B) ∪ (Ps \ C)) := by
    intro z hz
    obtain ⟨zm, arc⟩ := mem_inN.mp hz
    rcases classify zm with rfl | zh | zp | ze
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_union_left _ ?_)
      by_cases zb : z ∈ B
      · exact mem_union_left _ (mem_inN.mpr ⟨zb, arc⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨zh, zb⟩)
    · refine mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨zp, fun zc => ?_⟩))
      exact no_triangle free cut hU eU zm he (mem_filter.mp zc).2 arc
    · exact (noHead ze hH arc).elim
  have c1 := (ins h hU hne).trans ((card_le_card headIn).trans (card_insert_le _ _))
  have c2 := card_union_le (inN D B h ∪ (Hs \ B)) (Ps \ C)
  have c3 := card_union_le (inN D B h) (Hs \ B)
  have c4 : (Hs \ B).card + B.card = Hs.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have c5 : (Ps \ C).card + C.card = Ps.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change (Hs \ B).card + B.card = (outN D U x).card at c4
  change (Ps \ C).card + C.card = (inN D U x).card at c5
  omega

#print axioms low_in
#print axioms backward_exists

end LeanCH.BR.FragmentScoreEquality
