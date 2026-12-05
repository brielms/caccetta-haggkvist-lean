import checkpoints.laws_external_20261130.results.ext_cycle_excursion

namespace LeanCH.BR.ExtL2ReturnCover
open Finset BRq2 BRq3

private theorem heads_in {D : CH.Digraph} {V B C H N : Finset ℕ} {x : ℕ}
    (rows : outN D V x ⊆ B ∪ H ∪ N) :
    outN D V x ⊆ outN D (B \ C) x ∪ C ∪ H ∪ N := by
  intro y hy
  rcases mem_union.mp (rows hy) with bh | n
  · apply mem_union_left
    rcases mem_union.mp bh with b | h
    · apply mem_union_left
      by_cases c : y ∈ C
      · exact mem_union_right _ c
      exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨b,c⟩,(mem_outN.mp hy).2⟩)
    exact mem_union_right _ h
  exact mem_union_right _ n

private theorem union_cap (I C H N : Finset ℕ) :
    (I ∪ C ∪ H ∪ N).card ≤ I.card+C.card+H.card+N.card := by
  have a := card_union_le I C
  have b := card_union_le (I∪C) H
  have c := card_union_le (I∪C∪H) N
  omega

/-- A cover by source rows and earlier vertices has size at least the
next-shell deficit, with a single unit of possible loss above order q. -/
theorem cover_bound {D : CH.Digraph} {V B C H N : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (q1 : 1 ≤ q)
    (deg : ∀ x ∈ B, r ≤ (outN D V x).card)
    (covered : ∀ x ∈ B \ C, outN D V x ⊆ B ∪ H ∪ N)
    (nonempty : (B \ C).Nonempty) (cap : (B \ C).card ≤ 2 * q) :
    r ≤ N.card+C.card+H.card+1 ∧
      ((B \ C).card ≤ q → r ≤ N.card+C.card+H.card) := by
  classical
  let R := B \ C
  have sub : R ⊆ B := sdiff_subset
  have localFree := free.mono_set (sub.trans bv)
  have count (x : ℕ) (hx : x ∈ R) :
      r ≤ (outN D R x).card+C.card+H.card+N.card :=
    (deg x (sub hx)).trans ((card_le_card (heads_in (C := C) (covered x hx))).trans
      (union_cap _ _ _ _))
  constructor
  · by_contra! shy
    have lb := ExtRowInduction.base_two q1 D R nonempty
      (fun x hx => by have := count x hx; omega) localFree
    change R.card ≤ 2*q at cap
    omega
  intro ac
  obtain ⟨x,hx,sink⟩ := exists_sink localFree nonempty ac
  have zero : outN D R x = ∅ := eq_empty_iff_forall_notMem.mpr (by
    intro y hy
    exact sink y (mem_outN.mp hy).1 (mem_outN.mp hy).2)
  have bound := count x hx
  rw [zero,card_empty] at bound
  omega

/-- If the cover is short by one, its earlier heads, deleted source rows,
and the whole next shell are simultaneously reached by many remaining rows. -/
theorem cover_equality_fans {D : CH.Digraph} {V B C H N : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (q1 : 1 ≤ q)
    (deg : ∀ x ∈ B, r ≤ (outN D V x).card)
    (covered : ∀ x ∈ B \ C, outN D V x ⊆ B ∪ H ∪ N)
    (nonempty : (B \ C).Nonempty) (cap : (B \ C).card ≤ 2 * q)
    (tight : N.card + C.card + H.card + 1 = r) :
    ∃ G ⊆ B \ C, 2*q+2 ≤ (B \ C).card+G.card ∧
      ∀ x ∈ G, ∀ y ∈ C ∪ H ∪ N, D x y=true := by
  classical
  let R := B \ C
  have sub : R ⊆ B := sdiff_subset
  have pos (x : ℕ) (hx : x ∈ R) : 1 ≤ (outN D R x).card := by
    have bound := (deg x (sub hx)).trans ((card_le_card
      (heads_in (C := C) (covered x hx))).trans (union_cap _ _ _ _))
    change r ≤ (outN D R x).card+C.card+H.card+N.card at bound
    omega
  let G := R.filter fun x => (outN D R x).card=1
  have many := ExtStrictCoreDonors.strict_core_donors q1
    (free.mono_set (sub.trans bv)) nonempty pos cap
  refine ⟨G,filter_subset _ _,many,?_⟩
  intro x xg y ym
  obtain ⟨hx,one⟩ := mem_filter.mp xg
  let U := outN D R x ∪ C ∪ H ∪ N
  have inside : outN D V x ⊆ U := heads_in (covered x hx)
  have small : U.card ≤ r := by
    have bound := union_cap (outN D R x) C H N
    change U.card ≤ _ at bound
    omega
  have eq := eq_of_subset_of_card_le inside (small.trans (deg x (sub hx)))
  have yu : y ∈ U := by
    rcases mem_union.mp ym with ch | n
    · apply mem_union_left
      rcases mem_union.mp ch with c | h
      · exact mem_union_left _ (mem_union_right _ c)
      exact mem_union_right _ h
    exact mem_union_right _ n
  exact (mem_outN.mp (eq.ge yu)).2

/-- Covering all earlier exits from the undeleted rows exposes a smaller
CH instance at each proposed surviving degree. -/
theorem cover_order {D : CH.Digraph} {V B C H N : Finset ℕ} {q r l : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (ch : ExtRowInduction.CHdegAt q l)
    (degree : ∀ x ∈ B, r ≤ (outN D V x).card)
    (rows : ∀ x ∈ B \ C, outN D V x ⊆ B ∪ H ∪ N) (ne : (B \ C).Nonempty)
    (enough : l + C.card + H.card + N.card ≤ r) : q*l < (B \ C).card := by
  apply ch D (B \ C) ne _ (free.mono_set (sdiff_subset.trans bv))
  intro x hx
  have bound := (degree x (mem_sdiff.mp hx).1).trans ((card_le_card
    (heads_in (C := C) (rows x hx))).trans (union_cap _ _ _ _))
  omega

#print axioms cover_order

#print axioms cover_bound
#print axioms cover_equality_fans
end LeanCH.BR.ExtL2ReturnCover
