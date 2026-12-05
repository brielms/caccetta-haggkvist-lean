import checkpoints.shen_extension.FlatOutside

/-!
# How many backward arcs a defective outside label has

Setting of `FlatBackward`: `U` triangle-free on at most `3t` labels, `x` with `t - 1` parents,
`e` not adjacent to `x`. Let `A` be the heads of `x` that `e` points to and `γ` the number of
parents of `x` that point to `e`.

* `backward_room`: for `h ∈ A`, at most `γ - 2` labels of `A` other than `h` are not
  out-neighbours of `h` (the count of `backward_pair` with one more disjoint piece).
* `backward_heads`: `|A| + 3 ≤ 2γ` when `A` is nonempty. Take `h ∈ A` with at most
  `(|A| - 1)/2` out-neighbours inside `A`.
* `backward_parents`: the mirror, `γ + 3 ≤ 2|A|` when some parent points to `e`.

Together: a label with one backward arc has at least three of each kind.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- The count of `backward_pair` with the heads that `e` points to and `h` does not. -/
theorem backward_room {D U q t x e h} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (xm : x ∈ U) (em : e ∈ U) (hm : h ∈ U) (ne : e ≠ x)
    (xh : D x h = true) (eh : D e h = true) (xe : D x e ≠ true) (ex : D e x ≠ true)
    (ine : t ≤ (inN D U e).card) (outh : t ≤ (outN D U h).card) :
    (inN D U x).card + 3 +
        (((outN D U x ∩ outN D U e).erase h) \ outN D U h).card ≤
      t + (inN D U x ∩ inN D U e).card := by
  classical
  let A := inN D U e
  let B := outN D U h
  let P := inN D U x
  let T : Finset ℕ := {e, h, x}
  let Q := P \ A
  let Y := ((outN D U x ∩ outN D U e).erase h) \ B
  have hx : h ≠ x := by
    intro eq
    rw [eq] at xh
    exact loopfree free (by omega) xm xh
  have he : h ≠ e := by
    intro eq
    rw [eq] at eh
    exact loopfree free (by omega) em eh
  have cardT : T.card = 3 := by
    dsimp only [T]
    rw [card_insert_of_notMem (by simp [he.symm, ne]), card_insert_of_notMem (by simp [hx]),
      card_singleton]
  have memT {z} (hz : z ∈ T) : z = e ∨ z = h ∨ z = x := by
    simpa [T] using hz
  have memY {z} (hz : z ∈ Y) : z ∈ U ∧ z ≠ h ∧ D x z = true ∧ D e z = true ∧ z ∉ B := by
    obtain ⟨z1, zb⟩ := mem_sdiff.mp hz
    obtain ⟨zh, z2⟩ := mem_erase.mp z1
    obtain ⟨zx, ze⟩ := mem_inter.mp z2
    exact ⟨outN_subset zx, zh, (mem_outN.mp zx).2, (mem_outN.mp ze).2, zb⟩
  have AB : Disjoint A B := disjoint_left.mpr (fun z za zb =>
    no_triangle free cut (mem_inN.mp za).1 em hm (mem_inN.mp za).2 eh (mem_outN.mp zb).2)
  have AT : Disjoint A T := disjoint_left.mpr (fun z za zt => by
    have arc := (mem_inN.mp za).2
    rcases memT zt with rfl | rfl | rfl
    · exact loopfree free (by omega) em arc
    · exact digonfree free (by omega) hm em arc eh
    · exact xe arc)
  have BT : Disjoint B T := disjoint_left.mpr (fun z zb zt => by
    have arc := (mem_outN.mp zb).2
    rcases memT zt with rfl | rfl | rfl
    · exact digonfree free (by omega) hm em arc eh
    · exact loopfree free (by omega) hm arc
    · exact digonfree free (by omega) hm xm arc xh)
  have AQ : Disjoint A Q := disjoint_sdiff
  have BQ : Disjoint B Q := disjoint_left.mpr (fun z zb zq =>
    no_triangle free cut (mem_inN.mp (mem_sdiff.mp zq).1).1 xm hm
      (mem_inN.mp (mem_sdiff.mp zq).1).2 xh (mem_outN.mp zb).2)
  have TQ : Disjoint T Q := disjoint_left.mpr (fun z zt zq => by
    have arc := (mem_inN.mp (mem_sdiff.mp zq).1).2
    rcases memT zt with rfl | rfl | rfl
    · exact ex arc
    · exact digonfree free (by omega) hm xm arc xh
    · exact loopfree free (by omega) xm arc)
  have AY : Disjoint A Y := disjoint_left.mpr (fun z za zy => by
    obtain ⟨zu, _, _, ez, _⟩ := memY zy
    exact digonfree free (by omega) em zu ez (mem_inN.mp za).2)
  have BY : Disjoint B Y := disjoint_left.mpr (fun z zb zy => (memY zy).2.2.2.2 zb)
  have TY : Disjoint T Y := disjoint_left.mpr (fun z zt zy => by
    obtain ⟨_, zh, xz, ez, _⟩ := memY zy
    rcases memT zt with rfl | rfl | rfl
    · exact loopfree free (by omega) em ez
    · exact zh rfl
    · exact loopfree free (by omega) xm xz)
  have QY : Disjoint Q Y := disjoint_left.mpr (fun z zq zy => by
    obtain ⟨zu, _, xz, _, _⟩ := memY zy
    exact digonfree free (by omega) xm zu xz (mem_inN.mp (mem_sdiff.mp zq).1).2)
  have d2 : Disjoint (A ∪ B) T := disjoint_union_left.mpr ⟨AT, BT⟩
  have d3 : Disjoint (A ∪ B ∪ T) Q :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨AQ, BQ⟩, TQ⟩
  have d4 : Disjoint (A ∪ B ∪ T ∪ Q) Y :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨AY, BY⟩, TY⟩, QY⟩
  have sub : A ∪ B ∪ T ∪ Q ∪ Y ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with h0 | zy
    · rcases mem_union.mp h0 with h1 | zq
      · rcases mem_union.mp h1 with h2 | zt
        · rcases mem_union.mp h2 with za | zb
          · exact (mem_inN.mp za).1
          · exact outN_subset zb
        · rcases memT zt with rfl | rfl | rfl
          · exact em
          · exact hm
          · exact xm
      · exact (mem_inN.mp (mem_sdiff.mp zq).1).1
    · exact (memY zy).1
  have total := card_le_card sub
  rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d2,
    card_union_of_disjoint AB, cardT] at total
  have split := card_sdiff_add_card_inter P A
  change (inN D U x).card + 3 + Y.card ≤ t + (P ∩ A).card
  change t ≤ A.card at ine
  change t ≤ B.card at outh
  change Q.card + (P ∩ A).card = (inN D U x).card at split
  omega

/-- **Heads against parents.** If `e` points to a head of `x`, the heads it points to number at
most `2γ - 3`, `γ` the parents of `x` pointing to `e`. -/
theorem backward_heads {D U q t x e} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (xm : x ∈ U) (em : e ∈ U) (ne : e ≠ x) (xe : D x e ≠ true) (ex : D e x ≠ true)
    (parents : (inN D U x).card + 1 = t) (ine : t ≤ (inN D U e).card)
    (outs : ∀ v ∈ U, v ≠ x → t ≤ (outN D U v).card)
    (live : (outN D U x ∩ outN D U e).Nonempty) :
    (outN D U x ∩ outN D U e).card + 3 ≤ 2 * (inN D U x ∩ inN D U e).card := by
  classical
  let A := outN D U x ∩ outN D U e
  have subAU : A ⊆ U := inter_subset_left.trans outN_subset
  obtain ⟨h, hA, low⟩ := low_in (D := fun i j => D j i) (free.mono_set subAU).reverse cut live
  change 2 * (outN D A h).card + 1 ≤ A.card at low
  obtain ⟨hx, he⟩ := mem_inter.mp hA
  have hU := subAU hA
  have hne : h ≠ x := fun eq => loopfree free (by omega) xm (eq ▸ (mem_outN.mp hx).2)
  have count := backward_room free cut room xm em hU ne (mem_outN.mp hx).2 (mem_outN.mp he).2
    xe ex ine (outs h hU hne)
  have cover : A ⊆ insert h (outN D A h ∪ ((A.erase h) \ outN D U h)) := by
    intro z zA
    by_cases zh : z = h
    · exact zh ▸ mem_insert_self _ _
    by_cases arc : D h z = true
    · exact mem_insert_of_mem (mem_union_left _ (mem_outN.mpr ⟨zA, arc⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨zh, zA⟩, fun zo => arc (mem_outN.mp zo).2⟩))
  have c := (card_le_card cover).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) 1))
  change A.card + 3 ≤ 2 * (inN D U x ∩ inN D U e).card
  change (inN D U x).card + 3 + ((A.erase h) \ outN D U h).card ≤
    t + (inN D U x ∩ inN D U e).card at count
  omega

/-- **Parents against heads**, the mirror. -/
theorem backward_parents {D U q t x e} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (xm : x ∈ U) (em : e ∈ U) (ne : e ≠ x) (xe : D x e ≠ true) (ex : D e x ≠ true)
    (heads : (outN D U x).card + 1 = t) (oute : t ≤ (outN D U e).card)
    (ins : ∀ v ∈ U, v ≠ x → t ≤ (inN D U v).card)
    (live : (inN D U x ∩ inN D U e).Nonempty) :
    (inN D U x ∩ inN D U e).card + 3 ≤ 2 * (outN D U x ∩ outN D U e).card :=
  backward_heads (D := fun i j => D j i) free.reverse cut room xm em ne ex xe heads oute ins live

#print axioms backward_room
#print axioms backward_heads
#print axioms backward_parents

end LeanCH.BR.FragmentScoreEquality
