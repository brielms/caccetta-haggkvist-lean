import checkpoints.shen_extension.FlatBalanceTest

/-!
# Backward arcs around a short vertex come in pairs

`U` is a triangle-free digraph on at most `3t` labels and `x` a label. Call the out-neighbours
of `x` its heads and the in-neighbours its parents; a label `e` not adjacent to `x` is outside.
In the circulant pattern every arc between the outside and the heads goes from a head, and every
arc between the parents and the outside goes to a parent. The other two kinds are backward.

* `backward_pair`: if an outside label `e` of in-degree at least `t` points to a head `h` of
  out-degree at least `t`, then all but at most `t - 3` parents of `x` point to `e`. When `x` has
  `t - 1` parents that is at least two.
* `backward_pair_out`: the mirror statement, for a parent pointing to an outside label.

Both are one count: the in-neighbours of `e`, the out-neighbours of `h`, the three labels
`e`, `h`, `x` and the parents of `x` that do not point to `e` are pairwise disjoint.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

theorem no_triangle {D U q a b c} (free : QFree D U q) (cut : 3 ≤ q) (am : a ∈ U) (bm : b ∈ U)
    (cm : c ∈ U) (ab : D a b = true) (bc : D b c = true) (ca : D c a = true) : False :=
  free a 3 (by omega) cut (.step bm ab (.step cm bc (.step am ca (.refl a))))

/-- **Backward arcs come in pairs.** An outside label `e` that points to a head `h` of `x`
receives arcs from all but at most `t - 3` parents of `x`. -/
theorem backward_pair {D U q t x e h} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (xm : x ∈ U) (em : e ∈ U) (hm : h ∈ U) (ne : e ≠ x)
    (xh : D x h = true) (eh : D e h = true) (xe : D x e ≠ true) (ex : D e x ≠ true)
    (ine : t ≤ (inN D U e).card) (outh : t ≤ (outN D U h).card) :
    (inN D U x).card + 3 ≤ t + (inN D U x ∩ inN D U e).card := by
  classical
  let A := inN D U e
  let B := outN D U h
  let P := inN D U x
  let T : Finset ℕ := {e, h, x}
  let Q := P \ A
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
  have d2 : Disjoint (A ∪ B) T := disjoint_union_left.mpr ⟨AT, BT⟩
  have d3 : Disjoint (A ∪ B ∪ T) Q :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨AQ, BQ⟩, TQ⟩
  have sub : A ∪ B ∪ T ∪ Q ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with h1 | zq
    · rcases mem_union.mp h1 with h2 | zt
      · rcases mem_union.mp h2 with za | zb
        · exact (mem_inN.mp za).1
        · exact outN_subset zb
      · rcases memT zt with rfl | rfl | rfl
        · exact em
        · exact hm
        · exact xm
    · exact (mem_inN.mp (mem_sdiff.mp zq).1).1
  have total := card_le_card sub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint AB, cardT]
    at total
  have split := card_sdiff_add_card_inter P A
  change (inN D U x).card + 3 ≤ t + (P ∩ A).card
  change t ≤ A.card at ine
  change t ≤ B.card at outh
  change Q.card + (P ∩ A).card = (inN D U x).card at split
  omega

/-- **The mirror.** An outside label `e` that receives an arc from a parent `p` of `x` points to
all but at most `t - 3` heads of `x`. -/
theorem backward_pair_out {D U q t x e p} (free : QFree D U q) (cut : 3 ≤ q)
    (room : U.card ≤ 3*t) (xm : x ∈ U) (em : e ∈ U) (pm : p ∈ U) (ne : e ≠ x)
    (px : D p x = true) (pe : D p e = true) (xe : D x e ≠ true) (ex : D e x ≠ true)
    (oute : t ≤ (outN D U e).card) (inp : t ≤ (inN D U p).card) :
    (outN D U x).card + 3 ≤ t + (outN D U x ∩ outN D U e).card :=
  backward_pair (D := fun i j => D j i) free.reverse cut room xm em pm ne px pe ex xe oute inp

#print axioms backward_pair
#print axioms backward_pair_out

end LeanCH.BR.FragmentScoreEquality
