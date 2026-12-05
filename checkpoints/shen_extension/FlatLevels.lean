import checkpoints.shen_extension.FlatFloor

/-!
# Levels inside the heads and inside the parents

`U` triangle-free on at most `3t` labels, `x` with `t - 1` heads `H` and `t - 1` parents `P`.
For a head `h` write `λ(h)` for its out-degree inside `H`; for a parent `p` write `λ(p)` for its
in-degree inside `P`.

* `parent_head_levels`: a parent `p` can point to a head `h` only if `λ(h) + λ(p) ≥ t - 1`.
  (The out-neighbours of `h` and the in-neighbours of `p` are disjoint; outside `H`, `P`, `x`
  there are only `t + 1` labels.)
* `backward_cap`: if a head `h` points to a head `h'`, at most `λ(h') + 1` outside labels point
  to `h`.
* `head_has_head`, `parent_has_parent` (balanced carrier): no head is a sink of `H` and no parent
  is a source of `P`, because every head is pointed to by a parent (`mixed_parent_columns`).
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- The marked label with its heads and parents: `2t - 1` labels. -/
theorem core_card {D U q t x} (free : QFree D U q) (cut : 3 ≤ q) (xm : x ∈ U)
    (heads : (outN D U x).card + 1 = t) (parents : (inN D U x).card + 1 = t) :
    (insert x (outN D U x ∪ inN D U x)).card + 1 = 2 * t := by
  classical
  have xH : x ∉ outN D U x := fun h => loopfree free (by omega) xm (mem_outN.mp h).2
  have xP : x ∉ inN D U x := fun h => loopfree free (by omega) xm (mem_inN.mp h).2
  have HP : Disjoint (outN D U x) (inN D U x) := disjoint_left.mpr (fun z zh zp =>
    digonfree free (by omega) xm (outN_subset zh) (mem_outN.mp zh).2 (mem_inN.mp zp).2)
  rw [card_insert_of_notMem (by simp [xH, xP]), card_union_of_disjoint HP]
  omega

/-- The out-neighbours of a head lie among the heads or outside the core. -/
private theorem head_row {D U q t x h} (free : QFree D U q) (cut : 3 ≤ q) (xm : x ∈ U)
    (hm : h ∈ outN D U x) (outh : t ≤ (outN D U h).card) :
    Disjoint (outN D U h \ outN D U x) (insert x (outN D U x ∪ inN D U x)) ∧
      t ≤ (outN D U h \ outN D U x).card + (outN D (outN D U x) h).card := by
  classical
  have hU := outN_subset hm
  have xh := (mem_outN.mp hm).2
  refine ⟨disjoint_left.mpr (fun z za zr => ?_), ?_⟩
  · obtain ⟨zo, zn⟩ := mem_sdiff.mp za
    have hz := (mem_outN.mp zo).2
    rcases mem_insert.mp zr with rfl | zr
    · exact digonfree free (by omega) hU xm hz xh
    · rcases mem_union.mp zr with zh | zp
      · exact zn zh
      · exact no_triangle free cut xm hU (outN_subset zo) xh hz (mem_inN.mp zp).2
  · have split := card_sdiff_add_card_inter (outN D U h) (outN D U x)
    have sub : outN D U h ∩ outN D U x ⊆ outN D (outN D U x) h := by
      intro z hz
      obtain ⟨a, b⟩ := mem_inter.mp hz
      exact mem_outN.mpr ⟨b, (mem_outN.mp a).2⟩
    have := card_le_card sub
    omega

/-- **Levels.** A parent of `x` can point to a head of `x` only if the head's out-degree among the
heads and the parent's in-degree among the parents add up to at least `t - 1`. -/
theorem parent_head_levels {D U q t x p h} (free : QFree D U q) (cut : 3 ≤ q)
    (room : U.card ≤ 3*t) (xm : x ∈ U)
    (heads : (outN D U x).card + 1 = t) (parents : (inN D U x).card + 1 = t)
    (pm : p ∈ inN D U x) (hm : h ∈ outN D U x) (ph : D p h = true)
    (outh : t ≤ (outN D U h).card) (inp : t ≤ (inN D U p).card) :
    t ≤ (outN D (outN D U x) h).card + (inN D (inN D U x) p).card + 1 := by
  classical
  let R := insert x (outN D U x ∪ inN D U x)
  let A := outN D U h \ outN D U x
  let B := inN D U p \ inN D U x
  have hU := outN_subset hm
  have pU := (mem_inN.mp pm).1
  obtain ⟨AR, rowA⟩ := head_row free cut xm hm outh
  obtain ⟨BR, rowB⟩ := head_row (D := fun i j => D j i) free.reverse cut xm pm inp
  have BR' : Disjoint B (insert x (inN D U x ∪ outN D U x)) := BR
  have BRR : Disjoint B R := by
    have : insert x (inN D U x ∪ outN D U x) = R := by
      dsimp only [R]
      rw [union_comm]
    rw [← this]
    exact BR'
  have AB : Disjoint A B := disjoint_left.mpr (fun z za zb =>
    no_triangle free cut pU hU (outN_subset (mem_sdiff.mp za).1) ph
      (mem_outN.mp (mem_sdiff.mp za).1).2 (mem_inN.mp (mem_sdiff.mp zb).1).2)
  have d2 : Disjoint (A ∪ B) R := disjoint_union_left.mpr ⟨AR, BRR⟩
  have sub : A ∪ B ∪ R ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with zl | zr
    · rcases mem_union.mp zl with za | zb
      · exact outN_subset (mem_sdiff.mp za).1
      · exact (mem_inN.mp (mem_sdiff.mp zb).1).1
    · rcases mem_insert.mp zr with rfl | zr
      · exact xm
      · rcases mem_union.mp zr with zh | zp
        · exact outN_subset zh
        · exact (mem_inN.mp zp).1
  have total := card_le_card sub
  rw [card_union_of_disjoint d2, card_union_of_disjoint AB] at total
  have core := core_card free cut xm heads parents
  change A.card + B.card + R.card ≤ U.card at total
  change R.card + 1 = 2 * t at core
  change t ≤ A.card + (outN D (outN D U x) h).card at rowA
  change t ≤ B.card + (inN D (inN D U x) p).card at rowB
  omega

/-- **Cap on backward arcs.** If a head `h` points to a head `h'`, the labels outside the core
that point to `h` number at most one more than the out-degree of `h'` among the heads. -/
theorem backward_cap {D U q t x h h'} (free : QFree D U q) (cut : 3 ≤ q)
    (room : U.card ≤ 3*t) (xm : x ∈ U)
    (heads : (outN D U x).card + 1 = t) (parents : (inN D U x).card + 1 = t)
    (hm : h ∈ outN D U x) (hm' : h' ∈ outN D U x) (arc : D h h' = true)
    (outh' : t ≤ (outN D U h').card) :
    (inN D U h \ insert x (outN D U x ∪ inN D U x)).card ≤
      (outN D (outN D U x) h').card + 1 := by
  classical
  let R := insert x (outN D U x ∪ inN D U x)
  let X := inN D U h \ R
  let Y := outN D U h' \ outN D U x
  have hU := outN_subset hm
  have hU' := outN_subset hm'
  obtain ⟨YR, rowY⟩ := head_row free cut xm hm' outh'
  have XR : Disjoint X R := disjoint_left.mpr (fun z zx zr => (mem_sdiff.mp zx).2 zr)
  have XY : Disjoint X Y := disjoint_left.mpr (fun z zx zy =>
    no_triangle free cut hU hU' (outN_subset (mem_sdiff.mp zy).1) arc
      (mem_outN.mp (mem_sdiff.mp zy).1).2 (mem_inN.mp (mem_sdiff.mp zx).1).2)
  have d2 : Disjoint (X ∪ Y) R := disjoint_union_left.mpr ⟨XR, YR⟩
  have sub : X ∪ Y ∪ R ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with zl | zr
    · rcases mem_union.mp zl with zx | zy
      · exact (mem_inN.mp (mem_sdiff.mp zx).1).1
      · exact outN_subset (mem_sdiff.mp zy).1
    · rcases mem_insert.mp zr with rfl | zr
      · exact xm
      · rcases mem_union.mp zr with zh | zp
        · exact outN_subset zh
        · exact (mem_inN.mp zp).1
  have total := card_le_card sub
  rw [card_union_of_disjoint d2, card_union_of_disjoint XY] at total
  have core := core_card free cut xm heads parents
  change X.card + Y.card + R.card ≤ U.card at total
  change R.card + 1 = 2 * t at core
  change t ≤ Y.card + (outN D (outN D U x) h').card at rowY
  change X.card ≤ (outN D (outN D U x) h').card + 1
  omega

/-- **The level window of a backward arc.** If an outside label `e` points to a head `h`, then
with `α` heads and `γ` parents pointing to `e`:  `t - α - γ ≤ λ(h) ≤ t - 2 - α`. All heads that
`e` points to have their level inside a window of width `γ - 2`. -/
theorem backward_level {D U q t x e h} (free : QFree D U q) (cut : 3 ≤ q)
    (room : U.card ≤ 3*t) (xm : x ∈ U)
    (heads : (outN D U x).card + 1 = t) (parents : (inN D U x).card + 1 = t)
    (em : e ∈ U) (ex : e ≠ x) (xe : D x e ≠ true) (e_x : D e x ≠ true)
    (hm : h ∈ outN D U x) (eh : D e h = true)
    (ine : t ≤ (inN D U e).card) (outh : t ≤ (outN D U h).card) :
    t ≤ (outN D (outN D U x) h).card + (inN D (outN D U x) e).card +
          (inN D (inN D U x) e).card ∧
      (outN D (outN D U x) h).card + (inN D (outN D U x) e).card + 2 ≤ t := by
  classical
  let R := insert x (outN D U x ∪ inN D U x)
  let X := inN D U e \ R
  let Y := outN D U h \ outN D U x
  have hU := outN_subset hm
  obtain ⟨YR, rowY⟩ := head_row free cut xm hm outh
  constructor
  · have XR : Disjoint X R := disjoint_left.mpr (fun z zx zr => (mem_sdiff.mp zx).2 zr)
    have XY : Disjoint X Y := disjoint_left.mpr (fun z zx zy =>
      no_triangle free cut em hU (outN_subset (mem_sdiff.mp zy).1) eh
        (mem_outN.mp (mem_sdiff.mp zy).1).2 (mem_inN.mp (mem_sdiff.mp zx).1).2)
    have eR : e ∉ R := by
      intro h1
      rcases mem_insert.mp h1 with a | b
      · exact ex a
      · rcases mem_union.mp b with c | d
        · exact xe (mem_outN.mp c).2
        · exact e_x (mem_inN.mp d).2
    have eX : e ∉ X := fun h1 => loopfree free (by omega) em (mem_inN.mp (mem_sdiff.mp h1).1).2
    have eY : e ∉ Y := fun h1 =>
      digonfree free (by omega) em hU eh (mem_outN.mp (mem_sdiff.mp h1).1).2
    have d2 : Disjoint (X ∪ Y) R := disjoint_union_left.mpr ⟨XR, YR⟩
    have ne : e ∉ X ∪ Y ∪ R := by
      intro h1
      rcases mem_union.mp h1 with h2 | h3
      · rcases mem_union.mp h2 with a | b
        · exact eX a
        · exact eY b
      · exact eR h3
    have sub : insert e (X ∪ Y ∪ R) ⊆ U := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact em
      rcases mem_union.mp hz with zl | zr
      · rcases mem_union.mp zl with zx | zy
        · exact (mem_inN.mp (mem_sdiff.mp zx).1).1
        · exact outN_subset (mem_sdiff.mp zy).1
      · rcases mem_insert.mp zr with rfl | zr
        · exact xm
        · rcases mem_union.mp zr with zh | zp
          · exact outN_subset zh
          · exact (mem_inN.mp zp).1
    have total := card_le_card sub
    rw [card_insert_of_notMem ne, card_union_of_disjoint d2, card_union_of_disjoint XY] at total
    have core := core_card free cut xm heads parents
    have split := card_sdiff_add_card_inter (inN D U e) R
    have inner : inN D U e ∩ R ⊆ inN D (outN D U x) e ∪ inN D (inN D U x) e := by
      intro z hz
      obtain ⟨zi, zr⟩ := mem_inter.mp hz
      have arc := (mem_inN.mp zi).2
      rcases mem_insert.mp zr with rfl | zr
      · exact (xe arc).elim
      · rcases mem_union.mp zr with zh | zp
        · exact mem_union_left _ (mem_inN.mpr ⟨zh, arc⟩)
        · exact mem_union_right _ (mem_inN.mpr ⟨zp, arc⟩)
    have innerCard := (card_le_card inner).trans (card_union_le _ _)
    change X.card + Y.card + R.card + 1 ≤ U.card at total
    change R.card + 1 = 2 * t at core
    change t ≤ Y.card + (outN D (outN D U x) h).card at rowY
    change X.card + (inN D U e ∩ R).card = (inN D U e).card at split
    omega
  · have d : Disjoint (outN D (outN D U x) h) (inN D (outN D U x) e) :=
      disjoint_left.mpr (fun z zo zi =>
        no_triangle free cut em hU (outN_subset (mem_outN.mp zo).1) eh (mem_outN.mp zo).2
          (mem_inN.mp zi).2)
    have sub : outN D (outN D U x) h ∪ inN D (outN D U x) e ⊆ (outN D U x).erase h := by
      intro z hz
      rcases mem_union.mp hz with a | b
      · exact mem_erase.mpr ⟨fun eq => loopfree free (by omega) hU (eq ▸ (mem_outN.mp a).2),
          (mem_outN.mp a).1⟩
      · exact mem_erase.mpr ⟨fun eq => digonfree free (by omega) em hU eh
          (eq ▸ (mem_inN.mp b).2), (mem_inN.mp b).1⟩
    have c := card_le_card sub
    rw [card_union_of_disjoint d, card_erase_of_mem hm] at c
    have pos := card_pos.mpr ⟨h, hm⟩
    omega

/-- **No head is a sink of the heads.** -/
theorem head_has_head {D U q t x h} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t) (hm : h ∈ outN D U x) :
    (outN D (outN D U x) h).Nonempty := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  have parents : (inN D U x).card + 1 = t := by
    rw [balanced x xm]
    exact heads
  obtain ⟨a, am, _, _, _, _, _, ah, _⟩ := (mixed_parent_columns carrier cut balanced room).column h hm
  have aU := (mem_inN.mp am).1
  have ax := (mem_inN.mp am).2
  have hU := outN_subset hm
  have ane : a ≠ x := fun eq => loopfree free (by omega) xm (eq ▸ ax)
  have hne : h ≠ x := fun eq => loopfree free (by omega) xm (eq ▸ (mem_outN.mp hm).2)
  have ina : t ≤ (inN D U a).card := (carrier.other a aU ane).trans_eq (balanced a aU).symm
  have level := parent_head_levels free cut room xm heads parents am hm ah
    (carrier.other h hU hne) ina
  have small : (inN D (inN D U x) a).card + 1 ≤ (inN D U x).card := by
    have sub : inN D (inN D U x) a ⊆ (inN D U x).erase a := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_inN.mp hz
      exact mem_erase.mpr ⟨fun eq => loopfree free (by omega) aU (eq ▸ arc), zm⟩
    have c := card_le_card sub
    rw [card_erase_of_mem am] at c
    have := card_pos.mpr ⟨a, am⟩
    omega
  exact card_pos.mp (by omega)

/-- **No parent is a source of the parents**, the mirror. -/
theorem parent_has_parent {D U q t x p} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t) (pm : p ∈ inN D U x) :
    (inN D (inN D U x) p).Nonempty :=
  head_has_head (D := fun i j => D j i)
    ⟨carrier.free.reverse, carrier.marked,
      fun v hv ne => (carrier.other v hv ne).trans_eq (balanced v hv).symm, carrier.remaining⟩
    cut (fun v hv => (balanced v hv).symm) room
    (by
      have := balanced x carrier.marked
      change (inN D U x).card + 1 = t
      omega) pm

#print axioms parent_head_levels
#print axioms backward_cap
#print axioms backward_level
#print axioms head_has_head
#print axioms parent_has_parent

end LeanCH.BR.FragmentScoreEquality
