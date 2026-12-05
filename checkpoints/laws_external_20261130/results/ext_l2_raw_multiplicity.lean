import checkpoints.laws_external_20261130.results.ext_l2_far_incidence

namespace LeanCH.BR.ExtL2RawMultiplicity
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtL2FarIncidence

/-- Trim the low-exit rows to at most q and use their sink. The cutoff
q+d−l permits cyclic terminal shells strictly above q. -/
theorem many {D : CH.Digraph} {V B : Finset ℕ} {q d l : ℕ} (back : ℕ → ℕ)
    (free : QFree D V q) (bv : B ⊆ V) (q1 : 1 ≤ q)
    (bill : ∀ z ∈ B, d ≤ (outN D B z).card + back z)
    (size : B.card < q + (d - l)) :
    min B.card (d-l) ≤ (B.filter fun z => l<back z).card := by
  classical
  let H := B.filter fun z => l<back z
  have hb : H ⊆ B := filter_subset _ _
  by_contra! fail
  change H.card < min B.card (d-l) at fail
  let A := B \ H
  have ac : A.card+H.card=B.card := card_sdiff_add_card_eq_card hb
  obtain ⟨G,ga,gc⟩ := exists_subset_card_eq (min_le_right q A.card)
  have gb : G ⊆ B := ga.trans sdiff_subset
  have ne : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,zg,sink⟩ := exists_sink (free.mono_set (gb.trans bv)) ne (by omega)
  have outside : outN D B z ⊆ B \ G := by
    intro x hx
    obtain ⟨xb,edge⟩ := mem_outN.mp hx
    exact mem_sdiff.mpr ⟨xb,fun xg => sink x xg edge⟩
  have ol := card_le_card outside
  have oc := card_sdiff_add_card_eq_card gb
  have zh := (mem_sdiff.mp (ga zg)).2
  have low : back z ≤ l := by
    by_contra! high
    exact zh (mem_filter.mpr ⟨gb zg,high⟩)
  have cost := bill z (gb zg)
  omega

/-- Count earlier heads in the actual rooted graph. For example, with l=0,
a width w<q+d at deficit d forces at least min(w,d) distinct raw rows. -/
theorem raw_rows {D : CH.Digraph} {V : Finset ℕ} {u q r j d l : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : j + 2 ≤ q)
    (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (deficit : d + (bfs D V u (j + 2)).card ≤ r)
    (size : (bfs D V u (j + 1)).card < q + (d - l)) :
    let B := bfs D V u (j+1)
    min B.card (d-l) ≤ (B.filter fun z => l<(outN D (puncture D V u j) z).card).card := by
  classical
  let P := puncture D V u j
  let B := bfs D V u (j+1)
  let T := bfs D V u (j+2)
  apply many (fun z => (outN D P z).card) free (bfs_sub hu _) (by omega) _ size
  intro z zb
  have zm : z ∈ puncture D V u (j+1) := by
    rw [puncture_succ]
    exact mem_union_right _ zb
  have split : outN D V z ⊆ outN D P z ∪ outN D B z ∪ T := by
    intro x hx
    have place := puncture_step free hu time zm hx
    rw [puncture_succ,puncture_succ] at place
    rcases mem_union.mp place with pb | xt
    · apply mem_union_left
      rcases mem_union.mp pb with xp | xb
      · exact mem_union_left _ (mem_outN.mpr ⟨xp,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨xb,(mem_outN.mp hx).2⟩)
    · exact mem_union_right _ xt
  have price := (deg z (bfs_sub hu _ zb)).trans ((card_le_card split).trans (card_union_le _ _))
  have parts := card_union_le (outN D P z) (outN D B z)
  change d+T.card ≤ r at deficit
  change d ≤ (outN D B z).card+(outN D P z).card
  omega

/-- At a failed TARGET-A floor the width constraint for l=0 follows from
signed accounting, independent of all previous dips and tail closures. -/
theorem violation_rows {D : CH.Digraph} {V : Finset ℕ} {u q r j E A : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : j + 2 ≤ q)
    (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (account : A + (bfs D V u (j + 1)).card = E + r)
    (bad : (bfs D V u (j + 2)).card < min r (q - E)) :
    let B := bfs D V u (j+1)
    let d := r-(bfs D V u (j+2)).card
    min B.card d ≤ (B.filter fun z => 0<(outN D (puncture D V u j) z).card).card := by
  dsimp only
  have h := raw_rows (d := r-(bfs D V u (j+2)).card) (l := 0) free hu time deg
    (by omega) (by omega)
  simpa using h

#print axioms many
#print axioms raw_rows
/-- info: 'LeanCH.BR.ExtL2RawMultiplicity.violation_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms violation_rows
end LeanCH.BR.ExtL2RawMultiplicity
