import checkpoints.laws_external_20261130.results.ext_return_wide

namespace LeanCH.BR.ExtMeasuredExcursions
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture

/-- The four diagonal radius-six shapes in the coordinator's 23:20 table.
Width r or r+1 is allowed in the fifth layer. Its actual excess pays for
the sixth layer. All parameters other than the displayed profile are free. -/
theorem diagonal_sixth_floor {D : CH.Digraph} {V : Finset ℕ} {u r : ℕ}
    (free : QFree D V r) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (one : (bfs D V u 1).card = r)
    (shape : let w := fun i => (bfs D V u i).card
      (w 2, w 3, w 4) = (r, r + 1, r - 1) ∨ (w 2, w 3, w 4) = (r, r + 2, r - 2) ∨
      (w 2, w 3, w 4) = (r + 1, r - 1, r) ∨ (w 2, w 3, w 4) = (r + 1, r + 1, r - 2))
    (five : (bfs D V u 5).card ≤ r + 1) :
    r ≤ (bfs D V u 6).card + ((bfs D V u 5).card-r) := by
  let L := bfs D V u
  have pc1 : (puncture D V u 1).card=r := by simpa [puncture] using one
  have pc2 := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := 1)
  rw [pc1] at pc2
  change (puncture D V u 2).card=r+(bfs D V u 2).card at pc2
  dsimp only at shape
  simp only [Prod.mk.injEq] at shape
  rcases shape with ⟨two,three,four⟩ | ⟨two,three,four⟩ | ⟨two,three,four⟩ | ⟨two,three,four⟩
  · have early : (puncture D V u 2).card ≤ 2*r := by omega
    have ne : (L 4).Nonempty := card_pos.mp (by change 0<(bfs D V u 4).card; omega)
    have narrow : (bfs D V u 4).card+1 ≤ r := by omega
    by_cases flat : (L 5).card ≤ r
    · have f := ExtReturnShield.returned_suffix_floor (a := 1) (k := 2)
        free hu deg r10 le_rfl (by decide) (by omega) (by omega) early three ne narrow
        (by intro i hi ht; omega) flat
      exact f.trans (Nat.le_add_right _ _)
    · have segment : (∑ i ∈ Icc 1 (2-1), (bfs D V u (1+2+i)).card) ≤ 2*r := by
        simpa using (show (bfs D V u 4).card ≤ 2*r by omega)
      have f := ExtReturnWide.returned_wide_floor (a := 1) (k := 2)
        free hu deg r10 le_rfl (by decide) (by omega) early three narrow segment
        (by change 5 ≤ (L 5).card; omega) five
      change ¬(bfs D V u 5).card ≤ r at flat
      change r ≤ (bfs D V u 6).card+1 at f
      omega
  · have f := ExtInternalDip.fourth_paid_dip (i := 0) (j := 2)
      free hu deg r10 le_rfl (by decide) one (by simpa using two) three
    omega
  · have early : (puncture D V u 1).card ≤ 2*r := by omega
    have ne : (L 3).Nonempty := card_pos.mp (by change 0<(bfs D V u 3).card; omega)
    have narrow : (bfs D V u 3).card+1 ≤ r := by omega
    by_cases flat : (L 5).card ≤ r
    · have f := ExtReturnShield.returned_suffix_floor (a := 0) (k := 3)
        free hu deg r10 le_rfl (by decide) (by omega) (by omega) early two ne narrow
        (by
          intro i il ir
          have hi : i=2 := by omega
          subst i
          exact four) flat
      exact f.trans (Nat.le_add_right _ _)
    · have segment : (∑ i ∈ Icc 1 (3-1), (bfs D V u (0+2+i)).card) ≤ 2*r := by
        rw [show Icc 1 (3-1 : ℕ)={1,2} by decide]
        simpa using (show (bfs D V u 3).card+(bfs D V u 4).card ≤ 2*r by omega)
      have f := ExtReturnWide.returned_wide_floor (a := 0) (k := 3)
        free hu deg r10 le_rfl (by decide) (by omega) early two narrow segment
        (by change 5 ≤ (L 5).card; omega) five
      change ¬(bfs D V u 5).card ≤ r at flat
      change r ≤ (bfs D V u 6).card+1 at f
      omega
  · have f := ExtInternalDip.fourth_paid_dip (i := 1) (j := 1)
      free hu deg r10 le_rfl (by decide) one two three
    omega

/-- The positive-x low-slack family in the same measurement cannot even
have the listed second narrow layer, at any r≥10. -/
theorem slack_one_return {D : CH.Digraph} {V : Finset ℕ} {u r x : ℕ}
    (free : QFree D V (r + 1)) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (x1 : 1 ≤ x) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card = r) (three : (bfs D V u 3).card = r + 1+x)
    (four : (bfs D V u 4).card + x = r) (five : (bfs D V u 5).card = r) :
    r ≤ (bfs D V u 6).card := by
  obtain ⟨z,z5⟩ := card_pos.mp (show 0 < (bfs D V u 5).card by omega)
  obtain ⟨y,y4,_⟩ := ExtFlatTopTail.bfs_parent (i := 4) hu (by decide) z5
  have xpos : 0 < (bfs D V u 4).card := card_pos.mpr ⟨y,y4⟩
  have pc1 : (puncture D V u 1).card=r := by simpa [puncture] using one
  have pc2 := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := 1)
  rw [pc1,two] at pc2
  by_cases xone : x=1
  · subst x
    exact ExtReturnShield.returned_suffix_floor (a := 1) (k := 2) free hu deg r10 (by omega)
      (by decide) (by omega) (by omega) (by omega) three (card_pos.mp (by omega)) four.le
      (by intro i il ir; omega) five.le
  have cut : ∀ d e : ℕ, 1 ≤ e → e<d → d ≤ r → 2*d-5 ≤ r+1 →
      2*r+(d+1+x)+(d+1+x)*(d-(e+1))+x ≤ (r+1)*d → r ≤ (bfs D V u 4).card+e := by
    intro d e e1 ed dr win bill
    apply ExtInternalDip.internal_width_floor (k := 2) (d := d) (h := d+1+x)
      free hu deg (by omega) (by change (bfs D V u 3).card ≤ 2*(r+1); omega)
      (by omega) (by change d+1+x ≤ (bfs D V u 3).card; omega)
      (by change (bfs D V u 3).card+d ≤ r+(d+1+x); omega) e1 ed (by omega) win
    change (puncture D V u 2).card+(d+1+x)+(d+1+x)*(d-(e+1))+((bfs D V u 3).card-(r+1)) ≤ (r+1)*d
    rw [pc2,three,show r+1+x-(r+1)=x by omega]
    omega
  by_cases xtwo : x=2
  · have f := cut 4 1 (by decide) (by decide) (by omega) (by omega) (by subst x; omega)
    omega
  by_cases xthree : x=3
  · have f := cut 3 2 (by decide) (by decide) (by omega) (by omega) (by subst x; omega)
    omega
  · have f := cut 4 3 (by decide) (by decide) (by omega) (by omega) (by omega)
    omega

#print axioms diagonal_sixth_floor
#print axioms slack_one_return
end LeanCH.BR.ExtMeasuredExcursions
