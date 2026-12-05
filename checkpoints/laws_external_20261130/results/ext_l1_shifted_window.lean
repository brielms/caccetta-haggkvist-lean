import checkpoints.laws_external_20261130.results.ext_l1_height_frontier

namespace LeanCH.BR.ExtL1ShiftedWindow
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtL1Cycle ExtL1Geometry ExtL1Cases ExtL1TwoSourceHoles

/-- A short walk from a cycle position into an acyclic earlier shell
requires two disjoint internal neighbour sets. The off-cycle part of
the following layer is charged on both rows. -/
theorem short_entry_price {D : CH.Digraph} {V C A B : Finset ℕ} {q g r i l a : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (av : A ⊆ V) (aq : A.card ≤ q)
    (rows : ∀ x ∈ A, r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B)
    (ig : i < g) (time : l + 2 ≤ q) (am : a ∈ A) (walk : Walk D V (F i) a l) :
    2*r ≤ A.card+2*((B \ C).card+(g-q)+l) := by
  classical
  have pay (x : ℕ) (xm : x ∈ A) :
      r ≤ (outN D A x).card+(B \ C).card+(outN D V x ∩ C).card := by
    have cover : outN D V x ⊆ (outN D A x ∪ (B \ C)) ∪ (outN D V x ∩ C) := by
      intro y yo
      rcases mem_union.mp ((rows x xm).2 yo) with ya | yb
      · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨ya,(mem_outN.mp yo).2⟩))
      by_cases yc : y ∈ C
      · exact mem_union_right _ (mem_inter.mpr ⟨yo,yc⟩)
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨yb,yc⟩))
    have lim := (card_le_card cover).trans (card_union_le _ _)
    have inner := card_union_le (outN D A x) (B \ C)
    have deg := (rows x xm).1
    omega
  let U := outN D A a
  have ua : U ⊆ A := fun _ y => (mem_outN.mp y).1
  have lower := pay a am
  have acap := c.out_cap ig (by omega) walk
  by_cases empty : U=∅
  · have zero : (outN D A a).card=0 := by change U.card=0; simp [empty]
    omega
  obtain ⟨z,zm,sink⟩ := exists_sink (c.free.mono_set (ua.trans av)) (nonempty_iff_ne_empty.mpr empty)
    ((card_le_card ua).trans aq)
  have za := ua zm
  have az := (mem_outN.mp zm).2
  have zcap := c.out_cap ig (by omega : (l+1)+1 ≤ q) (walk.snoc (av za) az)
  have zlow := pay z za
  have dj : Disjoint U (outN D A z) := disjoint_left.mpr (fun x xu xo => sink x xu (mem_outN.mp xo).2)
  have sub : U ∪ outN D A z ⊆ A.erase a := by
    intro x xm
    rcases mem_union.mp xm with xu | xo
    · refine mem_erase.mpr ⟨?_,ua xu⟩
      rintro rfl
      exact c.free x 1 (by decide) (by omega) (.step (av am) (mem_outN.mp xu).2 (.refl _))
    refine mem_erase.mpr ⟨?_,(mem_outN.mp xo).1⟩
    rintro rfl
    exact c.free x 2 (by decide) (by omega) (.step (av za) az (.step (av am) (mem_outN.mp xo).2 (.refl _)))
  have limited := card_le_card sub
  rw [card_union_of_disjoint dj,card_erase_of_mem am] at limited
  change (outN D A a).card+(outN D A z).card ≤ A.card-1 at limited
  have pos := card_pos.mpr (show A.Nonempty from ⟨a,am⟩)
  omega

/-- When the minimum is one level above a flat base, a short path from
the cycle cannot spend its tiny off-cycle allowance by dropping below
that minimum. The next-but-one layer must carry a full off-cycle row. -/
theorem raised_small_fourth {D : CH.Digraph} {V C A B E T : Finset ℕ} {q g r h : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (rows : Rows D V A B E T r)
    (height : 3 ≤ h) (scale : 4 * h ≤ r + 5) (slack : r + h + 1 ≤ q) (flat : A.card = r)
    (en : r ≤ (E \ C).card + 1) (last : (T \ C).card < r)
    (reserve : g + (B \ C).card + (E \ C).card + 3 ≤ q + h + r) : False := by
  classical
  let X := (B \ C) ∪ (E \ C)
  let S := B ∩ C
  let m := X.card+(g-q)-r
  have xa : X.card ≤ (B \ C).card+(E \ C).card := card_union_le _ _
  have xb : (E \ C).card ≤ X.card := card_le_card (show E \ C ⊆ X from subset_union_right)
  have cut := card_inter_add_card_sdiff B C
  have base := rows.bl
  have gq := c.long
  have noA {i l a : ℕ} (ig : i<g) (lm : l ≤ m+2) (aa : a ∈ A) (go : Walk D V (F i) a l) : False := by
    have stop := short_entry_price c rows.av (by omega) rows.a ig (by dsimp [m] at lm; omega) aa go
    dsimp [m] at lm
    omega
  have holes (z : ℕ) (zm : z ∈ S) : (X \ outN D X z).card ≤ m := by
    obtain ⟨i,ig,rfl⟩ := c.rep (mem_inter.mp zm).2
    have row := rows.b _ (mem_inter.mp zm).1
    have cover : outN D V (F i) ⊆ X ∪ C := by
      intro y yo
      by_cases yc : y ∈ C
      · exact mem_union_right _ yc
      rcases mem_union.mp (row.2 yo) with ab | ye
      · rcases mem_union.mp ab with ya | yb
        · exact (noA ig (by omega) ya (.step (rows.av ya) (mem_outN.mp yo).2 (.refl _))).elim
        exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨yb,yc⟩))
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ye,yc⟩))
    have deg := pay_off row.1 cover
    have q1 := c.out_cap ig (by omega : 0+1 ≤ q) (.refl _)
    have p := card_sdiff_add_card_eq_card (show outN D X (F i) ⊆ X from fun _ yo => (mem_outN.mp yo).1)
    dsimp [m]; omega
  obtain ⟨z,zx,dead,blind,i,ig,l,lt,walk⟩ := two_source_sink c (S := S) (X := X) inter_subset_right
    (union_subset (sdiff_subset.trans rows.bv) (sdiff_subset.trans rows.ev)) (by omega)
    (by dsimp [m]; omega) holes (by change g-q+m+1 < (B ∩ C).card; dsimp [m]; omega)
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  have law : r ≤ (outN D V z).card ∧ outN D V z ⊆ (A ∪ B ∪ E) ∪ T := by
    rcases mem_union.mp zx with zb | ze
    · have b := rows.b z (mem_sdiff.mp zb).1
      exact ⟨b.1,b.2.trans subset_union_left⟩
    exact rows.e z (mem_sdiff.mp ze).1
  have small : outN D V z ⊆ T \ C := by
    intro y yo
    have yz : y ∉ C := fun yc => blind y yc (mem_outN.mp yo).2
    rcases mem_union.mp (law.2 yo) with abE | yt
    · rcases mem_union.mp abE with ab | ye
      · rcases mem_union.mp ab with ya | yb
        · exact (noA ig (by omega) ya (walk.snoc (rows.av ya) (mem_outN.mp yo).2)).elim
        exact (dead y (mem_union_left _ (mem_sdiff.mpr ⟨yb,yz⟩)) (mem_outN.mp yo).2).elim
      exact (dead y (mem_union_right _ (mem_sdiff.mpr ⟨ye,yz⟩)) (mem_outN.mp yo).2).elim
    exact mem_sdiff.mpr ⟨yt,yz⟩
  exact (Nat.not_le_of_gt last) (law.1.trans (card_le_card small))

#print axioms short_entry_price
#print axioms raised_small_fourth
end LeanCH.BR.ExtL1ShiftedWindow
