import checkpoints.laws_external_20261130.results.ext_l1_height_frontier
import checkpoints.laws_external_20261130.results.ext_l1_height_four_raised
import checkpoints.laws_external_20261130.results.ext_l1_exact_packets

namespace LeanCH.BR.ExtL1HeightFour
open Finset BRq2 BRq3 ClaudeLawS6 ExtL1Cycle ExtL1Geometry ExtL1Cases

/-- A flat starting shell followed by four strictly wide shells needs
just one unit beyond the total window excess. Earlier widths are free. -/
theorem window_four {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B : ℕ}
    (H : Window D V L q r B (B + 4)) (r11 : 11 ≤ r) (b1 : 1 ≤ B) (flat : (L B).card = r)
    (wide : ∀ i : ℕ, B < i → i ≤ B+4 → r < (L i).card)
    (budget : (∑ i ∈ Icc B (B+4),(L i).card)+1 ≤ q+4*r) :
    ∃ x ∈ Yc D V L (B+3), outN D V x ⊆ L (B+4) \ Tl D V L (B+4) := by
  classical
  have slack : r+5 ≤ q := by
    have one := wide (B+1) (by omega) (by omega)
    have two := wide (B+2) (by omega) (by omega)
    have three := wide (B+3) (by omega) (by omega)
    have four := wide (B+4) (by omega) (by omega)
    have price := budget
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega)] at price
    simp only [Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd] at price
    omega
  by_contra fail
  obtain ⟨g,b,F,C,gq,per,arc,pts,_,_,bl,bh,below,cross,sum⟩ :=
    window_cycle_general H (by omega) (by omega) b1 (by omega) (by simpa using fail)
  let c : Circuit D V C q g F := ⟨H.free,gq,per,arc,pts⟩
  have space : g+(∑ i ∈ Icc B (B+4), (L i \ C).card)+1 ≤ q+4*r := by omega
  by_cases high : B<b
  · have low (i : ℕ) (ib : i<b) : L i \ C=L i := sdiff_eq_left.mpr (below i ib).symm
    have rank := ExtL1HeightFrontier.raised_limit (O := fun i => (L i \ C).card)
      high bh (by omega : 1 ≤ r) (by rw [low B high,flat]) (by
        intro i bi ib
        rw [low i ib]
        exact wide i bi (by omega)) cross (by simpa using space)
    have eq : b=B+1 := by simp only [Nat.add_sub_cancel_left] at rank; omega
    subst b
    exact ExtL1FourRaised.raised_impossible c H r11 slack flat (below B (by omega)) cross space
  have base : b=B := by omega
  subst b
  let O := fun i => L i \ C
  let X := O B ∪ O (B+1)
  let Y := O (B+2)
  let Z := O (B+3)
  let N := O (B+4)
  let S := L B ∩ C
  have xsmall := card_union_le (O B) (O (B+1))
  change X.card ≤ (O B).card+(O (B+1)).card at xsmall
  have xbig := card_le_card (show O (B+1) ⊆ X from subset_union_right)
  have a1 : r ≤ (O (B+1)).card+1 := cross (B+1) (by omega) (by omega)
  have a2 : r ≤ Y.card+1 := cross (B+2) (by omega) (by omega)
  have a3 : r ≤ Z.card+1 := cross (B+3) (by omega) (by omega)
  have a4 : r ≤ N.card+1 := cross (B+4) (by omega) (by omega)
  have total : g+(O B).card+(O (B+1)).card+Y.card+Z.card+N.card+1 ≤ q+4*r := by
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega)] at space
    simp only [Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd] at space
    change g+(L B \ C).card+(L (B+1) \ C).card+(L (B+2) \ C).card+(L (B+3) \ C).card+
      (L (B+4) \ C).card+1 ≤ q+4*r
    omega
  have ylarge : r ≤ Y.card := by
    by_contra! small
    apply ExtL1TwoSourceHoles.bottom_small_third (h := 4) c (ExtL1HeightThree.base_rows H (by omega))
      (by decide) (by omega) slack a1 small
    change g+(O B).card+(O (B+1)).card+2 ≤ q+4+r
    omega
  have xv : X ⊆ V := union_subset (sdiff_subset.trans (H.sub _)) (sdiff_subset.trans (H.sub _))
  have yv : Y ⊆ V := sdiff_subset.trans (H.sub _)
  have zv : Z ⊆ V := sdiff_subset.trans (H.sub _)
  have cut := card_inter_add_card_sdiff (L B) C
  change S.card+(O B).card=(L B).card at cut
  have widen (i hi : ℕ) (x : ℕ) (xm : x ∈ L i) (bi : B ≤ i) (ip : i ≤ B+4) (le : i+1 ≤ hi)
      (y : ℕ) (yo : y ∈ outN D V x) (yc : y ∉ C) : ∃ j, B ≤ j ∧ j ≤ hi ∧ y ∈ O j := by
    obtain ⟨j,j1,j2,yj⟩ := H.step i bi ip x xm y yo
    exact ⟨j,j1,j2.trans le,mem_sdiff.mpr ⟨yj,yc⟩⟩
  have loc2 (j y : ℕ) (lo : B ≤ j) (hi : j ≤ B+2) (ym : y ∈ O j) : y ∈ X ∪ Y := by
    rcases (show j=B ∨ j=B+1 ∨ j=B+2 by omega) with eq | eq | eq
    · subst j; exact mem_union_left _ (mem_union_left _ ym)
    · subst j; exact mem_union_left _ (mem_union_right _ ym)
    · subst j; exact mem_union_right _ ym
  have loc3 (j y : ℕ) (lo : B ≤ j) (hi : j ≤ B+3) (ym : y ∈ O j) : y ∈ (X ∪ Y) ∪ Z := by
    by_cases prev : j ≤ B+2
    · exact mem_union_left _ (loc2 j y lo prev ym)
    rw [show j=B+3 by omega] at ym
    exact mem_union_right _ ym
  have highX (x : ℕ) (xx : x ∈ X) : r ≤ (outN D V x).card ∧ outN D V x ⊆ (X ∪ Y) ∪ C := by
    obtain ⟨i,bi,iu,xm⟩ : ∃ i, B ≤ i ∧ i ≤ B+1 ∧ x ∈ L i := by
      rcases mem_union.mp xx with x0 | x1
      · exact ⟨B,le_rfl,by omega,(mem_sdiff.mp x0).1⟩
      exact ⟨B+1,by omega,le_rfl,(mem_sdiff.mp x1).1⟩
    refine ⟨H.quota i bi (by omega) x xm,?_⟩
    intro y yo
    by_cases yc : y ∈ C
    · exact mem_union_right _ yc
    obtain ⟨j,l,u,ym⟩ := widen i (B+2) x xm bi (by omega) (by omega) y yo yc
    exact mem_union_left _ (loc2 j y l u ym)
  have highY (x : ℕ) (xy : x ∈ Y) : r ≤ (outN D V x).card ∧ outN D V x ⊆ ((X ∪ Y) ∪ Z) ∪ C := by
    have xm := (mem_sdiff.mp xy).1
    refine ⟨H.quota (B+2) (by omega) (by omega) x xm,?_⟩
    intro y yo
    by_cases yc : y ∈ C
    · exact mem_union_right _ yc
    obtain ⟨j,l,u,ym⟩ := widen (B+2) (B+3) x xm (by omega) (by omega) (by omega) y yo yc
    exact mem_union_left _ (loc3 j y l u ym)
  have cost (a : ℕ) (am : a ∈ S) : (X \ outN D X a).card+(r) ≤ X.card+(g-q) := by
    obtain ⟨i,ig,rfl⟩ := c.rep (mem_inter.mp am).2
    have row := (ExtL1HeightThree.base_rows H (by omega)).a _ (mem_inter.mp am).1
    have caps := c.out_cap ig (by omega : 0+1 ≤ q) (.refl _)
    have inc : outN D V (F i) ⊆ X ∪ C := by
      intro y yo
      by_cases yc : y ∈ C
      · exact mem_union_right _ yc
      rcases mem_union.mp (row.2 yo) with ym | ym
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ym,yc⟩))
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ym,yc⟩))
    have bill := pay_off row.1 inc
    have parts := card_sdiff_add_card_eq_card (show outN D X (F i) ⊆ X from fun _ yo => (mem_outN.mp yo).1)
    omega
  by_cases zl : Z.card<r
  · apply ExtL1SpillBank.mixed_spill (m := 1) (n := 1) (u := 7) c xv yv
      (show S ⊆ C from inter_subset_right) (by omega) (by omega) (by omega) (by omega) (by omega) zl
      (by omega) (fun a am => by have := cost a am; omega) highX highY (by decide) (by omega) (by omega) (by omega)
  have highZ (x : ℕ) (xz : x ∈ Z) :
      r ≤ (outN D V x).card ∧ outN D V x ⊆ (((X ∪ Y) ∪ Z) ∪ N) ∪ C := by
    have xm := (mem_sdiff.mp xz).1
    refine ⟨H.quota (B+3) (by omega) (by omega) x xm,?_⟩
    intro y yo
    by_cases yc : y ∈ C
    · exact mem_union_right _ yc
    obtain ⟨j,l,u,ym⟩ := widen (B+3) (B+4) x xm (by omega) (by omega) (by omega) y yo yc
    by_cases prev : j ≤ B+3
    · exact mem_union_left _ (mem_union_left _ (loc3 j y l prev ym))
    rw [show j=B+4 by omega] at ym
    exact mem_union_left _ (mem_union_right _ ym)
  apply ExtL1ExactPackets.two_full c (show S ⊆ C from inter_subset_right)
    (by omega) (by omega) (by omega) (by omega) xv yv zv (card_pos.mp (by omega)) (by omega)
    (by omega) (by omega) (by omega) ?_ highX highY highZ
  intro a am x xm
  have amount := cost a am
  have zero : X \ outN D X a=∅ := card_eq_zero.mp (by omega)
  exact (mem_outN.mp (sdiff_eq_empty_iff_subset.mp zero xm)).2

#print axioms window_four
end LeanCH.BR.ExtL1HeightFour
