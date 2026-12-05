import checkpoints.laws_external_20261130.results.ext_seventh_first

import checkpoints.laws_external_20261130.results.ext_row_wide_discount

namespace LeanCH.BR.ExtFirstTwoDiscount
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6

/-- With two initially flat shells, the first can be deleted in full and
the second can also contribute protected vertices. A remaining second-shell
row has at most one head in the first deletion. -/
theorem full_and_second_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k p s d h e m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card = r) (three : (bfs D V u 3).card ≤ r)
    (ps : r < p + s) (pr : p ≤ r) (sr : s ≤ r - 3)
    (k3 : 3 ≤ k) (kq : k + 2 ≤ q) (room : max (p + 2) (s + 1) + (k + 1 - 3) + 1 ≤ q)
    (mc : m ≤ r - 3) (mt : m + (k - 2) + 1 ≤ q) (dr : d + m + 1 ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (top : (bfs D V u (k + 1)).card ≤ 2 * q)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (keep : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (r + m) + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let L := bfs D V u
  let A := L 1
  have ac : A.card=r := one
  have ancestor (j : ℕ) (hj : 3 ≤ j) : ∀ v ∈ L j, ∃ z ∈ L 3, Walk D V z v (j-3) := by
    induction j, hj using Nat.le_induction with
    | base => exact fun v hv => ⟨v,hv,.refl _⟩
    | succ i hi ih =>
      intro v hv
      obtain ⟨w,hw,edge⟩ := ExtFlatTopTail.bfs_parent hu (by omega) hv
      obtain ⟨z,hm,path⟩ := ih w hw
      exact ⟨z,hm,by simpa only [show i+1-3=(i-3)+1 by omega] using path.snoc (bfs_sub hu _ hv) edge⟩
  have late {j v} (j3 : 3 ≤ j) (upper : j ≤ k+1) (vj : v ∈ L j) : ∀ x ∈ A, D v x ≠ true := by
    intro x xa arc
    obtain ⟨z,hz,tail⟩ := ancestor j j3 v vj
    obtain ⟨l,lo,path⟩ := ExtSeventhFirst.first_to_third free hu deg r6 rq one two three ps pr sr xa hz
    exact free x _ (by omega) (by omega) ((path.append tail).snoc (bfs_sub hu 1 xa) arc)
  obtain ⟨P,pa,pc,blind⟩ := ExtFirstShellDiscount.protected_first_vertices (p := r-1) free hu deg rq
    (by omega) one two.le (by omega)
  let C := Yc D V L 2
  have cw : C ⊆ L 2 := sdiff_subset
  have cardW : (L 2).card=r := two
  have early : (puncture D V u 1).card=r := by simpa [puncture] using one
  have cap : r-3 ≤ C.card := ExtOneRiseCore.core_four (a := 0) free hu deg (by omega) rq (by omega)
    two.ge (by change (puncture D V u 1).card+((bfs D V u 2).card+4-r)*4 ≤ q*4; rw [early,two]; omega)
  obtain ⟨G,gc,gm,gb⟩ := ExtFirstShellDiscount.protected_in_core free hu deg cw
    (free.mono_set (cw.trans (bfs_sub hu 2))) (by omega) ((card_le_card cw).trans (cardW.le.trans rq))
    (mc.trans cap) (fun _ yc => Yc_closed yc) three
  have gw := gc.trans cw
  have dis : Disjoint A G := (bfs_disj (D := D) (V := V) (u := u) 1 2 (by decide)).mono_right gw
  have later {j v} (j3 : 3 ≤ j) (jk : j ≤ k+1) (vj : v ∈ L j) : ∀ x ∈ A∪G, D v x ≠ true := by
    intro x hx
    rcases mem_union.mp hx with xa | xg
    · exact late j3 jk vj x xa
    · exact gb j (by omega) (by omega) v vj x xg
  apply ExtRowWideDiscount.row_floor (H := A∪G) free hu deg kq _ d1 h1 allow _
    (by rw [card_union_of_disjoint dis,ac,gm]) (fun j lo hi v vj => later (by omega) hi vj)
    top keep fit ch bill
  · intro j j1 jk v hv outside
    rcases (show j=1 ∨ j=2 ∨ 3 ≤ j by omega) with rfl | rfl | j3
    · exact (outside (mem_union_left _ hv)).elim
    · have sub : outN D (A∪G) v ⊆ (A \ P)∪G := by
        intro x hx
        obtain ⟨xm,arc⟩ := mem_outN.mp hx
        rcases mem_union.mp xm with xa | xg
        · exact mem_union_left _ (mem_sdiff.mpr ⟨xa,fun xp => blind 2 (by decide) (by omega) v hv x xp arc⟩)
        · exact mem_union_right _ xg
      have le := (card_le_card sub).trans (card_union_le _ _)
      change P ⊆ A at pa
      have := card_sdiff_add_card_eq_card pa
      omega
    · have zero : outN D (A∪G) v=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
        later j3 (by omega) hv x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
      rw [zero,card_empty]
      omega
  · intro x hx
    rcases mem_union.mp hx with xa | xg
    · exact mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,xa⟩
    · exact mem_biUnion.mpr ⟨2,mem_Icc.mpr ⟨by decide,by omega⟩,gw xg⟩

#print axioms full_and_second_floor
end LeanCH.BR.ExtFirstTwoDiscount
