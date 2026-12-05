import checkpoints.laws_external_20261130.results.ext_seventh_wide

namespace LeanCH.BR.ExtSeventhFirst
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6

/-- Two adjacent flat layers provide disjoint sets of short approaches to a
prescribed third-layer target. Every first row has too many heads to miss both. -/
theorem first_to_third {D : CH.Digraph} {V : Finset ℕ} {u q r p s : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card = r) (three : (bfs D V u 3).card ≤ r)
    (ps : r < p + s) (pr : p ≤ r) (sr : s ≤ r - 3)
    {x z : ℕ} (xa : x ∈ bfs D V u 1) (zn : z ∈ bfs D V u 3) :
    ∃ l ≤ max (p+2) (s+1), Walk D V x z l := by
  classical
  let L := bfs D V u
  let A := L 1
  let W := L 2
  let C := Yc D V L 2
  have av : A ⊆ V := bfs_sub hu 1
  have wv : W ⊆ V := bfs_sub hu 2
  have cw : C ⊆ W := sdiff_subset
  have ac : A.card=r := one
  have wc : W.card=r := two
  have early : (puncture D V u 1).card=r := by simpa [puncture] using one
  have enough : r-3 ≤ C.card := ExtOneRiseCore.core_four (a := 0) free hu deg (by omega) rq
    (by omega) two.ge (by change (puncture D V u 1).card+((bfs D V u 2).card+4-r)*4 ≤ q*4; rw [early,two]; omega)
  have firstRows (v : ℕ) (vm : v ∈ A) : outN D V v ⊆ A∪W := by
    intro t ht
    obtain ⟨j,le,hj⟩ := bfs_step free hu 1 le_rfl (by omega) v vm t ht
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at hj
      subst t
      exact (free u 2 (by decide) (by omega) ((bfs_depth 1 v vm).snoc hu (mem_outN.mp ht).2)).elim
    · exact mem_union_left _ hj
    · exact mem_union_right _ hj
  obtain ⟨y,yw,yz⟩ := ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) zn
  obtain ⟨v,va,vy⟩ := ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 1) yw
  obtain ⟨P,pa,hp,shortP⟩ := ExtSeventhWide.target_growth free deg av wv (Subset.rfl : A ⊆ A)
    (by omega) wc.le firstRows yw ⟨v,va,vy⟩ (pr.trans ac.ge)
  obtain ⟨S,sc,hs,shortS⟩ := ExtSeventhWide.target_growth free deg wv (bfs_sub hu 3) cw
    (by omega) three (fun _ vc => Yc_closed vc) zn ⟨y,yw,yz⟩ (sr.trans enough)
  have sw := sc.trans cw
  have hit : ∃ t ∈ outN D V x, t ∈ P ∨ t ∈ S := by
    by_contra! misses
    have within : outN D V x ⊆ (A \ P)∪(W \ S) := by
      intro t ht
      rcases mem_union.mp (firstRows x xa ht) with ha | hw
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,(misses t ht).1⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,(misses t ht).2⟩)
    have lim := (deg x (av xa)).trans ((card_le_card within).trans (card_union_le _ _))
    have := card_sdiff_add_card_eq_card pa
    have := card_sdiff_add_card_eq_card sw
    omega
  obtain ⟨t,ht,hp'|hs'⟩ := hit
  · obtain ⟨l,lo,path⟩ := shortP t hp'
    exact ⟨l+1+1,by omega,.step (mem_outN.mp ht).1 (mem_outN.mp ht).2
      (path.snoc (bfs_sub hu 3 zn) yz)⟩
  · obtain ⟨l,lo,path⟩ := shortS t hs'
    exact ⟨l+1,by omega,.step (mem_outN.mp ht).1 (mem_outN.mp ht).2 path⟩

/-- On a sufficiently shallow prefix the entire first shell can be removed.
Only rows of the second shell can lose a head, and each loses at most one. -/
theorem full_first_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k p s d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card = r) (three : (bfs D V u 3).card ≤ r)
    (ps : r < p + s) (pr : p ≤ r) (sr : s ≤ r - 3)
    (k3 : 3 ≤ k) (kq : k + 2 ≤ q) (room : max (p + 2) (s + 1) + (k + 1 - 3) + 1 ≤ q)
    (dr : d + 1 ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (top : (bfs D V u (k + 1)).card ≤ q) (keep : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - r + h+h*(d - (e + 1)) ≤ q * d) :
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
    obtain ⟨l,lo,path⟩ := first_to_third free hu deg r6 rq one two three ps pr sr xa hz
    exact free x _ (by omega) (by omega) ((path.append tail).snoc (bfs_sub hu 1 xa) arc)
  obtain ⟨P,pa,pc,blind⟩ := ExtFirstShellDiscount.protected_first_vertices (p := r-1) free hu deg rq
    (by omega) one two.le (by omega)
  apply ExtOneRiseGap.retained_row_floor (H := A) free hu deg kq _ d1 h1
    (fun x hx => mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,hx⟩) ac _ top keep fit ch bill
  · intro j j1 jk v hv outside
    rcases (show j=1 ∨ j=2 ∨ 3 ≤ j by omega) with rfl | rfl | j3
    · exact (outside hv).elim
    · have sub : outN D A v ⊆ A \ P := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_outN.mp hx).1,fun xp =>
          blind 2 (by decide) (by omega) v hv x xp (mem_outN.mp hx).2⟩
      have lim := card_le_card sub
      change P ⊆ A at pa
      have := card_sdiff_add_card_eq_card pa
      omega
    · have zero : outN D A v = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
        late j3 (by omega) hv x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
      rw [zero,card_empty]
      omega
  · intro j low hi v hv
    exact late (by omega) hi hv

#print axioms first_to_third
#print axioms full_first_floor
end LeanCH.BR.ExtSeventhFirst
