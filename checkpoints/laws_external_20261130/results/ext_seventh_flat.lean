import checkpoints.laws_external_20261130.results.ext_one_rise_gap_core

namespace LeanCH.BR.ExtSeventhFlat
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6 ExtTailVector
open ShapeClimbDead ShapeClimbX

/-- A certified completion degree measures the size of the surviving closed core. -/
theorem core_from_degree {D : CH.Digraph} {V : Finset ℕ} {u q r a b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (admissible : b ∈ certifiedDegrees q r) (b1 : 1 ≤ b) (br : b ≤ r) (rq : r ≤ q) (aq : a + 3 ≤ q) (wide : r ≤ (bfs D V u (a + 2)).card)
    (bill : (puncture D V u (a + 1)).card + ((bfs D V u (a + 2)).card + b - r) * b ≤ q * b) :
    r+1-b ≤ (Yc D V (bfs D V u) (a+2)).card := by
  classical
  let L := bfs D V u
  let B := L (a+1)
  let W := L (a+2)
  let h := W.card+b-r
  let T := Tl D V L (a+2)
  change r ≤ W.card at wide
  change (puncture D V u (a+1)).card+h*b ≤ q*b at bill
  have order := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := a)
  have pair : (h,b) ∈ (((Icc 1 W.card) ×ˢ (certifiedDegrees q r)).filter fun p =>
      1 ≤ r+p.1-W.card ∧ (puncture D V u a).card+B.card*(1+(p.2-(r+p.1-W.card)))+p.1*p.2 ≤ q*p.2) := by
    change (puncture D V u (a+1)).card=(puncture D V u a).card+B.card at order
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [h]; omega,by dsimp [h]; omega⟩,?_⟩,?_⟩
    · exact admissible
    · simp only
      rw [show r+h-W.card=b by dsimp [h]; omega]
      refine ⟨b1,?_⟩
      simp only [Nat.sub_self,Nat.add_zero,Nat.mul_one]
      omega
  have cap := certified_closure_cap (k := a) free hu aq rq deg
  change T.card ≤ closureCap q r (puncture D V u a).card B.card W.card (certifiedDegrees q r) at cap
  have bound : T.card ≤ h-1 := cap.trans (Finset.min'_le _ _ (mem_insert_of_mem
    (mem_image.mpr ⟨(h,b),pair,rfl⟩)))
  have parts : (Yc D V L (a+2)).card+T.card=W.card := card_sdiff_add_card_eq_card Tl_sub
  change r+1-b ≤ (Yc D V L (a+2)).card
  dsimp [h] at bound
  omega

/-- Two separated shells can each lose up to r−d vertices. First-shell rows
cannot send an arc as far as the second deletion, and later rows cannot
send an arc back to the first deletion. -/
theorem separated_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k d b p s h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (a1 : 1 ≤ a) (ak : a + 3 ≤ k) (kq : k + 2 ≤ q)
    (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card ≤ r)
    (admissible : b ∈ certifiedDegrees q r) (b1 : 1 ≤ b) (br : b ≤ r)
    (wide : (bfs D V u (a + 2)).card = r) (after : (bfs D V u (a + 3)).card ≤ r)
    (firstBill : (puncture D V u (a + 1)).card + b * b ≤ q * b)
    (sRoom : s ≤ r + 1-b) (pRoom : p + d ≤ r) (sLoss : s + d ≤ r)
    (pTime : p + k ≤ q) (sTime : s + (k - (a + 2)) + 1 ≤ q)
    (d1 : 1 ≤ d) (h1 : 1 ≤ h) (top : (bfs D V u (k + 1)).card ≤ q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (p + s) + h + h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let L := bfs D V u
  let C := Yc D V L (a+2)
  have cw : C ⊆ L (a+2) := sdiff_subset
  have cap := core_from_degree (a := a) free hu deg admissible b1 br rq (by omega) wide.ge (by
    simpa only [wide,Nat.add_sub_cancel_left] using firstBill)
  have ac : C.card ≤ q := (card_le_card cw).trans (wide.le.trans rq)
  obtain ⟨G,gc,gs,gblind⟩ := ExtFirstShellDiscount.protected_in_core free hu deg cw
    (free.mono_set (cw.trans (bfs_sub hu _))) (by omega) ac (sRoom.trans cap)
    (fun _ xc => Yc_closed xc) after
  obtain ⟨P,pa,pc,pblind⟩ := ExtFirstShellDiscount.protected_first_vertices free hu deg rq
    (by omega) one two (by omega : p ≤ r)
  have gm := gc.trans cw
  have pd : Disjoint P G := (bfs_disj (D := D) (V := V) (u := u) 1 (a+2) (by omega)).mono pa gm
  have loc {i x : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (xv : x ∈ L i) : x ∈ puncture D V u k :=
    mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨i1,ik⟩,xv⟩
  apply ExtOneRiseGap.retained_row_floor (H := P∪G) free hu deg kq _ d1 h1
    (union_subset (fun x hx => loc (by decide : 1 ≤ 1) (by omega) (pa hx))
                  (fun x hx => loc (by omega) (by omega) (gm hx)))
    (by rw [card_union_of_disjoint pd,pc,gs]) _ top keep fit ch bill
  · intro j j1 jk v vj _
    by_cases first : j=1
    · subst j
      have within : outN D (P∪G) v ⊆ P := by
        intro x hx
        obtain ⟨xm,arc⟩ := mem_outN.mp hx
        rcases mem_union.mp xm with xp | xg
        · exact xp
        have xv := bfs_sub hu _ (gm xg)
        obtain ⟨i,le,xi⟩ := bfs_step free hu 1 le_rfl (by omega) v vj x (mem_outN.mpr ⟨xv,arc⟩)
        exact (disjoint_left.mp (bfs_disj i (a+2) (by omega)) xi (gm xg)).elim
      have := card_le_card within
      omega
    · have within : outN D (P∪G) v ⊆ G := by
        intro x hx
        obtain ⟨xm,arc⟩ := mem_outN.mp hx
        exact (mem_union.mp xm).resolve_left (fun xp => pblind j (by omega) (by omega) v vj x xp arc)
      have := card_le_card within
      omega
  · intro j jk hi v hv x hx
    rcases mem_union.mp hx with xp | xg
    · exact pblind j (by omega) (by omega) v hv x xp
    · exact gblind j (by omega) (by omega) v hv x xg

#print axioms core_from_degree
#print axioms separated_floor
end LeanCH.BR.ExtSeventhFlat
