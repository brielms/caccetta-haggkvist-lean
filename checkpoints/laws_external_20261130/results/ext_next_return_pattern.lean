import checkpoints.laws_external_20261130.results.ext_next_return

namespace LeanCH.BR.ExtNextReturnPattern
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6
open ShapeClimbDead ShapeClimbX ExtNextReturn

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def saving (q r k d : ℕ) (w : ℕ → ℕ) :=
  if w 1=r ∧ w 2 ≤ r then min (r-d) (q-k) else 0

private theorem select_shield {D : CH.Digraph} {V : Finset ℕ} {u q r k d : ℕ} (w : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (k2 : 2 ≤ k) (kq : k + 2 ≤ q) (dr : d ≤ r)
    (c1 : (bfs D V u 1).card = w 1) (c2 : (bfs D V u 2).card = w 2) :
    ∃ H ⊆ puncture D V u k, H.card=saving q r k d w ∧ saving q r k d w+d ≤ r ∧
      ∀ j, k ≤ j → j ≤ k+1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true := by
  by_cases case1 : w 1=r ∧ w 2 ≤ r
  · let p := min (r-d) (q-k)
    have rate : saving q r k d w=p := ite_eq_left case1
    obtain ⟨H,ha,hc,blind⟩ := ExtFirstShellDiscount.protected_first_vertices free hu deg rq
      (by omega) (c1.trans case1.1) (c2.le.trans case1.2) (show p ≤ r by dsimp [p]; omega)
    rw [rate]
    exact ⟨H,fun x hx => mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,ha hx⟩,hc,
      by dsimp [p]; omega,fun j jk js v hv => blind j (by omega) (by dsimp [p]; omega) v hv⟩
  · rw [show saving q r k d w=0 from ite_eq_right case1]
    exact ⟨∅,empty_subset _,card_empty,by omega,fun _ _ _ _ _ x hx => (notMem_empty x hx).elim⟩

private def Cheap (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  ∃ k ∈ Ico 2 ws.length, k+2 ≤ q ∧ w (k+1) ≤ 2*q ∧ w (k+2)+2 ≤ r ∧
    ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
      let h := max 1 (w (k+1)+d-r)
      let e := r-1-w (k+2)
      h ≤ w (k+1) ∧ (∑ i ∈ Icc 1 k, w i)-saving q r k d w+h+h*(d-(e+1))+(w (k+1)-q) ≤ q*d

private def Restart (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  3 ≤ r ∧ ∃ a ∈ range ws.length, 1 ≤ a ∧ a+3 ≤ r ∧ w (a+2)=q+1 ∧ 1 ≤ w (a+3) ∧ w (a+3)<r ∧
    (∀ i ∈ Icc 1 (a+1), w i=r) ∧
    ∃ k ∈ Icc 2 ws.length, k+1 ≤ r ∧ a+2+k+2 ≤ q ∧ a+2+k ≤ ws.length ∧
      w (a+2+k) ≤ r ∧ w (a+2+k+1)<r ∧ (∀ i ∈ Ico 2 k, w (a+2+i)=r) ∧
      ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
        let h := max 1 (w (a+2)+d-r)
        h ≤ w (a+2) ∧ (∑ i ∈ Icc 1 (a+1), w i)-saving q r (a+1) d w+h*d ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Cheap q r ws last) := by
  unfold Cheap; infer_instance
private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Restart q r ws last) := by
  unfold Restart; infer_instance

def nextPat (q r : ℕ) (ws : List ℕ) (last : ℕ) :=
  decide (r ≤ q ∧ (Cheap q r ws last ∨ Restart q r ws last))

theorem nextPat_sound (q r : ℕ) : SoundX q r (nextPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,which⟩ := of_decide_eq_true hit
  let w := width ws last
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=w i := by
    have inside : i-1 < ws.length := by omega
    have row := observed (i-1) inside
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
  have upper {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length+1) :
      (bfs D V u i).card ≤ w i := by
    by_cases full : i ≤ ws.length
    · exact (exactWidth i1 full).le
    have eq : i=ws.length+1 := by omega
    subst i
    simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  have order {i : ℕ} (il : i ≤ ws.length) : (puncture D V u i).card=∑ j ∈ Icc 1 i, w j := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans il))
  rcases which with cheap | restart
  · obtain ⟨k,km,kq,cap,short,d,dm,win,hs,bill⟩ := cheap
    obtain ⟨k2,kl⟩ := mem_Ico.mp km
    obtain ⟨d2,dr⟩ := mem_Icc.mp dm
    let h := max 1 (w (k+1)+d-r)
    let e := r-1-w (k+2)
    change (∑ i ∈ Icc 1 k, w i)-saving q r k d w+h+h*(d-(e+1))+(w (k+1)-q) ≤ q*d at bill
    have top := exactWidth (i := k+1) (by omega) (by omega)
    have next := upper (i := k+2) (by omega) (by omega)
    obtain ⟨H,inc,hc,room,blind⟩ := select_shield w free hu deg rq k2 kq dr
      (exactWidth le_rfl (by omega)) (exactWidth (by decide) (by omega))
    change w (k+2)+2 ≤ r at short
    have floor := cheap_floor (h := h) (e := e) free hu deg kq room (by omega) (le_max_left _ _)
      (by dsimp [e]; omega) inc hc blind (top.le.trans cap) (hs.trans top.ge) (by dsimp [h]; omega)
      (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win) (by rwa [order (by omega),top])
    dsimp [e] at floor
    omega
  · obtain ⟨r3,a,_,a1,ar,large,pos,narrow,first,k,km,kr,kq,kl,top,short,afterMid,d,dm,win,hs,bill⟩ := restart
    obtain ⟨k2,_⟩ := mem_Icc.mp km
    obtain ⟨d2,dr⟩ := mem_Icc.mp dm
    have cw := exactWidth (i := a+2) (by omega) (by omega)
    have cn := exactWidth (i := a+3) (by omega) (by omega)
    let h := max 1 (w (a+2)+d-r)
    change (∑ i ∈ Icc 1 (a+1), w i)-saving q r (a+1) d w+h*d ≤ q*d at bill
    obtain ⟨H,inc,hc,room,blind⟩ := select_shield (k := a+1) w free hu deg rq (by omega) (by omega)
      dr (exactWidth le_rfl (by omega)) (exactWidth (by decide) (by omega))
    have proper := proper_discount (h := h) free hu deg (by omega) room (by omega) (le_max_left _ _)
      inc hc blind (hs.trans cw.ge) (by change (bfs D V u (a+2)).card+d ≤ r+h; dsimp [h]; omega)
      (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win) (by rwa [order (by omega)])
    have pay := flat_fan_restart free hu deg r3 rq ar k2 kr kq
      (fun i i1 ih => (exactWidth i1 (by omega)).trans (first i (mem_Icc.mpr ⟨i1,by omega⟩)))
      proper (cw.trans large) (card_pos.mp (pos.trans cn.ge)) (by rw [cn]; exact narrow)
      (fun i i2 ik => (exactWidth (by omega) (by omega)).trans (afterMid i (mem_Ico.mpr ⟨i2,ik⟩)))
      ((exactWidth (by omega) kl).le.trans top)
    exact short.not_ge (pay.trans (upper (by omega) (by omega)))

#print axioms nextPat_sound
example : nextPat 14 13 [13,13,13,15,12,13] 11 = true := by decide
example : nextPat 14 13 [13,13,13,16,11,13] 11 = true := by decide
example : nextPat 14 13 [13,13,14,15,11,13] 11 = true := by decide
example : nextPat 14 13 [13,14,13,15,11,13] 11 = true := by decide
end LeanCH.BR.ExtNextReturnPattern
