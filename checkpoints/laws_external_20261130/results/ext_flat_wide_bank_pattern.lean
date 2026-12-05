import checkpoints.laws_external_20261130.results.ext_flat_wide_banks

namespace LeanCH.BR.ExtFlatWideBankPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtShellPacking ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)
private def ord (w : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Icc 1 i, w j
private def highCase (q r k d cost : ℕ) (w : ℕ → ℕ) : Prop :=
  d+k ≤ q ∧ ∃ i ∈ Ico 3 k, w i ≤ q ∧ w (i+1) ≤ r ∧
    let p := min r (q-k)
    let s := min (r-d) (min (q-((k-i)+1)) (capacity q r i (ord w (i-2)) (w (i-1)) (w i)))
    ord w k-(p+s)+cost ≤ q*d

private def shieldCase (q r k d cost : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ m ∈ Icc 1 (k-3), w (m+3)<r ∧ w (m+2) ≤ 2*q ∧
    let t := 2*w (m+2)-(2*q+2)
    let reduced := r-t
    let s := max 2 ((ord w (m+1)+reduced-1)/reduced)
    1 ≤ reduced ∧ k+t+s ≤ q+m ∧
    (ord w (m+1) ≤ 2*reduced ∨ (8 ≤ reduced ∧ s ≤ 2+reduced/4 ∧ ord w (m+1) ≤ s*reduced)) ∧
    ord w k-ord w (m+2)+cost ≤ q*d ∧ ∃ b ∈ Icc 2 r, 2*b-5 ≤ q ∧
      let p := min (r-b) (q-(m+1))
      let f := max 1 (w (m+2)+b-r)
      f ≤ w (m+2) ∧ ord w (m+1)-p+f*b ≤ q*b

private instance (q r k d cost : ℕ) (w : ℕ → ℕ) : Decidable (highCase q r k d cost w) := by
  unfold highCase; infer_instance
private instance (q r k d cost : ℕ) (w : ℕ → ℕ) : Decidable (shieldCase q r k d cost w) := by
  unfold shieldCase; infer_instance

private def Fits (shield : Bool) (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  r ≤ q ∧ w 1=r ∧ w 2 ≤ r ∧ ∃ k ∈ Ico 4 ws.length, k+2 ≤ q ∧ w (k+1) ≤ 2*q ∧ w (k+2)<r ∧
    let e := r-1-w (k+2)
    (w (k+1) ≤ q ∨ 1 ≤ e) ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
      let h := max 1 (w (k+1)+d-r)
      h ≤ w (k+1) ∧
      let cost := h+h*(d-(e+1))+(w (k+1)-q)
      if shield then shieldCase q r k d cost w else highCase q r k d cost w

private instance (shield : Bool) (q r : ℕ) (ws : List ℕ) (last : ℕ) :
    Decidable (Fits shield q r ws last) := by unfold Fits; infer_instance

def highBankPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits false q r ws last)
def shieldDonorPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits true q r ws last)

set_option maxHeartbeats 800000 in
private theorem fits_sound (shield : Bool) (q r : ℕ) :
    SoundX q r (fun ws last => decide (Fits shield q r ws last)) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,o,two,k,km,kq,top,short,allow,d,dm,win,keep,data⟩ := of_decide_eq_true hit
  obtain ⟨k4,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let e := r-1-w (k+2)
  let h := max 1 (w (k+1)+d-r)
  let cost := h+h*(d-(e+1))+(w (k+1)-q)
  have exactWidth {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ ws.length) : (bfs D V u i).card=w i := by
    have inner : i-1<ws.length := by omega
    have row := observed (i-1) inner
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inner]
  have order {i : ℕ} (hi : i ≤ k) : (puncture D V u i).card=ord w i := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans (by omega)))
  have one := (exactWidth (i := 1) (by decide) (by omega)).trans o
  have two' := (exactWidth (i := 2) (by decide) (by omega)).le.trans two
  have topEq := exactWidth (i := k+1) (by omega) (by omega)
  have fit : (bfs D V u (k+1)).card+d ≤ r+h := by dsimp [h]; omega
  have ch := ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win
  change if shield then shieldCase q r k d cost w else highCase q r k d cost w at data
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    cases shield with
    | false =>
      change highCase q r k d cost w at data
      obtain ⟨dt,i,im,sm,aft,bill⟩ := data
      obtain ⟨i3,ik⟩ := mem_Ico.mp im
      let p := min r (q-k)
      let s := min (r-d) (min (q-((k-i)+1)) (capacity q r i (ord w (i-2)) (w (i-1)) (w i)))
      have iw := exactWidth (i := i) (by omega) (by omega)
      change ord w k-(p+s)+cost ≤ q*d at bill
      apply ExtFlatWideBanks.high_separated_floor (i := i) (p := p) (s := s) (d := d) (h := h)
        free hu deg rq i3 ik kq one two' (min_le_left ..) (by dsimp [p]; omega) dt (iw.le.trans sm)
        ((exactWidth (i := i+1) (by omega) (by omega)).le.trans aft)
        (by rw [order (by omega),exactWidth (i := i-1) (by omega) (by omega),iw]; dsimp [s]; omega)
        (by dsimp [s]; omega) (by dsimp [s]; omega) (by omega) (le_max_left _ _)
        (by rw [topEq]; exact allow) (topEq.le.trans top) (keep.trans topEq.ge) fit ch
      rw [order le_rfl,topEq]
      dsimp [cost] at bill
      omega
    | true =>
      change shieldCase q r k d cost w at data
      obtain ⟨m,mm,nar,sz,live,time,small,bill,b,bm,bwin,fsize,coreBill⟩ := data
      obtain ⟨m1,mk⟩ := mem_Icc.mp mm
      obtain ⟨b2,br⟩ := mem_Icc.mp bm
      let t := 2*w (m+2)-(2*q+2)
      let s := max 2 ((ord w (m+1)+(r-t)-1)/(r-t))
      let p := min (r-b) (q-(m+1))
      let f := max 1 (w (m+2)+b-r)
      have wm := exactWidth (i := m+2) (by omega) (by omega)
      change ord w (m+1)-p+f*b ≤ q*b at coreBill
      change ord w k-ord w (m+2)+cost ≤ q*d at bill
      apply ExtFlatWideBanks.shielded_donor_floor (m := m) (b := b) (f := f) (t := t)
        (s := s) (p := p) (d := d) (h := h) free hu deg rq m1 (by omega) kq one two'
        (by dsimp [p]; omega) (by dsimp [p]; omega) (by omega) (le_max_left _ _)
        (fsize.trans wm.ge) (by dsimp [f]; omega) (ExtCapstoneDegree.capstone_degree b2 (br.trans rq) bwin)
        (by rw [order (by omega)]; exact coreBill) (by rw [exactWidth (by omega) (by omega)]; exact nar)
        (wm.le.trans sz) (by rw [wm]; dsimp [t]; omega) live (le_max_left _ _)
        (by rw [order (by omega)]; exact small) time dr (by omega) (le_max_left _ _)
        (by rw [topEq]; exact allow) (topEq.le.trans top) (keep.trans topEq.ge) fit ch
      rw [order le_rfl,order (by omega),topEq]
      dsimp [cost] at bill
      omega
  have lower : (bfs D V u (k+2)).card ≤ w (k+2) := by
    by_cases inside : k+2 ≤ ws.length
    · exact (exactWidth (by omega) inside).le
    rw [show k+2=ws.length+1 by omega]
    simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

theorem highBankPat_sound (q r : ℕ) : SoundX q r (highBankPat q r) := fits_sound false q r
theorem shieldDonorPat_sound (q r : ℕ) : SoundX q r (shieldDonorPat q r) := fits_sound true q r

#print axioms highBankPat_sound
#print axioms shieldDonorPat_sound
end LeanCH.BR.ExtFlatWideBankPattern
