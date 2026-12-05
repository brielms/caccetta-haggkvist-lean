import checkpoints.laws_external_20261130.results.ext_reverse_donor_bank

namespace LeanCH.BR.ExtReverseDonorPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)
private def ord (w : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Icc 1 i, w j

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  r ≤ q ∧ ∃ k ∈ Ico 2 ws.length, k+2 ≤ q ∧ w (k+1) ≤ 2*q ∧ w (k+2)<r ∧
    let e := r-1-w (k+2)
    (w (k+1) ≤ q ∨ 1 ≤ e) ∧ ∃ m ∈ range (k-1), w (m+1) ≤ q+1 ∧ w (m+2)<r ∧
      ∃ b ∈ Icc 2 r, 2*b-5 ≤ q ∧
        let f := max 1 (w (m+1)+b-r)
        let a := min (w (m+1)) (q*b-(ord w m+f+f*(b-2)))
        f ≤ w (m+1) ∧ 1 ≤ a ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
          let h := max 1 (w (k+1)+d-r)
          h ≤ w (k+1) ∧ ord w (m+1)<a+m+(q-k-1)*(r-d+1) ∧
            ord w k-(a+m)+h+h*(d-(e+1))+(w (k+1)-q) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def reversePat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

set_option maxHeartbeats 1000000 in
theorem reversePat_sound (q r : ℕ) : SoundX q r (reversePat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,k,km,kq,top,short,allow,m,mm,cap,narrow,b,bm,bwin,
    keep,a1,d,dm,dwin,hkeep,room,price⟩ := of_decide_eq_true hit
  obtain ⟨k2,kl⟩ := mem_Ico.mp km
  obtain ⟨b2,br⟩ := mem_Icc.mp bm
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  have mk := mem_range.mp mm
  let w := width ws last
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  let f := max 1 (w (m+1)+b-r)
  let a := min (w (m+1)) (q*b-(ord w m+f+f*(b-2)))
  have exactWidth {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ ws.length) : (bfs D V u i).card=w i := by
    have inner : i-1<ws.length := by omega
    have row := observed (i-1) inner
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inner]
  have order {i : ℕ} (hi : i ≤ k) : (puncture D V u i).card=ord w i := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans (by omega)))
  have topEq := exactWidth (i := k+1) (by omega) (by omega)
  have midEq := exactWidth (i := m+1) (by omega) (by omega)
  have nextEq := exactWidth (i := m+2) (by omega) (by omega)
  change 1 ≤ a at a1
  change f ≤ w (m+1) at keep
  change w (m+1) ≤ q+1 at cap
  change w (m+2)<r at narrow
  obtain ⟨G,gw,count,all⟩ := ExtReverseDonor.donor_count (m := m) (a := a) (b := b) (f := f)
    free hu deg (by omega) (midEq.le.trans cap) (nextEq.le.trans_lt narrow) b2
    (le_max_left _ _) (by rw [midEq]; exact min_le_left ..) (keep.trans midEq.ge)
    (by rw [midEq]; dsimp [f]; omega) br (ExtCapstoneDegree.capstone_degree b2 (br.trans rq) bwin)
    (by rw [order (by omega)]; dsimp [a] at a1 ⊢; omega)
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    apply ExtReverseDonor.bank_floor (m := m) (a := a) (t := 1) (R := q-k-1)
      (d := d) (h := h) free hu deg (by omega) kq gw count a1 _ 
      (by rw [order (by omega)]; exact room) (by omega) dr (by omega) (le_max_left _ _)
      (by rw [topEq]; exact allow) (topEq.le.trans top) (hkeep.trans topEq.ge)
      (by rw [topEq]; dsimp [h]; omega) (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) dwin)
      (by rw [order le_rfl,topEq]; exact price)
    exact fun x xg z zn => ⟨1,le_rfl,.step (bfs_sub hu _ zn) (all x xg z zn) (.refl _)⟩
  have upper : (bfs D V u (k+2)).card ≤ w (k+2) := by
    by_cases inside : k+2 ≤ ws.length
    · exact (exactWidth (by omega) inside).le
    rw [show k+2=ws.length+1 by omega]
    simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms reversePat_sound
end LeanCH.BR.ExtReverseDonorPattern
