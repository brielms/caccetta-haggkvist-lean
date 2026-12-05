import checkpoints.laws_external_20261130.results.ext_early_donor_discount

namespace LeanCH.BR.ExtShiftedDonorPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtTailVector
open ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  let o := fun i => ∑ j ∈ Icc 1 i, w j
  2 ≤ r ∧ r ≤ q ∧ ∃ k ∈ Ico 3 ws.length, k+2 ≤ q ∧ w (k+1) ≤ 2*q ∧ w (k+2)<r ∧
    ∃ m ∈ range k, m+2<k ∧ w (m+3)<r ∧ w (m+2) ≤ 2*q ∧
      closureCap q r (o m) (w (m+1)) (w (m+2)) (certifiedDegrees q r)<w (m+2) ∧
      let t := 2*w (m+2)-(2*q+2)
      let reduced := r-t
      1 ≤ reduced ∧ ∃ s ∈ Icc 2 (q+m), k+t+s ≤ q+m ∧
        (o (m+1) ≤ 2*reduced ∨ (8 ≤ reduced ∧ s ≤ 2+reduced/4 ∧ o (m+1) ≤ s*reduced)) ∧
        ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
          let h := max 1 (w (k+1)+d-r)
          let e := r-1-w (k+2)
          h ≤ w (k+1) ∧ (w (k+1) ≤ q ∨ 1 ≤ e) ∧
          o k-o (m+2)+h+h*(d-(e+1))+(w (k+1)-q) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def donorPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem donorPat_sound (q r : ℕ) : SoundX q r (donorPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨_,rq,k,km,kq,top,short,m,_,mk,narrow,size,proper,live,s,sm,time,small,d,dm,win,keep,allow,bill⟩ :=
    of_decide_eq_true hit
  obtain ⟨k3,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let t := 2*w (m+2)-(2*q+2)
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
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
  have order {i : ℕ} (il : i ≤ k) : (puncture D V u i).card=∑ j ∈ Icc 1 i, w j := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans (by omega)))
  have topEq := exactWidth (i := k+1) (by omega) (by omega)
  have wm := exactWidth (i := m+2) (by omega) (by omega)
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    apply ExtEarlyDonor.shifted_discount (m := m) (t := t) (s := s) (d := d) (h := h) free hu deg rq mk kq
      (by rw [order (by omega),exactWidth (i := m+1) (by omega) (by omega),wm]; exact proper)
      (by rw [exactWidth (i := m+3) (by omega) (by omega)]; exact narrow)
      (wm.le.trans size) (by rw [wm]; dsimp [t]; omega) live (mem_Icc.mp sm).1
      (by rw [order (i := m+1) (by omega)]; exact small) time dr (by omega) (le_max_left _ _)
      (by rw [topEq]; exact allow) (topEq.le.trans top) (keep.trans topEq.ge) (by dsimp [h]; omega)
      (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win)
    rw [order le_rfl,order (i := m+2) (by omega),topEq]
    exact bill
  have finalWidth := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega


#print axioms donorPat_sound
example : donorPat 14 14 [14,15,15,13,15,12] 13=true := by decide
end LeanCH.BR.ExtShiftedDonorPattern
