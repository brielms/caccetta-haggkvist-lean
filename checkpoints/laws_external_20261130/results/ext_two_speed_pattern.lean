import checkpoints.laws_external_20261130.results.ext_two_speed_bank

namespace LeanCH.BR.ExtTwoSpeedPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)
private def ord (w : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Icc 1 i, w j

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  5 ≤ r ∧ r ≤ q ∧ ∃ k ∈ Ico 3 ws.length, k+2 ≤ q ∧ w (k+1) ≤ 2*q ∧ w (k+2)<r ∧
    let e := r-1-w (k+2)
    (w (k+1) ≤ q ∨ 1 ≤ e) ∧ ∃ a ∈ range (k-2), r ≤ w (a+2) ∧ w (a+2) ≤ q+1 ∧ w (a+3) ≤ r ∧
      ord w (a+1)+(w (a+2)+4-r)*4 ≤ q*4 ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
        let h := max 1 (w (k+1)+d-r)
        let p := min (r-3) (min (r-d+1) (q-k-1))
        1 ≤ p ∧ h ≤ w (k+1) ∧ ord w (a+2)<a+2+(q-k-2)*(r-d+1) ∧
          ord w k-(p+(a+1))+h+h*(d-(e+1))+(w (k+1)-q) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def twoSpeedPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

set_option maxHeartbeats 800000 in
theorem twoSpeedPat_sound (q r : ℕ) : SoundX q r (twoSpeedPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r5,rq,k,km,kq,top,short,allow,a,am,wide,cap,next,first,d,dm,dwin,p1,hkeep,room,price⟩ :=
    of_decide_eq_true hit
  obtain ⟨k3,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  have ak := mem_range.mp am
  let w := width ws last
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  let p := min (r-3) (min (r-d+1) (q-k-1))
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
  have midEq := exactWidth (i := a+2) (by omega) (by omega)
  have nextEq := exactWidth (i := a+3) (by omega) (by omega)
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    apply ExtTwoSpeed.core_floor (a := a) (p := p) (d := d) (h := h) free hu deg r5 rq
      (by omega) kq (wide.trans midEq.ge) (midEq.le.trans cap) (nextEq.le.trans next)
      (by rw [order (by omega),midEq]; exact first) p1 (min_le_left ..) (by dsimp [p]; omega)
      (by dsimp [p]; omega) (by rw [order (by omega)]; exact room) dr (by omega) (le_max_left _ _)
      (by rw [topEq]; exact allow) (topEq.le.trans top) (hkeep.trans topEq.ge)
      (by rw [topEq]; dsimp [h]; omega) (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) dwin)
      (by rw [order le_rfl,topEq]; exact price)
  have upper : (bfs D V u (k+2)).card ≤ w (k+2) := by
    by_cases inside : k+2 ≤ ws.length
    · exact (exactWidth (by omega) inside).le
    rw [show k+2=ws.length+1 by omega]
    simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms twoSpeedPat_sound
end LeanCH.BR.ExtTwoSpeedPattern
