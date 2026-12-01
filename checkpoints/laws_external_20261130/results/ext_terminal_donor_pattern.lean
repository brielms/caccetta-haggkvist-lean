import checkpoints.laws_external_20261130.results.ext_flat_terminal_donors
import checkpoints.laws_external_20261130.results.ext_boundary_donor_bank

namespace LeanCH.BR.ExtTerminalDonorPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)
private def pref (w : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Icc 1 i, w j

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  r ≤ q ∧ ∃ m ∈ range ws.length, m+2 ≤ ws.length ∧ m+3 ≤ q ∧ w (m+1) ≤ q ∧
    w (m+2) < r ∧ w (m+3) < r ∧
    let delta := r-w (m+2)
    ∃ b ∈ Icc 2 r, 2*b-5 ≤ q ∧ delta+1 ≤ b ∧
      let f := max 1 (w (m+1)+b-r)
      let a := q*b+1-(pref w m+f+f*(b-(delta+1)))
      f ≤ w (m+1) ∧ w (m+1)+3 ≤ q+a ∧
      pref w m+f+f*(b-(delta+1)) ≤ q*b+1 ∧
      ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
        let p := min (r-d) a
        let h := max 1 (w (m+2)+d-r)
        let e := r-1-w (m+3)
        h ≤ w (m+2) ∧ pref w (m+1)-p+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def terminalPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem terminalPat_sound (q r : ℕ) : SoundX q r (terminalPat q r) := by
  intro D V u ws last free degree hu _ observed bound hit
  obtain ⟨rq,m,_,mle,mq,small,narrow,short,b,bm,bwin,db,fkeep,clock,base,d,dm,dwin,hkeep,bill⟩ :=
    of_decide_eq_true hit
  let w := width ws last
  let delta := r-w (m+2)
  let f := max 1 (w (m+1)+b-r)
  let a := q*b+1-(pref w m+f+f*(b-(delta+1)))
  let p := min (r-d) a
  let h := max 1 (w (m+2)+d-r)
  let e := r-1-w (m+3)
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) : (bfs D V u i).card=w i := by
    have idx : i-1 < ws.length := by omega
    have row := observed (i-1) idx
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem idx]
  have order {i : ℕ} (il : i ≤ ws.length) : (puncture D V u i).card=pref w i := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans il))
  have wm := exactWidth (i := m+1) (by omega) (by omega)
  have wn := exactWidth (i := m+2) (by omega) mle
  obtain ⟨b2,br⟩ := mem_Icc.mp bm
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  change w (m+2)<r at narrow
  change w (m+3)<r at short
  change pref w m+f+f*(b-(delta+1)) ≤ q*b+1 at base
  obtain ⟨G,gw,sz,fan⟩ := ExtFlatTerminalDonors.donors (m := m) (a := a) (b := b) (f := f)
    (delta := delta) free hu degree (by omega) (wm.le.trans small)
    (by rw [wn]; dsimp [delta]; omega) (by dsimp [delta]; omega) db br (le_max_left _ _)
    (fkeep.trans wm.ge) (by rw [wm]; dsimp [f]; omega)
    (ExtCapstoneDegree.capstone_degree b2 (br.trans rq) bwin)
    (by rw [order (by omega)]; dsimp [a]; omega)
  have pay : r ≤ (bfs D V u (m+3)).card+e := by
    apply ExtBoundaryBank.donor_floor (k := m+1) (p := p) (d := d) (h := h) free hu degree
      (by omega) mq (wm.le.trans small) gw ((min_le_right _ _).trans sz) fan
      (by rw [wm]; change w (m+1)+3 ≤ q+a at clock; omega)
      (by dsimp [p]; omega) (by omega) (le_max_left _ _)
      (by rw [wn]; omega) (hkeep.trans wn.ge) (by rw [wn]; dsimp [h]; omega)
      (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) dwin)
    rw [order (by omega)]
    exact bill
  have upper : (bfs D V u (m+3)).card ≤ w (m+3) := by
    by_cases listed : m+3 ≤ ws.length
    · exact (exactWidth (by omega) listed).le
    · rw [show m+3=ws.length+1 by omega]
      simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  dsimp [e] at pay
  omega

#print axioms terminalPat_sound
end LeanCH.BR.ExtTerminalDonorPattern
