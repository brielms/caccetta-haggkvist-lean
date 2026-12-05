import checkpoints.laws_external_20261130.results.ext_triangular_discount

namespace LeanCH.BR.ExtTriangularPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow
open ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  let a := w 2-r
  5 ≤ r ∧ r ≤ q ∧ w 1=r ∧ r ≤ w 2 ∧ w 2 ≤ q+1 ∧ w 3 ≤ r ∧ r+(a+2)*2 ≤ 2*q ∧
    ∃ k ∈ Ico 3 ws.length, k+2 ≤ q ∧ w (k+1) ≤ 2*q ∧ w (k+2)<r ∧
      ∃ b ∈ Icc 1 q, r ≤ ExtTriangularTargets.gain a (r-1) b ∧ a+1+b+(k+1-3)+1 ≤ q ∧
      ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
        let h := max 1 (w (k+1)+d-r)
        let e := r-1-w (k+2)
        let p := min (r-d) (q-((k+1-3)+2))
        h ≤ w (k+1) ∧ (w (k+1) ≤ q ∨ 1 ≤ e) ∧
        (∑ j ∈ Icc 1 k, w j)-(r+p)+h+h*(d-(e+1))+(w (k+1)-q) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def triPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem triPat_sound (q r : ℕ) : SoundX q r (triPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r5,rq,one,above,wc,three,bill2,k,km,kq,top,short,b,_,price,time,d,dm,win,keep,allow,bill⟩ :=
    of_decide_eq_true hit
  obtain ⟨k3,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let a := w 2-r
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  let p := min (r-d) (q-((k+1-3)+2))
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
  have wa : w 2=r+a := by change r ≤ w 2 at above; dsimp [a]; omega
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    apply ExtTriangularDiscount.triangular_floor (p := p) (a := a) (b := b) (d := d) (h := h)
      free hu deg r5 rq ((exactWidth (i := 1) (by omega) (by omega)).trans one)
      ((exactWidth (i := 2) (by omega) (by omega)).trans wa) (wa ▸ wc)
      ((exactWidth (i := 3) (by omega) (by omega)).le.trans three)
      (by change r+(a+2)*2 ≤ 2*q at bill2; omega) price k3 kq time
      (by dsimp [p]; omega) (by dsimp [p]; omega) (by omega) (le_max_left _ _)
      (by rw [topEq]; exact allow) (topEq.le.trans top) (keep.trans topEq.ge) (by dsimp [h]; omega)
      (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win)
    rw [order le_rfl,topEq]
    exact bill
  have finalWidth := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega


#print axioms triPat_sound
example : triPat 14 14 [14,15,14,14,14,14] 12=true := by decide
end LeanCH.BR.ExtTriangularPattern
