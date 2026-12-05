import checkpoints.laws_external_20261130.results.ext_one_rise_gap_core
import checkpoints.laws_external_20261130.results.ext_one_rise_gap_cycle

namespace LeanCH.BR.ExtOneRisePattern
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6
open ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  5 ≤ r ∧ r ≤ q ∧ ∃ k ∈ Ico 3 ws.length, k+2 ≤ q ∧ w (k+1) ≤ q ∧ w (k+2)<r ∧
  ∃ a ∈ range k, a+3 ≤ k ∧ r ≤ w (a+2) ∧ w (a+3) ≤ r ∧
    (∑ i ∈ Icc 1 (a+1), w i)+(w (a+2)+4-r)*4 ≤ q*4 ∧
    ((w (a+3)<r ∧ w (a+2) ≤ 2*q+1) ∨ w (a+2) ≤ q ∨
      (6 ≤ q ∧ w (a+2)=r+1 ∧ w (a+3)=r ∧ w (a+4)<r ∧ (∑ i ∈ Icc 1 (a+1), w i) ≤ 2*r+1)) ∧
  ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
    let h := max 1 (w (k+1)+d-r)
    let e := r-1-w (k+2)
    let p := min (r-d) (min (q-1-(k-(a+2))) (if w (a+3)<r ∧ w (a+2) ≤ 2*q+1 then 2*q+1-w (a+2) else r-3))
    h ≤ w (k+1) ∧ (∑ i ∈ Icc 1 k, w i)-p+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def corePat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem corePat_sound (q r : ℕ) : SoundX q r (corePat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r5,rq,k,km,kq,top,short,a,_,ak,wide,next,firstBill,shape,d,dm,window,hs,bill⟩ :=
    of_decide_eq_true hit
  obtain ⟨k3,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  let C := Yc D V (bfs D V u) (a+2)
  let donor := w (a+3)<r ∧ w (a+2) ≤ 2*q+1
  let p := min (r-d) (min (q-1-(k-(a+2))) (if donor then 2*q+1-w (a+2) else r-3))
  change (∑ i ∈ Icc 1 k, w i)-p+h+h*(d-(e+1)) ≤ q*d at bill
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
  have tw := exactWidth (i := k+1) (by omega) (by omega)
  have ww := exactWidth (i := a+2) (by omega) (by omega)
  have nn := exactWidth (i := a+3) (by omega) (by omega)
  have wb : (puncture D V u (a+1)).card+((bfs D V u (a+2)).card+4-r)*4 ≤ q*4 := by
    rw [order (by omega),ww]; exact firstBill
  have cw : C ⊆ bfs D V u (a+2) := sdiff_subset
  have cases : (p ≤ r-3 ∧ QFree D C (bfs D V u (a+2)).card) ∨
      ((bfs D V u (a+3)).card+1 ≤ r ∧ p+(bfs D V u (a+2)).card ≤ 2*q+1) := by
    by_cases enough : donor
    · right
      have size : p ≤ 2*q+1-w (a+2) := by simp only [p,ite_eq_left enough]; omega
      obtain ⟨low,cap⟩ := enough
      rw [ww,nn]
      omega
    left
    have limit : p ≤ r-3 := by simp only [p,ite_eq_right enough]; omega
    refine ⟨limit,?_⟩
    change donor ∨ w (a+2) ≤ q ∨ _ at shape
    rcases shape.resolve_left enough with small | ⟨q6,unit,flat,dip,early⟩
    · exact fun x n n1 hn => free x n n1 (hn.trans (ww.le.trans small)) ∘ (fun road => road.mono (cw.trans (bfs_sub hu _)))
    by_contra cyc
    have whole : ¬QFree D (bfs D V u (a+2)) (r+1) := fun ac => cyc (by
      rw [ww.trans unit]
      exact ac.mono_set cw)
    have proper := ExtReturnShield.proper_at_four free hu deg r5 rq (by omega) (wide.trans ww.ge) wb
    have met : r ≤ (bfs D V u (a+4)).card :=
      ExtOneRiseCycle.cycle_flat_floor (w := a+2) free hu deg (by omega) rq q6 (by omega) (by omega)
        (by rw [show a+2-1=a+1 by omega,order (by omega)]; exact early)
        proper (ww.trans unit) (nn.trans flat) whole
    exact dip.not_ge (met.trans (upper (by omega) (by omega)))
  rw [←order le_rfl] at bill
  have pay := ExtOneRiseCore.core_discount (p := p) (h := h) (e := e) free hu deg r5 rq ak kq
    (wide.trans ww.ge) (nn.le.trans next) wb (by dsimp only [p]; omega) (by dsimp only [p]; omega)
    (by omega) (le_max_left _ _) cases (tw.le.trans top) (hs.trans tw.ge) (by dsimp [h]; omega)
    (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window) bill
  have finalWidth := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms corePat_sound
example : corePat 12 12 [12,14,11,13,10] 11 = true := by decide
example : corePat 12 12 [12,14,11,13,11] 10 = true := by decide
example : corePat 12 12 [12,15,11,12,11] 10 = true := by decide
example : corePat 12 12 [12,14,12,12,11] 10 = true := by decide
example : corePat 12 12 [12,13,13,12,11] 10 = true := by decide
end LeanCH.BR.ExtOneRisePattern
