import checkpoints.laws_external_20261130.results.ext_seventh_first
import checkpoints.laws_external_20261130.results.ext_seventh_flat

namespace LeanCH.BR.ExtSeventhFlatPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6 ExtTailVector
open ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  6 ≤ r ∧ r ≤ q ∧ w 1=r ∧ w 2 ≤ r ∧ ∃ k ∈ Ico 3 ws.length, k+2 ≤ q ∧ w (k+1) ≤ q ∧ w (k+2)<r ∧
    ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
      let h := max 1 (w (k+1)+d-r)
      let e := r-1-w (k+2)
      let earlier := ∑ j ∈ Icc 1 k, w j
      h ≤ w (k+1) ∧
      ((w 2=r ∧ w 3 ≤ r ∧ d+1 ≤ r ∧
        (let p := (r+1)/2
         let s := r+1-p
         s ≤ r-3 ∧ max (p+2) (s+1)+(k+1-3)+1 ≤ q) ∧
        earlier-r+h+h*(d-(e+1)) ≤ q*d) ∨
       ∃ a ∈ Icc 1 k, a+3 ≤ k ∧ w (a+2)=r ∧ w (a+3) ≤ r ∧ ∃ b ∈ certifiedDegrees q r,
         (∑ j ∈ Icc 1 (a+1), w j)+b*b ≤ q*b ∧
         let p := min (r-d) (q-k)
         let s := min (r-d) (min (r+1-b) (q-((k-(a+2))+1)))
         earlier-(p+s)+h+h*(d-(e+1)) ≤ q*d)

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def flatPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem flatPat_sound (q r : ℕ) : SoundX q r (flatPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r6,rq,o,t,k,km,kq,top,short,d,dm,win,hs,cases⟩ := of_decide_eq_true hit
  obtain ⟨k3,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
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
  have first := (exactWidth (i := 1) (by decide) (by omega)).trans o
  have two := exactWidth (i := 2) (by decide) (by omega)
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    rcases cases with ⟨eq,three,dr1,⟨size,time⟩,bill⟩ | ⟨a,am,ak,wide,after,b,bm,bill1,bill⟩
    · let p := (r+1)/2
      let s := r+1-p
      exact ExtSeventhFirst.full_first_floor (p := p) (s := s) (d := d) (h := h) free hu deg r6 rq
        first (two.trans eq) ((exactWidth (i := 3) (by decide) (by omega)).le.trans three)
        (by dsimp [s,p]; omega) (by dsimp [p]; omega) size k3 kq time dr1 (by omega) (le_max_left _ _)
        (topEq.le.trans top) (hs.trans topEq.ge) (by dsimp [h]; omega)
        (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win) (by rw [order le_rfl]; exact bill)
    · let p := min (r-d) (q-k)
      let s := min (r-d) (min (r+1-b) (q-((k-(a+2))+1)))
      have ab := (mem_Icc.mp am).1
      have bz := mem_Icc.mp (mem_filter.mp bm).1
      exact ExtSeventhFlat.separated_floor (a := a) (b := b) (p := p) (s := s) (d := d) (h := h)
        free hu deg rq ab ak kq first (two.le.trans t) bm bz.1 (by omega)
        ((exactWidth (i := a+2) (by omega) (by omega)).trans wide)
        ((exactWidth (i := a+3) (by omega) (by omega)).le.trans after)
        (by rw [order (by omega)]; exact bill1)
        (by dsimp [s]; omega) (by dsimp [p]; omega) (by dsimp [s]; omega)
        (by dsimp [p]; omega) (by dsimp [s]; omega) (by omega) (le_max_left _ _)
        (topEq.le.trans top) (hs.trans topEq.ge) (by dsimp [h]; omega)
        (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win) (by rw [order le_rfl]; exact bill)
  have finalWidth := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms flatPat_sound
example : flatPat 13 13 [13,13,13,14,13,12] 11=true := by decide
example : flatPat 13 13 [13,13,14,13,13,12] 11=true := by decide
end LeanCH.BR.ExtSeventhFlatPattern
