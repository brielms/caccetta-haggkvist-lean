import checkpoints.laws_external_20261130.results.ext_shell_packing_bfs

namespace LeanCH.BR.ExtShellPackingPattern
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ExtShellPacking
open ShapeClimbDead ShapeClimbX

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)
private def orderThrough (w : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Icc 1 i, w j
private def eligible (q r k : ℕ) (w : ℕ → ℕ) :=
  (Icc 1 (k-1)).filter fun i => w i ≤ q ∧ w (i+1) ≤ r

private def amount (q r k d : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    if i+1 ∈ eligible q r k w then
      min (r-d-amount q r k d w i) (min (q-((k-(i+1))+1))
        (capacity q r (i+1) (orderThrough w (i+1-2)) (w i) (w (i+1))))
    else 0

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  2 ≤ r ∧ r ≤ q ∧ ∃ k ∈ Ico 2 ws.length, k+2 ≤ q ∧ w (k+1) ≤ q ∧ w (k+2) < r ∧
    ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
      let h := max 1 (w (k+1)+d-r)
      let e := r-1-w (k+2)
      let selected := eligible q r k w
      let p := amount q r k d w
      h ≤ w (k+1) ∧
      (∀ i ∈ selected, p i ≤ capacity q r i (orderThrough w (i-2)) (w (i-1)) (w i) ∧ p i+(k-i)+1 ≤ q) ∧
      (∀ j ∈ Icc 1 (k-1), d+(if j ∈ selected then p j else 0)
                                +(if j+1 ∈ selected then p (j+1) else 0) ≤ r) ∧
      orderThrough w k-(∑ i ∈ selected,p i)+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def packingPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem packingPat_sound (q r : ℕ) : SoundX q r (packingPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨_,rq,k,km,kq,top,short,d,dm,win,keep,sizes,loss,bill⟩ := of_decide_eq_true hit
  obtain ⟨k2,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let chosen := eligible q r k w
  let p := amount q r k d w
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) : (bfs D V u i).card=w i := by
    have inner : i-1 < ws.length := by omega
    have row := observed (i-1) inner
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inner]
  have order {i : ℕ} (il : i ≤ k) : (puncture D V u i).card=orderThrough w i := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans (by omega)))
  have span {i} (mem : i ∈ chosen) : 1 ≤ i ∧ i < k := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp mem).1
    exact ⟨lo,by omega⟩
  have topEq := exactWidth (i := k+1) (by omega) (by omega)
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    apply bfs_packed_floor (chosen := chosen) (p := p) (d := d) (h := h) free hu deg rq kq
      (fun _ im => span im)
    · intro i im
      obtain ⟨a,b⟩ := span im
      rw [exactWidth a (by omega)]
      exact (mem_filter.mp im).2.1
    · intro i im
      obtain ⟨a,b⟩ := span im
      have num := (sizes i im).1
      rw [order (by omega),exactWidth a (by omega)]
      by_cases one : i=1
      · simpa [one,capacity] using num
      · rw [exactWidth (by omega) (by omega)]
        exact num
    · intro i im
      obtain ⟨a,b⟩ := span im
      rw [exactWidth (by omega) (by omega)]
      exact (mem_filter.mp im).2.2
    · exact fun i im => (sizes i im).2
    · exact fun j lo hi => loss j (mem_Icc.mpr ⟨lo,by omega⟩)
    · omega
    · exact le_max_left _ _
    · exact topEq.le.trans top
    · exact keep.trans topEq.ge
    · dsimp [h]
      omega
    · exact ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win
    · rw [order le_rfl]
      exact bill
  have lower : (bfs D V u (k+2)).card ≤ w (k+2) := by
    by_cases inside : k+2 ≤ ws.length
    · exact (exactWidth (by omega) inside).le
    have eq : k+2=ws.length+1 := by omega
    rw [eq]
    simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  change w (k+2) < r at short
  dsimp [e] at pay
  omega

#print axioms packingPat_sound
example : packingPat 14 14 [14,15,15,14,14,12] 12=true := by decide
example : packingPat 13 13 [13,13,14,13,13,12] 11=true := by decide
end LeanCH.BR.ExtShellPackingPattern

