import checkpoints.laws_external_20261130.results.ext_restart_pattern

namespace LeanCH.BR.ExtPlainCompletion
open Finset BRq2 BRq3 ShapeClimbDead ShapeClimbX ExtMarkedPuncture ExtTightDipAndWindow

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

/-- Degree completion with no deleted vertices. This can be applied again
on a restarted suffix, even if its second shell is wide by two or more. -/
private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let W := width ws last
  r ≤ q ∧ ∃ k ∈ range ws.length, k+1 ≤ ws.length ∧ k+2 ≤ q ∧
    W (k+1) ≤ q ∧ W (k+2) < r ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
    let h := max 1 (W (k+1)+d-r)
    let e := r-1-W (k+2)
    h ≤ W (k+1) ∧ (∑ i ∈ Icc 1 k, W i)+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def plainPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem plainPat_sound (q r : ℕ) : SoundX q r (plainPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,k,_,kl,kq,top,short,d,dm,window,keep,bill⟩ := of_decide_eq_true hit
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let W := width ws last
  let h := max 1 (W (k+1)+d-r)
  let e := r-1-W (k+2)
  change h ≤ W (k+1) at keep
  change (∑ i ∈ Icc 1 k, W i)+h+h*(d-(e+1)) ≤ q*d at bill
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=W i := by
    have ix : i-1 < ws.length := by omega
    have row := observed (i-1) ix
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [W,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix]
  have order : (puncture D V u k).card=∑ i ∈ Icc 1 k, W i := by
    rw [puncture_card]
    exact sum_congr rfl (fun i hi => exactWidth (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (by omega)))
  rw [← order] at bill
  have topEq := exactWidth (i := k+1) (by omega) kl
  change W (k+1) ≤ q at top
  change W (k+2) < r at short
  have pay := ExtFirstShellDiscount.shielded_floor (p := 0) (H := ∅) (e := e)
    free hu deg kq (by omega : d+0 ≤ r) (by omega) (le_max_left 1 (W (k+1)+d-r))
    (empty_subset _) card_empty (fun _ _ _ _ _ x xm => (notMem_empty x xm).elim)
    (topEq.le.trans top) (keep.trans topEq.ge) (by change _ ≤ r+h; dsimp [h]; omega)
    (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window) (by simpa using bill)
  have upper : (bfs D V u (k+2)).card ≤ W (k+2) := by
    by_cases full : k+2 ≤ ws.length
    · exact (exactWidth (by omega) full).le
    have eq : k+2=ws.length+1 := by omega
    rw [eq]
    simpa [bfs_pos (Nat.succ_ne_zero _),W,width,slot,List.getD_eq_default] using bound
  dsimp [e] at pay
  omega

#print axioms plainPat_sound
end LeanCH.BR.ExtPlainCompletion

