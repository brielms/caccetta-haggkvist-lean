import checkpoints.shen_extension.ShapeClimbDead4
import checkpoints.laws_external_20261130.results.ext_adjacent_dip

namespace LeanCH.BR.ExtAdjacentDipPattern
open Finset ShapeClimbDead ShapeClimbX ExtTightDipAndWindow

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

/-- Check a flat prefix, an adjacent unit excursion, and the end of its
flat suffix. The final slot may hold an upper bound on the next width. -/
def AdjacentDip (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ ∃ a ∈ range ws.length, ∃ h ∈ range (ws.length+1),
    a+2 ≤ (r+1)/2 ∧ 1 ≤ h ∧ a+2+h+2 ≤ q ∧ a+2+h ≤ ws.length ∧
    (∀ i ∈ Icc 1 (a+1), width ws last i=r) ∧ width ws last (a+2)=r+1 ∧
    width ws last (a+3)+1 ≤ r ∧ (∀ i ∈ Ico 2 h, width ws last (a+2+i)=r) ∧
    width ws last (a+2+h) ≤ r ∧ width ws last (a+2+h+1)<r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (AdjacentDip q r ws last) := by
  unfold AdjacentDip
  infer_instance

def adjacentDipPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (AdjacentDip q r ws last)

theorem adjacentDipPat_sound (q r : ℕ) : SoundX q r (adjacentDipPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r10,rq,a,_,h,_,half,h1,budget,length,flat,wide,dip,afterDip,top,short⟩ :=
    of_decide_eq_true hit
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=width ws last i := by
    have inside : i-1 < ws.length := by omega
    have row := observed (i-1) inside
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
  have upper {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length+1) :
      (bfs D V u i).card ≤ width ws last i := by
    by_cases full : i ≤ ws.length
    · exact (exactWidth i1 full).le
    have eq : i=ws.length+1 := by omega
    subst i
    simpa [bfs_pos (Nat.succ_ne_zero _),width,slot,List.getD_eq_default] using bound
  have pay := ExtAdjacentDip.adjacent_dip_suffix_floor free hu deg r10 rq half h1 budget
    (fun i i1 iw => (exactWidth i1 (by omega)).trans (flat i (mem_Icc.mpr ⟨i1,by omega⟩)))
    ((exactWidth (by omega) (by omega)).trans wide)
    (by rw [exactWidth (by omega) (by omega)]; exact dip)
    (fun i i2 ih => (exactWidth (by omega) (by omega)).trans (afterDip i (mem_Ico.mpr ⟨i2,ih⟩)))
    ((exactWidth (by omega) length).le.trans top)
  exact short.not_ge (pay.trans (upper (by omega) (by omega)))

#print axioms adjacentDipPat_sound
end LeanCH.BR.ExtAdjacentDipPattern
