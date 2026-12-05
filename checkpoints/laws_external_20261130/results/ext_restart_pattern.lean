import checkpoints.laws_external_20261130.results.ext_restart_transfer
import checkpoints.laws_external_20261130.results.ext_discount_pattern
import checkpoints.laws_external_20261130.results.ext_adjacent_dip_pattern

namespace LeanCH.BR.ExtRestartPattern
open Finset ShapeClimbDead ShapeClimbX ExtTightDipAndWindow

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def shifted (r w : ℕ) (ws : List ℕ) (last : ℕ) :=
  (List.range (ws.length-w)).map (fun i => if i=0 then r else width ws last (w+i+1))

private def Peel (q r : ℕ) (X : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ ws.length+2 ≤ q ∧ ∃ a ∈ range ws.length,
    a+2 ≤ (r+1)/2 ∧ a+3 ≤ ws.length ∧
    (∀ i ∈ Icc 1 (a+1), width ws last i=r) ∧ width ws last (a+2)=r+1 ∧
    width ws last (a+3)+1 ≤ r ∧ X (shifted r (a+2) ws last) last=true

private instance (q r : ℕ) (X : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) :
    Decidable (Peel q r X ws last) := by unfold Peel; infer_instance

def peelPat (q r : ℕ) (X : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) :=
  decide (Peel q r X ws last)

theorem peelPat_sound {q r : ℕ} {X : List ℕ → ℕ → Bool} (hx : SoundX q r X) :
    SoundX q r (peelPat q r X) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r10,rq,budget,a,_,half,inside,flat,wide,dip,flag⟩ := of_decide_eq_true hit
  let w := a+2
  let h := ws.length-w
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=width ws last i := by
    have ix : i-1 < ws.length := by omega
    have row := observed (i-1) ix
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix]
  have h1 : 1 ≤ h := by dsimp [h,w]; omega
  have wh : w+h=ws.length := by dsimp [h,w]; omega
  obtain ⟨F,U,g,fq,gu,fd,first,shift⟩ := ExtRestartTransfer.restart_profile (h := h)
    free hu deg r10 rq half h1 (by change w+h+2 ≤ q; omega)
    (fun i i1 iw => (exactWidth i1 (by omega)).trans (flat _ (mem_Icc.mpr ⟨i1,by omega⟩)))
    ((exactWidth (by omega) (by omega)).trans wide) (by rw [exactWidth (by omega) inside]; exact dip)
  have rootdeg : (BRq3.outN F U g).card=r := by
    rw [bfs_pos (by decide : 1 ≠ 0),ShapeClimbRoot.layer_one fq (by omega) gu] at first
    exact first
  let ys := shifted r w ws last
  have len : ys.length=h := by simp [ys,shifted,h]
  apply hx F U g ys last fq fd gu rootdeg _ _ flag
  · intro i il
    have ih : i<h := by omega
    rw [← bfs_pos (by omega : i+1 ≠ 0)]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem il]
    simp only [Option.getD_some]
    by_cases iz : i=0
    · subst i
      simpa [ys,shifted] using first
    · rw [shift (i+1) (by omega) (by omega),exactWidth (by omega) (by change w+(i+1) ≤ ws.length; omega)]
      simp [ys,shifted,iz,Nat.add_assoc,w]
  · rw [← bfs_pos (by omega : ys.length+1 ≠ 0),len,shift (h+1) (by omega) le_rfl]
    rw [show a+2+(h+1)=ws.length+1 by change w+(h+1)=_; omega,bfs_pos (by omega)]
    exact bound

/-- Reapply any certified profile rule after each available adjacent return. -/
def iterate (q r : ℕ) (X : List ℕ → ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0 => X
  | n+1 => fun ws last => X ws last || peelPat q r (iterate q r X n) ws last

theorem iterate_sound {q r : ℕ} {X : List ℕ → ℕ → Bool} (hx : SoundX q r X) :
    ∀ n, SoundX q r (iterate q r X n) := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro D V u ws last free deg hu du widths bound hit
    rcases Bool.or_eq_true_iff.mp hit with direct | peeled
    · exact hx D V u ws last free deg hu du widths bound direct
    · exact peelPat_sound ih D V u ws last free deg hu du widths bound peeled

#print axioms peelPat_sound
#print axioms iterate_sound
end LeanCH.BR.ExtRestartPattern

