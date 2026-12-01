import checkpoints.r10_20261128.claude_Reg19
import checkpoints.laws_external_20261130.results.ext_interior_centre

/-!
# Registration 20: the shell-shortage half of `ExtResidualFloor.WidthCut` (claude, 30 Nov)

`ExtInteriorCentre.shell_shortage_cut`: at an exact layer `i` (`1 ≤ i`, `i + 2 ≤ q`) with
`layerBound q r w i < w_i` and some `d ∈ certifiedDegrees q r` with `w_i ≤ q d`, the next width satisfies
`r < w_{i+1} + d`. As a pattern: dead when `w_{i+1} + d ≤ r` (`w_{i+1}` exact or the bound `last`).
This is the second disjunct of `WidthCut` (`cut_sound`), read at every layer of the prefix. The first
(centre) disjunct goes through `ClaudeDeep.nbL3`, whose double recursion is too slow for the climb, so it is
not registered. `layerBound` only reads widths `w 1 … w i` (`layerBound_congr`).
`allPat20 = allPat19 || shellPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem layerBound_congr {q r l : ℕ} {w w' : ℕ → ℕ} (h : ∀ n, 1 ≤ n → n ≤ l → w n = w' n) :
    ExtLayerTailBounds.layerBound q r w l = ExtLayerTailBounds.layerBound q r w' l := by
  unfold ExtLayerTailBounds.layerBound
  by_cases l1 : l ≤ 1
  · simp [l1]
  have s : ∑ n ∈ Icc 1 (l-2), w n = ∑ n ∈ Icc 1 (l-2), w' n :=
    sum_congr rfl (fun n hn => h n (mem_Icc.mp hn).1 (by have := (mem_Icc.mp hn).2; omega))
  have f1 : (Icc 1 (l-2)).filter (fun n => w n ≠ r) = (Icc 1 (l-2)).filter (fun n => w' n ≠ r) :=
    filter_congr (fun n hn => by rw [h n (mem_Icc.mp hn).1 (by have := (mem_Icc.mp hn).2; omega)])
  have f2 : (Icc 1 l).filter (fun n => w n ≠ r) = (Icc 1 l).filter (fun n => w' n ≠ r) :=
    filter_congr (fun n hn => by rw [h n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2])
  have a1 : w (l-1) = w' (l-1) := h _ (by omega) (by omega)
  have a2 : w l = w' l := h _ (by omega) le_rfl
  simp only [l1, ite_false, s, f1, f2, a1, a2]

/-- Widths read from the slots: `wOf ws last l = w_l`. -/
def wOf (ws : List ℕ) (last : ℕ) (l : ℕ) : ℕ := slot ws last (l - 1)

def ShellP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  3 ≤ r ∧ r ≤ q ∧ ∃ i ∈ range (ws.length + 1), 1 ≤ i ∧ i + 2 ≤ q ∧
    ExtLayerTailBounds.layerBound q r (wOf ws last) i < slot ws last (i - 1) ∧
    ∃ d ∈ ExtTailVector.certifiedDegrees q r, slot ws last (i - 1) ≤ q * d ∧ slot ws last i + d ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (ShellP q r ws last) := by
  unfold ShellP; infer_instance

def shellPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (ShellP q r ws last)

theorem shellPat_sound (q r : ℕ) : SoundX q r (shellPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r3, rq, i, im, i1, iq, proper, d, dc, order, short⟩ := of_decide_eq_true h
  rw [mem_range] at im
  have ci : (ExtTightDipAndWindow.bfs D V u i).card = slot ws last (i - 1) := by
    have := r19_eq (last := last) exact (k := i - 1) (by omega)
    rwa [Nat.sub_add_cancel i1] at this
  have cn : (ExtTightDipAndWindow.bfs D V u (i + 1)).card ≤ slot ws last i := r19_le exact bound (k := i) (by omega)
  have lb : ExtLayerTailBounds.layerBound q r (fun l => (ExtTightDipAndWindow.bfs D V u l).card) i =
      ExtLayerTailBounds.layerBound q r (wOf ws last) i := by
    apply layerBound_congr
    intro n n1 ni
    have := r19_eq (last := last) exact (k := n - 1) (by omega)
    rw [Nat.sub_add_cancel n1] at this
    exact this
  have w := ExtInteriorCentre.shell_shortage_cut free hu deg r3 rq i1 iq dc (by rw [ci]; exact order)
    (by rw [lb, ci]; exact proper)
  omega

#print axioms shellPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat20 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat19 q r ws l || ClaudeReg.shellPat q r ws l

theorem allPat20_sound (q r : ℕ) : SoundX q r (allPat20 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat19_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.shellPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat20_sound

end LeanCH.BR.ClaudeSweep2
