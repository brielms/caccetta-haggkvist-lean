import checkpoints.r10_20261128.claude_Reg17
import checkpoints.laws_external_20261130.results.ext_wide_after_return

/-!
# Registration 18: `ExtWideAfterReturn.wide_after_zero` (claude, 5 Dec)

The profile `(r, q+1, r-1, w_4 | next)` with `w_4 ≤ q + 1` and `next ≤ r - 2` is dead when `5 ≤ r ≤ q`.
On the diagonal: `[r, r+1, r-1, r+1 | ≤ r-2]`. `allPat18 = allPat17 || wideZeroPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

def WideZeroP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  4 ≤ ws.length ∧ 5 ≤ r ∧ r ≤ q ∧ slot ws last 0 = r ∧ slot ws last 1 = q + 1 ∧
    slot ws last 2 + 1 = r ∧ slot ws last 3 ≤ q + 1 ∧ slot ws last 4 + 2 ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideZeroP q r ws last) := by
  unfold WideZeroP; infer_instance

def wideZeroPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideZeroP q r ws last)

theorem wideZeroPat_sound (q r : ℕ) : SoundX q r (wideZeroPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨len, r5, rq, s1, s2, s3, s4, s5⟩ := of_decide_eq_true h
  have c1 : (bfs D V u 1).card = slot ws last 0 := bfs_card_eq exact (i := 1) le_rfl (by omega)
  have c2 : (bfs D V u 2).card = slot ws last 1 := bfs_card_eq exact (i := 2) (by omega) (by omega)
  have c3 : (bfs D V u 3).card = slot ws last 2 := bfs_card_eq exact (i := 3) (by omega) (by omega)
  have c4 : (bfs D V u 4).card = slot ws last 3 := bfs_card_eq exact (i := 4) (by omega) (by omega)
  have c5 : (bfs D V u 5).card ≤ slot ws last 4 := bfs_card_le exact bound (i := 5) (by omega) (by omega)
  obtain ⟨_, _, _, w⟩ := ExtWideAfterReturn.wide_after_zero free hu r5 rq deg
    (by rw [bfs_ext_eq]; omega) (by rw [bfs_ext_eq]; omega) (by rw [bfs_ext_eq]; omega)
    (by rw [bfs_ext_eq]; omega)
  rw [bfs_ext_eq] at w
  omega

#print axioms wideZeroPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat18 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat17 q r ws l || ClaudeReg.wideZeroPat q r ws l

theorem allPat18_sound (q r : ℕ) : SoundX q r (allPat18 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat17_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wideZeroPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat18_sound

end LeanCH.BR.ClaudeSweep2
