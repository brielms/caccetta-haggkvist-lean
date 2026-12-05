import checkpoints.r10_20261128.claude_Reg14
import checkpoints.laws_external_20261130.results.ext_fourth_dip

/-!
# Registration 15: `ExtFourthDip.fourth_dip_leak` (ext_fourth_dip) in the climb (claude, 5 Dec)

Stated on true BFS layers (`ExtTightDipAndWindow.bfs`, the same definition as `ClaudeReg.bfs`) with
whole-graph minimum out-degree `r`, which is exactly what the climb supplies.

Profile law: `(w_1, w_2, w_3, w_4, … | next)` with `b := (w_1 + w_2 + w_3) - 3r` (truncated) is dead when
`5 ≤ r ≤ q`, `2r ≤ w_1 + w_2`, `1 ≤ w_4`, `w_4 + 2 ≤ r`, and for some `1 ≤ t ≤ r` with
`a := b + 1 + (3 - t) - 3` (the least `a` with `b + 1 + (3 - t) ≤ a + 3`; for `t ≤ 3` it is
`max(0, b + 1 - t)`): `(3r + a + 3)(a + 2) < 2r(r - 3)` and `w_5 + t ≤ r` (`w_5` the next width, exact or
the bound `last`). `t = 1` is `fourth_dip_clean`. `allPat15 = allPat14 || fourDipPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem bfs_ext_eq {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (i : ℕ) :
    ExtTightDipAndWindow.bfs D V u i = bfs D V u i := by
  unfold ExtTightDipAndWindow.bfs bfs; split_ifs <;> rfl

/-- The least admissible `a` of `fourth_dip_leak`. -/
def fdA (b t : ℕ) : ℕ := b + 1 + (3 - t) - 3

theorem fourth_dip_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r b t u : ℕ}
    (hr : 5 ≤ r) (rq : r ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (lower : 2 * r ≤ (bfs D V u 1).card + (bfs D V u 2).card)
    (upper : (bfs D V u 1).card + (bfs D V u 2).card + (bfs D V u 3).card ≤ 3 * r + b)
    (dip4 : (bfs D V u 4).card + 2 ≤ r) (ne : (bfs D V u 4).Nonempty)
    (tpos : 1 ≤ t) (threshold : (3 * r + fdA b t + 3) * (fdA b t + 2) < (2 * r) * (r - 3))
    (dip : (bfs D V u 5).card + t ≤ r) : False := by
  simp only [← bfs_ext_eq] at lower upper dip4 ne dip
  obtain ⟨_, _, _, h⟩ := ExtFourthDip.fourth_dip_leak (a := fdA b t) hr rq free hu deg lower upper dip4 ne
    tpos (by unfold fdA; omega) threshold
  omega

#print axioms fourth_dip_no_dip

attribute [aesop safe forward (immediate := [hr, rq, free, hu, deg, lower, upper, dip4, ne, tpos, threshold, dip]) (rule_sets := [CHGraphFamilies])] fourth_dip_no_dip

def FourDipP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  4 ≤ ws.length ∧ 5 ≤ r ∧ r ≤ q ∧ 2*r ≤ slot ws last 0 + slot ws last 1 ∧
    1 ≤ slot ws last 3 ∧ slot ws last 3 + 2 ≤ r ∧
    ∃ t ∈ Icc 1 r, slot ws last 4 + t ≤ r ∧
      (3*r + fdA (slot ws last 0 + slot ws last 1 + slot ws last 2 - 3*r) t + 3) *
        (fdA (slot ws last 0 + slot ws last 1 + slot ws last 2 - 3*r) t + 2) < (2*r)*(r-3)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (FourDipP q r ws last) := by
  unfold FourDipP; infer_instance

def fourDipPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (FourDipP q r ws last)

theorem fourDipPat_sound (q r : ℕ) : SoundX q r (fourDipPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨len, r5, rq, low, w4, d4, t, tm, dip, thr⟩ := of_decide_eq_true h
  rw [mem_Icc] at tm
  have c1 : (bfs D V u 1).card = slot ws last 0 := bfs_card_eq exact (i := 1) le_rfl (by omega)
  have c2 : (bfs D V u 2).card = slot ws last 1 := bfs_card_eq exact (i := 2) (by omega) (by omega)
  have c3 : (bfs D V u 3).card = slot ws last 2 := bfs_card_eq exact (i := 3) (by omega) (by omega)
  have c4 : (bfs D V u 4).card = slot ws last 3 := bfs_card_eq exact (i := 4) (by omega) (by omega)
  have c5 : (bfs D V u 5).card ≤ slot ws last 4 := bfs_card_le exact bound (i := 5) (by omega) (by omega)
  exact fourth_dip_no_dip (b := slot ws last 0 + slot ws last 1 + slot ws last 2 - 3*r) (t := t)
    r5 rq free hu deg (by omega) (by omega) (by omega) (card_pos.mp (by omega)) tm.1 thr (by omega)

#print axioms fourDipPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat15 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat14 q r ws l || ClaudeReg.fourDipPat q r ws l

theorem allPat15_sound (q r : ℕ) : SoundX q r (allPat15 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat14_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.fourDipPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat15_sound

end LeanCH.BR.ClaudeSweep2
