import checkpoints.r10_20261128.claude_Reg16
import checkpoints.laws_external_20261130.results.ext_floor_depth

/-!
# Registration 17: `ExtFloorDepth.floor_to_depth` as a floor pattern (claude, 5 Dec)

Shape-free and `next`-free. A prefix `(w_1..w_n | ≤ last)` is dead when for some `j ≤ n + 1`
(`w_{n+1}` read as `last`) the cumulative sum `w_1 + … + w_j < r j`, and some `d` with `2 ≤ d ≤ r ≤ q`,
`2d - 5 ≤ q` (since ext_floor_depth of 30 Nov 01:28; was `2d - 2`), `2r - 1 ≤ d²` has `j ≤ depth q r d = min q (2 + d(q - d)/r)`.
`allPat17 = allPat16 || floorPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-- Prefix sums of the climb layers are bounded by the slot sums, up to one past the exact prefix. -/
theorem sum_bfs_le_slot {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ} {last : ℕ}
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) :
    ∀ j, j ≤ ws.length + 1 → ∑ i ∈ Icc 1 j, (bfs D V u i).card ≤ ∑ i ∈ range j, slot ws last i := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    have := bfs_card_le (D := D) (V := V) (u := u) exact bound (i := j + 1) (by omega) hj
    rw [Nat.add_sub_cancel] at this
    exact Nat.add_le_add (ih (by omega)) this

def FloorP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ j ∈ range (ws.length + 2), (∑ i ∈ range j, slot ws last i) < r * j ∧
    ∃ d ∈ Icc 2 r, r ≤ q ∧ 2 * d - 5 ≤ q ∧ 2 * r - 1 ≤ d * d ∧ j ≤ ExtFloorDepth.depth q r d

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (FloorP q r ws last) := by
  unfold FloorP ExtFloorDepth.depth; infer_instance

def floorPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (FloorP q r ws last)

theorem floorPat_sound (q r : ℕ) : SoundX q r (floorPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨j, jm, lt, d, dm, rq, w, sq, hj⟩ := of_decide_eq_true h
  rw [mem_range] at jm
  rw [mem_Icc] at dm
  have fl := ExtFloorDepth.floor_to_depth free hu deg dm.1 dm.2 rq w sq hj
  simp only [bfs_ext_eq] at fl
  have le := sum_bfs_le_slot exact bound j (by omega)
  exact absurd ((fl.trans le).trans_lt lt) (lt_irrefl _)

#print axioms floorPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat17 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat16 q r ws l || ClaudeReg.floorPat q r ws l

theorem allPat17_sound (q r : ℕ) : SoundX q r (allPat17 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat16_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.floorPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat17_sound

end LeanCH.BR.ClaudeSweep2
