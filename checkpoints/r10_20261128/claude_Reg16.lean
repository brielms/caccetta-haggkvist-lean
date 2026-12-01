import checkpoints.r10_20261128.claude_Reg15
import checkpoints.laws_external_20261130.results.ext_retained_segment

/-!
# Registration 16: `ExtRetainedSegment.retained_segment(_strict)` in the climb (claude, 5 Dec)

Shape-free. For a prefix with `N := w_{k+1}` (exact), `U := w_1 + … + w_k`, next width `w_{k+2}`
(exact or the bound `last`), `t := r - w_{k+2}`: dead when `1 ≤ t`, `k + 2 ≤ q`, `N ≤ q`, and some
`2 ≤ d ≤ q` with `h := max 1 (N + d - r) ≤ N` satisfies
* `2d - 2 ≤ q` and `U + h + h(d - t) ≤ q d` (`retained_segment`, `CHdegAt q d` from `shen_degree`), or
* `3 ≤ d`, `2d - 1 ≤ q`, `U + h + h(d - t) ≤ q d + 1` and `U + h < q d + 1` (`retained_segment_strict`).
The least `h` and the largest `t` are the best choices (the order test is monotone in both).
`puncture D V u k = ⋃_{1 ≤ i ≤ k} bfs D V u i`, of size `U` (`puncture_card`).
`allPat16 = allPat15 || retPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-- The least admissible `h` of `retained_segment`. -/
def rsH (N d r : ℕ) : ℕ := max 1 (N + d - r)

theorem rsH_one (N d r : ℕ) : 1 ≤ rsH N d r := le_max_left _ _
theorem rsH_ge (N d r : ℕ) : N + d - r ≤ rsH N d r := le_max_right _ _

def RetP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range ws.length, k + 2 ≤ q ∧ slot ws last k ≤ q ∧ slot ws last (k + 1) + 1 ≤ r ∧
    ∃ d ∈ Icc 2 q, rsH (slot ws last k) d r ≤ slot ws last k ∧
      ((2 * d - 2 ≤ q ∧
          (∑ i ∈ range k, slot ws last i) + rsH (slot ws last k) d r +
            rsH (slot ws last k) d r * (d - (r - slot ws last (k + 1))) ≤ q * d) ∨
        (3 ≤ d ∧ 2 * d - 1 ≤ q ∧
          (∑ i ∈ range k, slot ws last i) + rsH (slot ws last k) d r +
            rsH (slot ws last k) d r * (d - (r - slot ws last (k + 1))) ≤ q * d + 1 ∧
          (∑ i ∈ range k, slot ws last i) + rsH (slot ws last k) d r < q * d + 1))

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RetP q r ws last) := by
  unfold RetP; infer_instance

def retPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (RetP q r ws last)

theorem retPat_sound (q r : ℕ) : SoundX q r (retPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, kq, nq, nx, d, dm, hN, hcase⟩ := of_decide_eq_true h
  rw [mem_range] at km
  rw [mem_Icc] at dm
  have cN : (bfs D V u (k + 1)).card = slot ws last k := by
    have := bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have c2 : (bfs D V u (k + 2)).card ≤ slot ws last (k + 1) := by
    have := bfs_card_le (D := D) (V := V) (u := u) exact bound (i := k + 2) (by omega) (by omega)
    rwa [show k + 2 - 1 = k + 1 by omega] at this
  have pc : (ExtMarkedPuncture.puncture D V u k).card = ∑ i ∈ range k, slot ws last i := by
    rw [ExtMarkedPuncture.puncture_card]
    simp only [bfs_ext_eq]
    exact sum_bfs_slot exact k (by omega)
  have ek1 : (ExtTightDipAndWindow.bfs D V u (k + 1)).card = slot ws last k := by rw [bfs_ext_eq]; exact cN
  have ek2 : (ExtTightDipAndWindow.bfs D V u (k + 2)).card ≤ slot ws last (k + 1) := by rw [bfs_ext_eq]; exact c2
  have h1 := rsH_one (slot ws last k) d r
  have h2 := rsH_ge (slot ws last k) d r
  rcases hcase with ⟨w2, ord⟩ | ⟨d3, w3, ord, sm⟩
  · obtain ⟨_, _, _, hr⟩ := ExtRetainedSegment.retained_segment (k := k) (h := rsH (slot ws last k) d r)
      (d := d) (t := r - slot ws last (k + 1)) free hu deg kq (by omega) (by omega) h1 (by omega)
      (by omega) (by omega) (by rw [pc]; exact ord) (ExtRetainedSegment.shen_degree (by omega) w2)
    omega
  · obtain ⟨_, _, _, hr⟩ := ExtRetainedSegment.retained_segment_strict (k := k) (h := rsH (slot ws last k) d r)
      (d := d) (t := r - slot ws last (k + 1)) free hu deg kq (by omega) (by omega) h1 (by omega)
      (by omega) (by omega) (by rw [pc]; exact ord) (by rw [pc]; exact sm) d3 w3
    omega

#print axioms retPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat16 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat15 q r ws l || ClaudeReg.retPat q r ws l

theorem allPat16_sound (q r : ℕ) : SoundX q r (allPat16 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat15_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.retPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat16_sound

end LeanCH.BR.ClaudeSweep2
