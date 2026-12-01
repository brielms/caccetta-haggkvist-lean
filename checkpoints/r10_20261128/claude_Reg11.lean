import checkpoints.r10_20261128.claude_Reg10
import checkpoints.laws_external_20261130.results.ext_weighted_cs_hx

/-!
# Registration 11: `hx_weighted_no_dip` (external, ext_weighted_cs_hx) in the climb (claude, 1 Dec)

Shape-free: prefix `w_1..w_k` (`w_k ≥ 1`), next `≤ r - t - 1`, dead when some `1 ≤ m ≤ 12`, `p < 2m` and
`M := ⌈2m(t+2)/(2m-p)⌉ - 1 ≤ r` give `2m(t+2) ≤ (2m-p)(M+1)`, `p·w_k ≤ 2m(r-M+1)`,
`2m·W_k < m·q·(t+2) + p·W_{k-1}` (`ExtWeightedCS.hx_weighted_no_dip`). The smallest admissible `M` is
the best one for the second condition, so `M` is computed, not searched. `allPat11 = allPat10 || hxwPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtWeightedCS.hx_weighted_no_dip

/-- `⌈2m(t+2)/(2m-p)⌉ - 1`. -/
def mMin (m p t : ℕ) : ℕ := (2 * m * (t + 2) + (2 * m - p) - 1) / (2 * m - p) - 1

def HXWP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 1 ≤ k ∧ k + 1 ≤ q ∧ 1 ≤ slot ws last (k - 1) ∧
    ∃ t ∈ range r, slot ws last k + t + 1 ≤ r ∧ ∃ m ∈ range 13, 1 ≤ m ∧ ∃ p ∈ range (2 * m),
      mMin m p t ≤ r ∧ 2 * m * (t + 2) ≤ (2 * m - p) * (mMin m p t + 1) ∧
      p * slot ws last (k - 1) ≤ 2 * m * (r - mMin m p t + 1) ∧
      2 * m * (∑ i ∈ range k, slot ws last i) < m * q * (t + 2) + p * (∑ i ∈ range (k - 1), slot ws last i)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (HXWP q r ws last) := by
  unfold HXWP; infer_instance

def hxwPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (HXWP q r ws last)

theorem hxwPat_sound (q r : ℕ) : SoundX q r (hxwPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k1, kq, ne1, t, tm, dip, m, -, m1, p, pm, Mr, hB1, hB2, hwin⟩ := of_decide_eq_true h
  rw [mem_range] at km tm pm
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have sk := sum_bfs_slot (last := last) exact k (by omega)
  have sk1 := sum_bfs_slot (last := last) exact (k - 1) (by omega)
  exact ExtWeightedCS.hx_weighted_no_dip free (bfs_sub hu) k1 kq (by omega) Mr m1 (by omega) hB1
    (by rw [ck]; exact hB2) (fun i _ => bfs_depth i) bfs_disj (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 ik => bfs_step free hu i i1 (by omega)) (card_pos.mp (by rw [ck]; omega))
    (by rw [sk, sk1]; exact hwin)
    ((Nat.add_le_add_right (Nat.add_le_add_right
      (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) t) 1).trans dip)

#print axioms hxwPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat11 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat10 q r ws l || ClaudeReg.hxwPat q r ws l

theorem allPat11_sound (q r : ℕ) : SoundX q r (allPat11 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat10_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.hxwPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat11_sound

/-- Bounds with allPat4 (Reg1–4), allPat9 (+ Reg5–9), allPat10 (+ cvS_unit), allPat11 (+ hx_weighted). -/
def row11 (q r : ℕ) : String :=
  let a := floorsWith allPat4 q r
  let b := floorsWith allPat9 q r
  let c := floorsWith allPat10 q r
  let d := floorsWith allPat11 q r
  s!"q={q} r={r} qr={q*r} all4={ShapeClimbMono.boundOf q r a} all9={ShapeClimbMono.boundOf q r b} all10={ShapeClimbMono.boundOf q r c} all11={ShapeClimbMono.boundOf q r d} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r d} floors={d} moved9={moved a b} moved10={moved b c} moved11={moved c d}"

end LeanCH.BR.ClaudeSweep2
