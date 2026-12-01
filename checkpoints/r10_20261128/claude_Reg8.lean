import checkpoints.r10_20261128.claude_Reg7
import checkpoints.laws_external_20261130.results.ext_lawS_a1_wide_top2
import checkpoints.laws_external_20261130.results.ext_lawS_b3_wide_flat

/-!
# Registration 8: `wide_top_q1_no_dip` and `b3_wide_flat_no_dip` (external) in the climb (claude, 30 Nov)

* `wideTopQ1Pat`: `(r^{k-1}, ≤ q+1 | ≤ r-2)` dead for `4 ≤ r`, `r + 1 ≤ q`, `2 ≤ k`, `k + 2 ≤ q`
  (`ExtLawSA1WideTop2.wide_top_q1_no_dip`).
* `b3Pat`: `(r^{m-1}, r+1, r^{k-m-1}, 1..r | ≤ r-1)` dead for `3 ≤ r`, `r + 2 ≤ q`, `2 ≤ m < k < q`,
  `m + 1 ≤ r`, `k ≤ r`, `2r ≤ (r-k+1)(r-k+2)` (`ExtLawSB3.b3_wide_flat_no_dip`).

`allPat8 = allPat7 || wideTopQ1Pat || b3Pat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtLawSA1WideTop2.wide_top_q1_no_dip
attribute [aesop safe forward (immediate := [H, kr, htri, ne, dip]) (rule_sets := [CHGraphFamilies])] ExtLawSB3.b3_wide_flat_no_dip

def WideTopQ1P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k + 2 ≤ q ∧ (∀ i ∈ range (k - 1), slot ws last i = r) ∧
    slot ws last (k - 1) ≤ q + 1 ∧ slot ws last k + 2 ≤ r ∧ 4 ≤ r ∧ r + 1 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideTopQ1P q r ws last) := by
  unfold WideTopQ1P; infer_instance

def wideTopQ1Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideTopQ1P q r ws last)

theorem wideTopQ1Pat_sound (q r : ℕ) : SoundX q r (wideTopQ1Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k2, kq, run, wide, dip, r4, q1⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  exact ExtLawSA1WideTop2.wide_top_q1_no_dip (bfs D V u) free (bfs_sub hu) r4 q1 k2 kq
    (fun i _ => bfs_depth i)
    (fun i i1 ik => by
      rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega)))
    (by rw [ck]; exact wide) (bfs_disj _ _ (by omega))
    (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (bfs_pred free (by omega) hu k (by omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 2).trans dip)

#print axioms wideTopQ1Pat_sound

def B3P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), ∃ m ∈ range k, 2 ≤ m ∧ k < q ∧ m + 1 ≤ r ∧ k ≤ r ∧
    2 * r ≤ (r - k + 1) * (r - k + 2) ∧
    (∀ i ∈ range (m - 1), slot ws last i = r) ∧ slot ws last (m - 1) = r + 1 ∧
    (∀ i ∈ range (k - 1), m ≤ i → slot ws last i = r) ∧
    1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) ≤ r ∧ slot ws last k + 1 ≤ r ∧ 3 ≤ r ∧ r + 2 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (B3P q r ws last) := by
  unfold B3P; infer_instance

def b3Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (B3P q r ws last)

theorem b3Pat_sound (q r : ℕ) : SoundX q r (b3Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, m, mk, m2, kq, mr, kr, htri, below, wideM, above, ne1, nar, dip, r3, q2⟩ :=
    of_decide_eq_true h
  rw [mem_range] at km mk
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have H : ExtLawSB3.WideFlatH D V (bfs D V u) q r m k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, rq := q2, m2 := m2, mltk := mk, kq := kq, mr := mr
      depth := fun i _ => bfs_depth i
      sizeBelow := fun i i1 im => by
        rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact below (i - 1) (mem_range.mpr (by omega))
      wideM := by
        rw [bfs_card_eq (last := last) exact (i := m) (by omega) (by omega)]; exact wideM
      sizeAbove := fun i mi ik => by
        rw [bfs_card_eq (last := last) exact (i := i) (by omega) (by omega)]
        exact above (i - 1) (mem_range.mpr (by omega)) (by omega)
      narrow := by rw [ck]; exact nar
      disj := bfs_disj
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      pred := fun i mi ik => bfs_pred free (by omega) hu i (by omega) }
  exact ExtLawSB3.b3_wide_flat_no_dip H kr htri (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms b3Pat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat8 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat7 q r ws l || ClaudeReg.wideTopQ1Pat q r ws l || ClaudeReg.b3Pat q r ws l

theorem allPat8_sound (q r : ℕ) : SoundX q r (allPat8 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact allPat7_sound q r D V u ws last free deg hu root exact bound h
    · exact ClaudeReg.wideTopQ1Pat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.b3Pat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat8_sound

def row8 (q r : ℕ) : String :=
  let n := floorsWith allPat4 q r
  let m := floorsWith allPat8 q r
  s!"q={q} r={r} qr={q*r} allPat4={ShapeClimbMono.boundOf q r n} all8={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
