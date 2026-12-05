import checkpoints.r10_20261128.claude_Reg6
import checkpoints.r10_20261128.claude_LawS4m

/-!
# Registration 7: `lawS_C_slack3` (claude_LawS4) in the climb (claude, 30 Nov)

Profile `(r^{m-2}, r+1, r+1, ≤ r, ≤ r-1)` impossible for `3 ≤ r`, `r + 3 ≤ q`, `3 ≤ m ≤ r`
(`ClaudeLawS2.lawS_C_slack3`: `r ≤ |L (m+2)|`), over the bfs bridge. Also `lawS_C_slack2` (`r + 2 ≤ q`, `2(r+1) ≤ (r-m-1)(r-m)`). `allPat7 = allPat6 || wideCPat || wideC2Pat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem lawS_C_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}
    (H : ClaudeLawS2.WideC D V L q r m u) (q3 : r + 3 ≤ q) (ne : (L (m + 1)).Nonempty)
    (dip : (L (m + 2)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS2.lawS_C_slack3 H q3 ne
  omega

#print axioms lawS_C_no_dip

attribute [aesop safe forward (immediate := [H, q3, ne, dip]) (rule_sets := [CHGraphFamilies])] lawS_C_no_dip

/-- Slots `r` on `0 … m-3`, slots `m-2`, `m-1` equal to `r+1`, `1 ≤` slot `m ≤ r`, slot `m+1 ≤ r-1`;
`3 ≤ m ≤ r`, `m < |ws|`, `3 ≤ r`, `r + 3 ≤ q`. -/
def WideCP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ m ∈ range ws.length, 3 ≤ m ∧ m ≤ r ∧ (∀ i ∈ range (m - 2), slot ws last i = r) ∧
    slot ws last (m - 2) = r + 1 ∧ slot ws last (m - 1) = r + 1 ∧ 1 ≤ slot ws last m ∧
    slot ws last m ≤ r ∧ slot ws last (m + 1) + 1 ≤ r ∧ 3 ≤ r ∧ r + 3 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideCP q r ws last) := by
  unfold WideCP; infer_instance

def wideCPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideCP q r ws last)

theorem wideCPat_sound (q r : ℕ) : SoundX q r (wideCPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨m, mm, m3, mr, run, wU, wW, ne1, nar, dip, r3, q3⟩ := of_decide_eq_true h
  rw [mem_range] at mm
  have cN : (bfs D V u (m + 1)).card = slot ws last m :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := m + 1) (by omega) (by omega)
  have cW : (bfs D V u m).card = slot ws last (m - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := m) (by omega) (by omega)
  have cU : (bfs D V u (m - 1)).card = slot ws last (m - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := m - 1) (by omega) (by omega)]
    congr 1
  have HU : ClaudeLawS2.WideU D V (bfs D V u) q r m u :=
    { free := free, sub := bfs_sub hu, r3 := r3, rq := by omega, k3 := m3, kr := mr
      depth := fun i _ => bfs_depth i
      size := fun i i1 ik => by
        rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega))
      wide := by rw [cU, wU]
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      predW := fun c cm => by
        have := bfs_pred free (by omega) hu (m - 1) (by omega) c cm
        rwa [show m - 1 - 1 = m - 2 by omega] at this
      predN := bfs_pred free (by omega) hu m (by omega)
      disj := bfs_disj _ _ (by omega) }
  have H : ClaudeLawS2.WideC D V (bfs D V u) q r m u :=
    { toWideU := HU, q2 := by omega
      wideW := by rw [cW, wW]
      narrowN := by rw [cN]; exact nar
      depthN := bfs_depth (m + 1)
      quotaN := fun v hv => deg v (bfs_sub hu (m + 1) hv)
      stepN := bfs_step free hu (m + 1) (by omega) (by omega)
      predT := fun z zm => by
        have := bfs_pred free (by omega) hu (m + 1) (by omega) z zm
        rwa [show m + 1 - 1 = m by omega] at this
      disjT := bfs_disj _ _ (by omega) }
  exact lawS_C_no_dip H q3 (card_pos.mp (by rw [cN]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := m + 2) (by omega) (by omega)) 1).trans dip)

#print axioms wideCPat_sound


theorem lawS_C2_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}
    (H : ClaudeLawS2.WideC D V L q r m u) (hR : 2 * (r + 1) ≤ (r - m - 1) * (r - m)) (ne : (L (m + 1)).Nonempty)
    (dip : (L (m + 2)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS2.lawS_C_slack2 H hR ne
  omega

#print axioms lawS_C2_no_dip

attribute [aesop safe forward (immediate := [H, hR, ne, dip]) (rule_sets := [CHGraphFamilies])] lawS_C2_no_dip

/-- Slots `r` on `0 … m-3`, slots `m-2`, `m-1` equal to `r+1`, `1 ≤` slot `m ≤ r`, slot `m+1 ≤ r-1`;
`3 ≤ m ≤ r`, `m < |ws|`, `3 ≤ r`, `r + 2 ≤ q`, `2(r+1) ≤ (r-m-1)(r-m)`. -/
def WideC2P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ m ∈ range ws.length, 3 ≤ m ∧ m ≤ r ∧ (∀ i ∈ range (m - 2), slot ws last i = r) ∧
    slot ws last (m - 2) = r + 1 ∧ slot ws last (m - 1) = r + 1 ∧ 1 ≤ slot ws last m ∧
    slot ws last m ≤ r ∧ slot ws last (m + 1) + 1 ≤ r ∧ 3 ≤ r ∧ r + 2 ≤ q ∧ 2 * (r + 1) ≤ (r - m - 1) * (r - m)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideC2P q r ws last) := by
  unfold WideC2P; infer_instance

def wideC2Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideC2P q r ws last)

theorem wideC2Pat_sound (q r : ℕ) : SoundX q r (wideC2Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨m, mm, m3, mr, run, wU, wW, ne1, nar, dip, r3, q2, hR⟩ := of_decide_eq_true h
  rw [mem_range] at mm
  have cN : (bfs D V u (m + 1)).card = slot ws last m :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := m + 1) (by omega) (by omega)
  have cW : (bfs D V u m).card = slot ws last (m - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := m) (by omega) (by omega)
  have cU : (bfs D V u (m - 1)).card = slot ws last (m - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := m - 1) (by omega) (by omega)]
    congr 1
  have HU : ClaudeLawS2.WideU D V (bfs D V u) q r m u :=
    { free := free, sub := bfs_sub hu, r3 := r3, rq := by omega, k3 := m3, kr := mr
      depth := fun i _ => bfs_depth i
      size := fun i i1 ik => by
        rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega))
      wide := by rw [cU, wU]
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      predW := fun c cm => by
        have := bfs_pred free (by omega) hu (m - 1) (by omega) c cm
        rwa [show m - 1 - 1 = m - 2 by omega] at this
      predN := bfs_pred free (by omega) hu m (by omega)
      disj := bfs_disj _ _ (by omega) }
  have H : ClaudeLawS2.WideC D V (bfs D V u) q r m u :=
    { toWideU := HU, q2 := by omega
      wideW := by rw [cW, wW]
      narrowN := by rw [cN]; exact nar
      depthN := bfs_depth (m + 1)
      quotaN := fun v hv => deg v (bfs_sub hu (m + 1) hv)
      stepN := bfs_step free hu (m + 1) (by omega) (by omega)
      predT := fun z zm => by
        have := bfs_pred free (by omega) hu (m + 1) (by omega) z zm
        rwa [show m + 1 - 1 = m by omega] at this
      disjT := bfs_disj _ _ (by omega) }
  exact lawS_C2_no_dip H hR (card_pos.mp (by rw [cN]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := m + 2) (by omega) (by omega)) 1).trans dip)

#print axioms wideC2Pat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat7 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat6 q r ws l || ClaudeReg.wideCPat q r ws l || ClaudeReg.wideC2Pat q r ws l

theorem allPat7_sound (q r : ℕ) : SoundX q r (allPat7 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact allPat6_sound q r D V u ws last free deg hu root exact bound h
    · exact ClaudeReg.wideCPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wideC2Pat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat7_sound

def row7 (q r : ℕ) : String :=
  let n := floorsWith allPat6 q r
  let m := floorsWith allPat7 q r
  s!"q={q} r={r} qr={q*r} allPat6={ShapeClimbMono.boundOf q r n} +lawS_C={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
