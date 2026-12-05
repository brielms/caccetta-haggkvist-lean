import checkpoints.r10_20261128.claude_Reg4
import checkpoints.r10_20261128.claude_LawS2

/-!
# Registration 5: `lawS_a2_slack3` (claude_LawS3) in the climb (claude, 30 Nov)

Profile `(r^{k-2}, r+a, ≤ r, ≤ r-1)` impossible for `a ≤ 2`, `4 ≤ r`, `r + 3 ≤ q`, `3 ≤ k ≤ r`
(`ClaudeLawS2.lawS_a2_slack3`: `r ≤ |L (k+1)|`), over the bfs bridge. Also `lawS_a2_tight`: `(r^{k-2}, r+2, ≤ r, ≤ r-1)` impossible for `8 ≤ r`, `r + 2 ≤ q`, `3k + 3 ≤ 2r`.
`allPat5 = allPat4 || wideA2Pat || wideA2TPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-- **Law S, excess ≤ 2 below the top, slack 3**, profile form. -/
theorem lawS_a2_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u a : ℕ}
    (H : ClaudeLawS2.WideA D V L q r k u a) (a2 : a ≤ 2) (q3 : r + 3 ≤ q) (r4 : 4 ≤ r)
    (ne : (L k).Nonempty) (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS2.lawS_a2_slack3 H a2 q3 r4 ne
  omega

#print axioms lawS_a2_no_dip

attribute [aesop safe forward (immediate := [H, a2, q3, r4, ne, dip]) (rule_sets := [CHGraphFamilies])] lawS_a2_no_dip

/-- Slots `r` on `0 … k-3`, `r ≤` slot `k-2 ≤ r+2`, `1 ≤` slot `k-1 ≤ r`, slot `k ≤ r-1`;
`3 ≤ k ≤ min r |ws|`, `4 ≤ r`, `r + 3 ≤ q`. -/
def WideA2P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 3 ≤ k ∧ k ≤ r ∧ (∀ i ∈ range (k - 2), slot ws last i = r) ∧
    r ≤ slot ws last (k - 2) ∧ slot ws last (k - 2) ≤ r + 2 ∧ 1 ≤ slot ws last (k - 1) ∧
    slot ws last (k - 1) ≤ r ∧ slot ws last k + 1 ≤ r ∧ 4 ≤ r ∧ r + 3 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideA2P q r ws last) := by
  unfold WideA2P; infer_instance

def wideA2Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideA2P q r ws last)

theorem wideA2Pat_sound (q r : ℕ) : SoundX q r (wideA2Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, kr, run, wlo, whi, ne1, nar, dip, r4, q3⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : (bfs D V u (k - 1)).card = slot ws last (k - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k - 1) (by omega) (by omega)]
    congr 1
  have H : ClaudeLawS2.WideA D V (bfs D V u) q r k u (slot ws last (k - 2) - r) :=
    { free := free, sub := bfs_sub hu, r3 := by omega, rq := by omega, k3 := k3, kr := kr
      depth := fun i _ => bfs_depth i
      size := fun i i1 ik => by
        rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega))
      wide := by rw [cw]; omega
      narrow := by rw [ck]; exact nar
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      predW := fun c cm => by
        have := bfs_pred free (by omega) hu (k - 1) (by omega) c cm
        rwa [show k - 1 - 1 = k - 2 by omega] at this
      predN := bfs_pred free (by omega) hu k (by omega)
      disj := bfs_disj _ _ (by omega) }
  exact lawS_a2_no_dip H (by omega) q3 r4 (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms wideA2Pat_sound

theorem lawS_a2_tight_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : ClaudeLawS2.WideA D V L q r k u 2) (q2 : r + 2 ≤ q) (hk : 3 * k + 3 ≤ 2 * r) (r8 : 8 ≤ r)
    (ne : (L k).Nonempty) (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS2.lawS_a2_tight H q2 hk r8 ne
  omega

#print axioms lawS_a2_tight_no_dip

attribute [aesop safe forward (immediate := [H, q2, hk, r8, ne, dip]) (rule_sets := [CHGraphFamilies])] lawS_a2_tight_no_dip

/-- Slots `r` on `0 … k-3`, slot `k-2 = r+2`, `1 ≤` slot `k-1 ≤ r`, slot `k ≤ r-1`;
`3 ≤ k ≤ |ws|`, `3k + 3 ≤ 2r`, `8 ≤ r`, `r + 2 ≤ q`. -/
def WideA2TP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 3 ≤ k ∧ 3 * k + 3 ≤ 2 * r ∧ (∀ i ∈ range (k - 2), slot ws last i = r) ∧
    slot ws last (k - 2) = r + 2 ∧ 1 ≤ slot ws last (k - 1) ∧
    slot ws last (k - 1) ≤ r ∧ slot ws last k + 1 ≤ r ∧ 8 ≤ r ∧ r + 2 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideA2TP q r ws last) := by
  unfold WideA2TP; infer_instance

def wideA2TPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideA2TP q r ws last)

theorem wideA2TPat_sound (q r : ℕ) : SoundX q r (wideA2TPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, hk, run, wide, ne1, nar, dip, r8, q2⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : (bfs D V u (k - 1)).card = slot ws last (k - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k - 1) (by omega) (by omega)]
    congr 1
  have H : ClaudeLawS2.WideA D V (bfs D V u) q r k u 2 :=
    { free := free, sub := bfs_sub hu, r3 := by omega, rq := by omega, k3 := k3, kr := by omega
      depth := fun i _ => bfs_depth i
      size := fun i i1 ik => by
        rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega))
      wide := by rw [cw, wide]
      narrow := by rw [ck]; exact nar
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      predW := fun c cm => by
        have := bfs_pred free (by omega) hu (k - 1) (by omega) c cm
        rwa [show k - 1 - 1 = k - 2 by omega] at this
      predN := bfs_pred free (by omega) hu k (by omega)
      disj := bfs_disj _ _ (by omega) }
  exact lawS_a2_tight_no_dip H q2 hk r8 (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms wideA2TPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat5 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat4 q r ws l || ClaudeReg.wideA2Pat q r ws l || ClaudeReg.wideA2TPat q r ws l

theorem allPat5_sound (q r : ℕ) : SoundX q r (allPat5 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact allPat4_sound q r D V u ws last free deg hu root exact bound h
    · exact ClaudeReg.wideA2Pat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wideA2TPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat5_sound

def row5 (q r : ℕ) : String :=
  let n := floorsWith allPat4 q r
  let m := floorsWith allPat5 q r
  s!"q={q} r={r} qr={q*r} allPat4={ShapeClimbMono.boundOf q r n} +lawS_a2(slack3,tight)={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
