import checkpoints.r10_20261128.claude_Reg5
import checkpoints.laws_external_20261130.results.ext_lawS_b4_and_tri

/-!
# Registration 6: `lawS_b4_complete` (external, ext_lawS_b4_and_tri) in the climb (claude, 30 Nov)

Profile `(r^{k-2}, r+1, ≤ r, ≤ r-1)` impossible for `3 ≤ r`, `r + 1 ≤ q`, `3 ≤ k ≤ r`, `k + 1 ≤ q - q/2`
(`ExtLawSB4.lawS_b4_complete`: `r ≤ |L (k+1)|`). Extends `wideSPat` (lawS_one, `r + 2 ≤ q`) to `q = r + 1`.
`allPat6 = allPat5 || wideB4Pat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem lawS_b4_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : ExtLawSB4.WideH D V L q r k u) (mid : k + 1 ≤ q - q / 2) (ne : (L k).Nonempty)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ExtLawSB4.lawS_b4_complete H mid ne
  omega

#print axioms lawS_b4_no_dip

attribute [aesop safe forward (immediate := [H, mid, ne, dip]) (rule_sets := [CHGraphFamilies])] lawS_b4_no_dip

def WideB4P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 3 ≤ k ∧ k ≤ r ∧ k + 1 ≤ q - q / 2 ∧ (∀ i ∈ range (k - 2), slot ws last i = r) ∧
    slot ws last (k - 2) = r + 1 ∧ 1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) ≤ r ∧
    slot ws last k + 1 ≤ r ∧ 3 ≤ r ∧ r + 1 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideB4P q r ws last) := by
  unfold WideB4P; infer_instance

def wideB4Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideB4P q r ws last)

theorem wideB4Pat_sound (q r : ℕ) : SoundX q r (wideB4Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, kr, mid, run, wide, ne1, nar, dip, r3, q1⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : (bfs D V u (k - 1)).card = slot ws last (k - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k - 1) (by omega) (by omega)]
    congr 1
  have H : ExtLawSB4.WideH D V (bfs D V u) q r k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, rq := q1, k3 := k3, kr := kr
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
  exact lawS_b4_no_dip H mid (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms wideB4Pat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat6 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat5 q r ws l || ClaudeReg.wideB4Pat q r ws l

theorem allPat6_sound (q r : ℕ) : SoundX q r (allPat6 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat5_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wideB4Pat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat6_sound

def row6 (q r : ℕ) : String :=
  let n := floorsWith allPat5 q r
  let m := floorsWith allPat6 q r
  s!"q={q} r={r} qr={q*r} allPat5={ShapeClimbMono.boundOf q r n} +lawS_b4={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
