
import checkpoints.r10_20261128.claude_Reg2

/-!
# Registration 3: `lawS_one` (claude_LawS) in the climb (claude, 30 Nov)

Profile `(r^{k-2}, r+1, ≤ r, ≤ r-1)` impossible for `3 ≤ r`, `r + 2 ≤ q`, `3 ≤ k ≤ r`
(`ClaudeLawS.lawS_one`), over the bfs bridge. `allPat3 = allPat2 || wideSPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-- **Law S, one unit-wide layer**, profile form. -/
theorem lawS_one_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : ClaudeLawS.WideH D V L q r k u) (q2 : r + 2 ≤ q) (ne : (L k).Nonempty)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS.lawS_one H q2 ne
  omega

#print axioms lawS_one_no_dip

attribute [aesop safe forward (immediate := [H, q2, ne, dip]) (rule_sets := [CHGraphFamilies])] lawS_one_no_dip

/-- Slots `r` on `0 … k-3`, slot `k-2 = r+1`, `1 ≤` slot `k-1 ≤ r`, slot `k ≤ r-1`;
`3 ≤ k ≤ min r |ws|`, `3 ≤ r`, `r + 2 ≤ q`. -/
def WideSP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 3 ≤ k ∧ k ≤ r ∧ (∀ i ∈ range (k - 2), slot ws last i = r) ∧
    slot ws last (k - 2) = r + 1 ∧ 1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) ≤ r ∧
    slot ws last k + 1 ≤ r ∧ 3 ≤ r ∧ r + 2 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideSP q r ws last) := by
  unfold WideSP; infer_instance

def wideSPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideSP q r ws last)

theorem wideSPat_sound (q r : ℕ) : SoundX q r (wideSPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, kr, run, wide, ne1, nar, dip, r3, q2⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : (bfs D V u (k - 1)).card = slot ws last (k - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k - 1) (by omega) (by omega)]
    congr 1
  have H : ClaudeLawS.WideH D V (bfs D V u) q r k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, rq := by omega, k3 := k3, kr := kr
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
  exact lawS_one_no_dip H q2 (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms wideSPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat3 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat2 q r ws l || ClaudeReg.wideSPat q r ws l

theorem allPat3_sound (q r : ℕ) : SoundX q r (allPat3 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat2_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wideSPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat3_sound

def row3 (q r : ℕ) : String :=
  let n := floorsWith allPat2 q r
  let m := floorsWith allPat3 q r
  s!"q={q} r={r} qr={q*r} allPat2={ShapeClimbMono.boundOf q r n} +lawS_one={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
