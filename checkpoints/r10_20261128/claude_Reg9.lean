import checkpoints.r10_20261128.claude_Reg8
import checkpoints.laws_external_20261130.results.ext_hx_chvatal_szemeredi
import checkpoints.laws_external_20261130.results.ext_lawS_b_nw_returns

/-!
# Registration 9: `hx_no_dip`, `hx_two_deg_no_dip`, `nw_floor_s2_no_dip` (external) in the climb (claude, 30 Nov)

* `hxPat`: any prefix `w_1..w_k` (`1 ≤ k`, `k + 1 ≤ q`, `w_k ≥ 1`) with next `≤ r - t - 1` is dead when
  `2 Σ w_i < (q+1)(t+2)` (`ExtHX.hx_no_dip`); `t` ranges over `t + 1 ≤ r`.
* `hx2Pat`: the two-degree form (`ExtHX.hx_two_deg_no_dip`), `1 ≤ d_in ≤ r`, `3 ≤ q`.
* `nwS2Pat`: `(r^{k-2}, q+1, 1..r-1 | ≤ r-1)` dead for `5 ≤ r`, `r + 2 ≤ q`, `3 ≤ k`, `k + 1 ≤ q`
  (`ExtLawSBNW.nw_floor_s2_no_dip`).

`allPat9 = allPat8 || hxPat || hx2Pat || nwS2Pat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtHX.hx_no_dip
attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtHX.hx_two_deg_no_dip
attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtLawSBNW.nw_floor_s2_no_dip

/-- Prefix sums of bfs widths in slot form. -/
theorem sum_bfs_slot {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ} {last : ℕ}
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0) :
    ∀ k, k ≤ ws.length → ∑ i ∈ Icc 1 k, (bfs D V u i).card = ∑ i ∈ range k, slot ws last i := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Finset.sum_range_succ,
      bfs_card_eq (last := last) exact (i := k + 1) (by omega) hk]
    rfl

def HXP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 1 ≤ k ∧ k + 1 ≤ q ∧ 1 ≤ slot ws last (k - 1) ∧
    ∃ t ∈ range r, 2 * (∑ i ∈ range k, slot ws last i) < (q + 1) * (t + 2) ∧ slot ws last k + t + 1 ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (HXP q r ws last) := by
  unfold HXP; infer_instance

def hxPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (HXP q r ws last)

theorem hxPat_sound (q r : ℕ) : SoundX q r (hxPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k1, kq, ne1, t, tm, hs, dip⟩ := of_decide_eq_true h
  rw [mem_range] at km tm
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  exact ExtHX.hx_no_dip free (bfs_sub hu) k1 kq (by omega) (fun i _ => bfs_depth i)
    (fun i _ _ v hv => deg v (bfs_sub hu i hv)) (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (card_pos.mp (by rw [ck]; omega))
    (by rw [sum_bfs_slot (last := last) exact k (by omega)]; exact hs)
    ((Nat.add_le_add_right (Nat.add_le_add_right
      (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) t) 1).trans dip)

#print axioms hxPat_sound

def HX2P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 1 ≤ k ∧ k + 1 ≤ q ∧ 3 ≤ q ∧ 1 ≤ slot ws last (k - 1) ∧
    ∃ t ∈ range r, ∃ d ∈ range (r + 1), 1 ≤ d ∧
      (∑ i ∈ range k, slot ws last i) * (d - 1) <
        (∑ i ∈ range (k - 1), slot ws last i) * r + slot ws last (k - 1) * (t + 1) ∧
      2 * (∑ i ∈ range k, slot ws last i) < (q - 1) * (t + 2) + 2 * (d + 1) ∧
      slot ws last k + t + 1 ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (HX2P q r ws last) := by
  unfold HX2P; infer_instance

def hx2Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (HX2P q r ws last)

theorem hx2Pat_sound (q r : ℕ) : SoundX q r (hx2Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k1, kq, q3, ne1, t, tm, d, dm, d1, havg, hb, dip⟩ := of_decide_eq_true h
  rw [mem_range] at km tm
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have sk := sum_bfs_slot (last := last) exact k (by omega)
  have sk1 := sum_bfs_slot (last := last) exact (k - 1) (by omega)
  exact ExtHX.hx_two_deg_no_dip free (bfs_sub hu) k1 kq q3 (by omega) d1 (fun i _ => bfs_depth i)
    bfs_disj (fun i _ _ v hv => deg v (bfs_sub hu i hv)) (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (card_pos.mp (by rw [ck]; omega))
    (by rw [sk, sk1, ck]; exact havg) (by rw [sk]; exact hb)
    ((Nat.add_le_add_right (Nat.add_le_add_right
      (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) t) 1).trans dip)

#print axioms hx2Pat_sound

def NWS2P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 3 ≤ k ∧ k + 1 ≤ q ∧ (∀ i ∈ range (k - 2), slot ws last i = r) ∧
    slot ws last (k - 2) = q + 1 ∧ 1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) + 1 ≤ r ∧
    slot ws last k + 1 ≤ r ∧ 5 ≤ r ∧ r + 2 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (NWS2P q r ws last) := by
  unfold NWS2P; infer_instance

def nwS2Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (NWS2P q r ws last)

theorem nwS2Pat_sound (q r : ℕ) : SoundX q r (nwS2Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, kq, run, wide, ne1, nar, dip, r5, q2⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : (bfs D V u (k - 1)).card = slot ws last (k - 2) := by
    rw [bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k - 1) (by omega) (by omega)]
    congr 1
  exact ExtLawSBNW.nw_floor_s2_no_dip (bfs D V u) free (bfs_sub hu) r5 q2 k3 kq (fun i _ => bfs_depth i)
    (fun i i1 ik => by
      rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega)))
    (by rw [cw, wide]) (by rw [ck]; exact nar)
    (fun i _ _ v hv => deg v (bfs_sub hu i hv)) (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (fun c cm => by
      have := bfs_pred free (by omega) hu (k - 1) (by omega) c cm
      rwa [show k - 1 - 1 = k - 2 by omega] at this)
    (bfs_disj _ _ (by omega)) (bfs_disj _ _ (by omega))
    (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms nwS2Pat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat9 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat8 q r ws l || ClaudeReg.hxPat q r ws l || ClaudeReg.hx2Pat q r ws l || ClaudeReg.nwS2Pat q r ws l

theorem allPat9_sound (q r : ℕ) : SoundX q r (allPat9 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact allPat8_sound q r D V u ws last free deg hu root exact bound h
      · exact ClaudeReg.hxPat_sound q r D V u ws last free deg hu root exact bound h
    · exact ClaudeReg.hx2Pat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.nwS2Pat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat9_sound

def row9 (q r : ℕ) : String :=
  let n := floorsWith allPat4 q r
  let m := floorsWith allPat9 q r
  s!"q={q} r={r} qr={q*r} allPat4={ShapeClimbMono.boundOf q r n} all9={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
