import checkpoints.r10_20261128.claude_Reg9
import checkpoints.r10_20261128.claude_LawS5m

/-!
# Registration 10: `cvS_unit` (claude_LawS5) in the climb (claude, 1 Dec)

Profile: widths `L 1 … L (k-1)` in `{r, r+1}`, `1 ≤ |L k| ≤ r`, next `≤ r - 1`, dead when `3 ≤ r`,
`r + 3 ≤ q`, `2 ≤ k`, `k + 1 ≤ q`, every `(r+1)`-wide layer `ℓ` has `k + 1 + r ≤ ℓ + q` (zone), and some
`C` has `C + (k-2) + E_{k-1} ≤ r`, `2(r+1) ≤ C(C+1)` (`ClaudeLawS5.cvS_unit`). `allPat10 = allPat9 || cvSPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem cvS_unit_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : ClaudeLawS5.UP D V L q r k u)
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + ExtUniformFar.suffixExcess L r 0 k ≤ r)
    (big : 2 * (r + 1) ≤ C * (C + 1)) (ne : (L k).Nonempty)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS5.cvS_unit H zone rng big ne
  omega

#print axioms cvS_unit_no_dip

attribute [aesop safe forward (immediate := [H, zone, rng, big, ne, dip]) (rule_sets := [CHGraphFamilies])] cvS_unit_no_dip

theorem excess_bfs_slot {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ} {last r : ℕ}
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0) :
    ∀ j, j ≤ ws.length → ∑ m ∈ Icc 1 j, (((bfs D V u m).card : ℤ) - (r : ℤ)) =
      ∑ i ∈ range j, ((slot ws last i : ℤ) - (r : ℤ)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Finset.sum_range_succ,
      bfs_card_eq (last := last) exact (i := j + 1) (by omega) hj]
    rfl

def CvSP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k + 1 ≤ q ∧
    (∀ i ∈ range (k - 1), r ≤ slot ws last i ∧ slot ws last i ≤ r + 1) ∧
    (∀ i ∈ range (k - 1), slot ws last i = r + 1 → k + 1 + r ≤ (i + 1) + q) ∧
    1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) ≤ r ∧ slot ws last k + 1 ≤ r ∧ 3 ≤ r ∧ r + 3 ≤ q ∧
    ∃ C ∈ range (r + 1), (C : ℤ) + ((k - 2 : ℕ) : ℤ) + ∑ i ∈ range (k - 1), ((slot ws last i : ℤ) - (r : ℤ)) ≤ r ∧
      2 * (r + 1) ≤ C * (C + 1)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (CvSP q r ws last) := by
  unfold CvSP; infer_instance

def cvSPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (CvSP q r ws last)

theorem cvSPat_sound (q r : ℕ) : SoundX q r (cvSPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k2, kq, band, zone, ne1, nar, dip, r3, q3, C, -, rng, big⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : ∀ i, 1 ≤ i → i ≤ k - 1 → (bfs D V u i).card = slot ws last (i - 1) := fun i i1 ik =>
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := i) i1 (by omega)
  have H : ClaudeLawS5.UP D V (bfs D V u) q r k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, q3 := q3, kq := kq, k2 := k2
      depth := fun i _ => bfs_depth i
      lo := fun i i1 ik => by rw [cw i i1 ik]; exact (band (i - 1) (mem_range.mpr (by omega))).1
      hi := fun i i1 ik => by rw [cw i i1 ik]; exact (band (i - 1) (mem_range.mpr (by omega))).2
      narrow := by rw [ck]; exact nar
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      pred := fun i i2 ik => bfs_pred free (by omega) hu i (by omega)
      disj := bfs_disj }
  have hs : ExtUniformFar.suffixExcess (bfs D V u) r 0 k =
      ∑ i ∈ range (k - 1), ((slot ws last i : ℤ) - (r : ℤ)) := by
    unfold ExtUniformFar.suffixExcess
    rw [zero_add]
    exact excess_bfs_slot (last := last) exact (k - 1) (by omega)
  exact cvS_unit_no_dip H
    (fun ℓ l1 lk hl => by
      have := zone (ℓ - 1) (mem_range.mpr (by omega)) (by rw [← cw ℓ l1 lk]; exact hl)
      omega)
    (by rw [hs]; exact rng) big (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms cvSPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat10 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat9 q r ws l || ClaudeReg.cvSPat q r ws l

theorem allPat10_sound (q r : ℕ) : SoundX q r (allPat10 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat9_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.cvSPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat10_sound

def row10 (q r : ℕ) : String :=
  let n := floorsWith allPat4 q r
  let m := floorsWith allPat10 q r
  s!"q={q} r={r} qr={q*r} allPat4={ShapeClimbMono.boundOf q r n} all10={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"

end LeanCH.BR.ClaudeSweep2
