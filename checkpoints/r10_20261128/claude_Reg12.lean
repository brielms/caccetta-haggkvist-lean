import checkpoints.r10_20261128.claude_Reg11
import checkpoints.r10_20261128.claude_LawS13m
import checkpoints.laws_external_20261130.results.ext_lawS_f2_diag_return
import checkpoints.laws_external_20261130.results.ext_weighted_cs_exact

/-!
# Registration 12 (claude, 2 Dec)

* `cvLPat`: `ClaudeLawS13.cvS_layered3` (`cvS_layered` with `deep` only for `P ≥ 4`). Widths `w_1..w_{k-1} ≥ r`, `1 ≤ w_k ≤ r`, next `≤ r-1`, dead when
  `3 ≤ r`, `2 ≤ k`, `k + 1 ≤ q`, with `E = Σ_{i ≤ k-1} (w_i - r)` (= `suffixExcess L r 0 k`):
  budget `E + r + 1 ≤ q`; deep: every `4 ≤ P ≤ k-1` with `w_P > r` has `E + r + (P-1) ≤ q`;
  range: some `C` with `C + (k-2) + E ≤ r` and `2 w_ℓ ≤ C(C+1)` for all `ℓ ≤ k-1`.
* `f2dPat`: `[r, q+1, 1..r-1, r | ≤ r-1]` dead for `5 ≤ r ≤ q` (`ExtLawSF2Diag.f2_diag_return_flat_no_dip`).
* `f2sPat`: `(r^{k-2}, q+1, 1..r-1, r | ≤ r-1)` dead for `5 ≤ r`, `r+2 ≤ q`, `3 ≤ k`, `k+2 ≤ q`
  (`ExtLawSF2Diag.f2_s2_return_flat_no_dip`).
* `hxePat`: `ExtWeightedCSExact.hx_weighted_exact_no_dip` with `1 ≤ m ≤ 12`, `p < 2m`, `M` the least admissible.

`allPat12 = allPat11 || cvLPat || f2dPat || f2sPat || hxePat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem cvS_layered_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : ClaudeLawS6.GP D V L q r k u)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + ExtUniformFar.suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (deep : ∀ P, 4 ≤ P → P ≤ k - 1 → r < (L P).card →
      ExtUniformFar.suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q)
    (ne : (L k).Nonempty) (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS13.cvS_layered3 H rng big deep ne
  omega

#print axioms cvS_layered_no_dip

attribute [aesop safe forward (immediate := [H, rng, big, deep, ne, dip]) (rule_sets := [CHGraphFamilies])] cvS_layered_no_dip
attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtLawSF2Diag.f2_diag_return_flat_no_dip
attribute [aesop safe forward (rule_sets := [CHGraphFamilies])] ExtLawSF2Diag.f2_s2_return_flat_no_dip

def CvLP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k + 1 ≤ q ∧ 3 ≤ r ∧
    (∀ i ∈ range (k - 1), r ≤ slot ws last i) ∧
    1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) ≤ r ∧ slot ws last k + 1 ≤ r ∧
    (∑ i ∈ range (k - 1), ((slot ws last i : ℤ) - (r : ℤ))) + (r : ℤ) + 1 ≤ q ∧
    (∀ i ∈ range (k - 1), 3 ≤ i → r < slot ws last i →
      (∑ j ∈ range (k - 1), ((slot ws last j : ℤ) - (r : ℤ))) + (r : ℤ) + (i : ℤ) ≤ q) ∧
    ∃ C ∈ range (r + 1),
      (C : ℤ) + ((k - 2 : ℕ) : ℤ) + ∑ i ∈ range (k - 1), ((slot ws last i : ℤ) - (r : ℤ)) ≤ r ∧
      ∀ i ∈ range (k - 1), 2 * slot ws last i ≤ C * (C + 1)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (CvLP q r ws last) := by
  unfold CvLP; infer_instance

def cvLPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (CvLP q r ws last)

theorem cvLPat_sound (q r : ℕ) : SoundX q r (cvLPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k2, kq, r3, lo, ne1, nar, dip, bud, deep, C, -, rng, big⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have cw : ∀ i, 1 ≤ i → i ≤ k - 1 → (bfs D V u i).card = slot ws last (i - 1) := fun i i1 ik =>
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := i) i1 (by omega)
  have hs : ExtUniformFar.suffixExcess (bfs D V u) r 0 k =
      ∑ i ∈ range (k - 1), ((slot ws last i : ℤ) - (r : ℤ)) := by
    unfold ExtUniformFar.suffixExcess
    rw [zero_add]
    exact excess_bfs_slot (last := last) exact (k - 1) (by omega)
  have H : ClaudeLawS6.GP D V (bfs D V u) q r k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, kq := kq, k2 := k2
      depth := fun i _ => bfs_depth i
      lo := fun i i1 ik => by rw [cw i i1 ik]; exact lo (i - 1) (mem_range.mpr (by omega))
      budget := by rw [hs]; exact bud
      narrow := by rw [ck]; exact nar
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      disj := bfs_disj }
  exact cvS_layered_no_dip H (by rw [hs]; exact rng)
    (fun ℓ l1 lk => by rw [cw ℓ l1 lk]; exact big (ℓ - 1) (mem_range.mpr (by omega)))
    (fun P P4 Pk hP => by
      rw [hs]
      have := deep (P - 1) (mem_range.mpr (by omega)) (by omega) (by rw [← cw P (by omega) Pk]; exact hP)
      exact this)
    (card_pos.mp (by rw [ck]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms cvLPat_sound

def F2DP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  4 ≤ ws.length ∧ 5 ≤ r ∧ r ≤ q ∧ slot ws last 0 = r ∧ slot ws last 1 = q + 1 ∧
    1 ≤ slot ws last 2 ∧ slot ws last 2 + 1 ≤ r ∧ slot ws last 3 = r ∧ slot ws last 4 + 1 ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (F2DP q r ws last) := by
  unfold F2DP; infer_instance

def f2dPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (F2DP q r ws last)

theorem f2dPat_sound (q r : ℕ) : SoundX q r (f2dPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨len, r5, rq, h1, h2, ne3, h3, h4, dip⟩ := of_decide_eq_true h
  have c : ∀ i, 1 ≤ i → i ≤ 4 → (bfs D V u i).card = slot ws last (i - 1) := fun i i1 i4 =>
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := i) i1 (by omega)
  exact ExtLawSF2Diag.f2_diag_return_flat_no_dip (bfs D V u) free (bfs_sub hu) r5 rq
    (fun i _ => bfs_depth i) (by rw [c 1 le_rfl (by omega)]; exact h1) (by rw [c 2 (by omega) (by omega)]; exact h2)
    (by rw [c 3 (by omega) (by omega)]; exact h3) (by rw [c 4 (by omega) le_rfl]; exact h4)
    (fun i _ _ v hv => deg v (bfs_sub hu i hv)) (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (bfs_disj _ _ (by omega)) (bfs_disj _ _ (by omega))
    (card_pos.mp (by rw [c 3 (by omega) (by omega)]; exact ne3))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := 5) (by omega) (by omega)) 1).trans dip)

#print axioms f2dPat_sound

def F2SP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range ws.length, 3 ≤ k ∧ k + 2 ≤ q ∧ (∀ i ∈ range (k - 2), slot ws last i = r) ∧
    slot ws last (k - 2) = q + 1 ∧ 1 ≤ slot ws last (k - 1) ∧ slot ws last (k - 1) + 1 ≤ r ∧
    slot ws last k = r ∧ slot ws last (k + 1) + 1 ≤ r ∧ 5 ≤ r ∧ r + 2 ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (F2SP q r ws last) := by
  unfold F2SP; infer_instance

def f2sPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (F2SP q r ws last)

theorem f2sPat_sound (q r : ℕ) : SoundX q r (f2sPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, kq, run, wide, ne1, nar, flat, dip, r5, q2⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have c : ∀ i, 1 ≤ i → i ≤ k + 1 → (bfs D V u i).card = slot ws last (i - 1) := fun i i1 ik =>
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := i) i1 (by omega)
  exact ExtLawSF2Diag.f2_s2_return_flat_no_dip (bfs D V u) free (bfs_sub hu) r5 q2 k3 kq
    (fun i _ => bfs_depth i)
    (fun i i1 ik => by rw [c i i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega)))
    (by rw [c (k - 1) (by omega) (by omega), show k - 1 - 1 = k - 2 by omega]; exact wide)
    (by rw [c k (by omega) (by omega)]; exact nar)
    (by rw [c (k + 1) (by omega) le_rfl]; exact flat)
    (fun i _ _ v hv => deg v (bfs_sub hu i hv)) (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (fun z zm => by
      have := bfs_pred free (by omega) hu (k - 1) (by omega) z zm
      rwa [show k - 1 - 1 = k - 2 by omega] at this)
    (bfs_disj _ _ (by omega)) (bfs_disj _ _ (by omega))
    (card_pos.mp (by rw [c k (by omega) (by omega)]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 2) (by omega) (by omega)) 1).trans dip)

#print axioms f2sPat_sound

/-- The least `M ≥ 1` with `2m·x ≤ (2m-p)(M+1)`. -/
def mMinE (m p x : ℕ) : ℕ := max 1 ((2 * m * x + (2 * m - p) - 1) / (2 * m - p) - 1)

def HXEP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 1 ≤ k ∧ k + 1 ≤ q ∧ 1 ≤ slot ws last (k - 1) ∧
    r * k ≤ ∑ i ∈ range k, slot ws last i ∧
    slot ws last k + (∑ i ∈ range k, slot ws last i) + 1 ≤ r * (k + 1) ∧
    ∃ m ∈ range 13, 1 ≤ m ∧ ∃ p ∈ range (2 * m),
      mMinE m p ((∑ i ∈ range k, slot ws last i) - r * k + 2) ≤ r ∧
      2 * m * ((∑ i ∈ range k, slot ws last i) - r * k + 2) ≤
        (2 * m - p) * (mMinE m p ((∑ i ∈ range k, slot ws last i) - r * k + 2) + 1) ∧
      p * slot ws last (k - 1) ≤ 2 * m * (r - mMinE m p ((∑ i ∈ range k, slot ws last i) - r * k + 2) + 1) ∧
      2 * m * (∑ i ∈ range k, slot ws last i) <
        m * (q + 1) * ((∑ i ∈ range k, slot ws last i) - r * k + 2) + p * (∑ i ∈ range (k - 1), slot ws last i)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (HXEP q r ws last) := by
  unfold HXEP; infer_instance

def hxePat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (HXEP q r ws last)

theorem hxePat_sound (q r : ℕ) : SoundX q r (hxePat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k1, kq, ne1, prev, dip, m, -, m1, p, pm, Mr, hB1, hB2, hwin⟩ := of_decide_eq_true h
  rw [mem_range] at km pm
  have ck : (bfs D V u k).card = slot ws last (k - 1) :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k) (by omega) (by omega)
  have sk := sum_bfs_slot (last := last) exact k (by omega)
  have sk1 := sum_bfs_slot (last := last) exact (k - 1) (by omega)
  have fl := ExtWeightedCSExact.hx_weighted_exact_no_dip (q := q) (r := r) (k := k) (p := p) (m := m)
    (M := mMinE m p ((∑ i ∈ range k, slot ws last i) - r * k + 2)) free (bfs_sub hu) k1 kq
    (le_max_left _ _) Mr m1 (by omega) (fun i _ => bfs_depth i) bfs_disj
    (fun i _ _ v hv => deg v (bfs_sub hu i hv)) (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (card_pos.mp (by rw [ck]; omega)) (by rw [sk]; exact prev) (by rw [sk]; exact hB1)
    (by rw [ck]; exact hB2) (by rw [sk, sk1]; exact hwin)
  rw [Finset.sum_Icc_succ_top (by omega), sk] at fl
  have := bfs_card_le exact bound (i := k + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at this
  omega

#print axioms hxePat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat12 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat11 q r ws l || ClaudeReg.cvLPat q r ws l || ClaudeReg.f2dPat q r ws l ||
    ClaudeReg.f2sPat q r ws l || ClaudeReg.hxePat q r ws l

theorem allPat12_sound (q r : ℕ) : SoundX q r (allPat12 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact allPat11_sound q r D V u ws last free deg hu root exact bound h
        · exact ClaudeReg.cvLPat_sound q r D V u ws last free deg hu root exact bound h
      · exact ClaudeReg.f2dPat_sound q r D V u ws last free deg hu root exact bound h
    · exact ClaudeReg.f2sPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.hxePat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat12_sound

def row12 (q r : ℕ) : String :=
  let a := floorsWith allPat4 q r
  let c := floorsWith allPat11 q r
  let d := floorsWith allPat12 q r
  s!"q={q} r={r} qr={q*r} all4={ShapeClimbMono.boundOf q r a} all11={ShapeClimbMono.boundOf q r c} all12={ShapeClimbMono.boundOf q r d} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r d} floors={d} moved11={moved a c} moved12={moved c d}"

end LeanCH.BR.ClaudeSweep2
