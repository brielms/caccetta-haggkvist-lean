import checkpoints.r10_20261128.claude_Reg21
import checkpoints.laws_external_20261130.results.ext_separated_slack_one
import checkpoints.laws_external_20261130.results.ext_internal_dip
import checkpoints.laws_external_20261130.results.ext_measured_excursions
import checkpoints.laws_external_20261130.results.ext_positive_return
import checkpoints.laws_external_20261130.results.ext_return_shield

/-!
# Registration 22 (claude, 30 Nov)

`w_i = slot ws last (i-1)`. `allPat22 = allPat21 || ssPat || fpPat || d6Pat || nlPat || rsPat`.

* `ssPat` (`ExtSeparatedSlackOne.separated_slack_floor`): `10 ≤ r`, `r+1 ≤ q`, `2 ≤ w < k ≤ (r+2)/2`,
  `w_n = (if n = w then r+1 else r)` for `1 ≤ n ≤ k` ⇒ `w_{k+1} ≥ r`.
* `fpPat` (`ExtInternalDip.fourth_paid_dip`): `10 ≤ r ≤ q`, `w_1 = r`, `w_2 = r+i`, `w_3 = r+j`, `i+j ≤ 2`
  ⇒ `w_4 + 1 ≥ r`.
* `d6Pat` (`ExtMeasuredExcursions.diagonal_sixth_floor`, `q = r`): `w_1 = r`,
  `(w_2,w_3,w_4) ∈ {(r,r+1,r-1),(r,r+2,r-2),(r+1,r-1,r),(r+1,r+1,r-2)}`, `w_5 ≤ r+1` ⇒ `w_6 + (w_5 - r) ≥ r`.
* `nlPat` (`ExtPositiveReturn.no_large_paid_return`): `10 ≤ r ≤ q`, `12 ≤ r ∨ r < q`, `k+2 ≤ q`,
  `w_1+…+w_k ≤ 2r`, `w_{k+1} = r+1+x`, `2 ≤ x < r` ⇒ `w_{k+2} + x > r`.
* `rsPat` (`ExtReturnShield.returned_suffix_floor`): `10 ≤ r ≤ q`, `2 ≤ k`, `k+1 ≤ r`, `a+k+3 ≤ q`,
  `w_1+…+w_{a+1} ≤ 2r`, `w_{a+2} = q+1`, `1 ≤ w_{a+3} ≤ r-1`, `w_{a+2+i} = r` for `2 ≤ i < k`,
  `w_{a+2+k} ≤ r` ⇒ `w_{a+3+k} ≥ r`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-! ### separated_slack_floor -/

def SsP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r + 1 ≤ q ∧ ∃ k ∈ range (ws.length + 1), k ≤ (r + 2) / 2 ∧ slot ws last k + 1 ≤ r ∧
    ∃ w ∈ range k, 2 ≤ w ∧ ∀ n ∈ Icc 1 k, slot ws last (n - 1) = (if n = w then r + 1 else r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (SsP q r ws last) := by
  unfold SsP; infer_instance

def ssPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (SsP q r ws last)

theorem ssPat_sound (q r : ℕ) : SoundX q r (ssPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r10, slack, k, km, half, short, w, wm, w2, hw⟩ := of_decide_eq_true h
  rw [mem_range] at km wm
  have cn : (ExtTightDipAndWindow.bfs D V u (k + 1)).card ≤ slot ws last k :=
    r19_le exact bound (k := k) (by omega)
  have width : ∀ n, 1 ≤ n → n ≤ k → (ExtTightDipAndWindow.bfs D V u n).card = if n = w then r + 1 else r := by
    intro n n1 nk
    have := r19_eq (last := last) exact (k := n - 1) (by omega)
    rw [Nat.sub_add_cancel n1] at this
    rw [this]
    exact hw n (mem_Icc.mpr ⟨n1, nk⟩)
  have x := ExtSeparatedSlackOne.separated_slack_floor free hu deg r10 slack w2 wm half width
  omega

#print axioms ssPat_sound

/-! ### fourth_paid_dip -/

def FpP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ 3 ≤ ws.length ∧ slot ws last 0 = r ∧ r ≤ slot ws last 1 ∧ r ≤ slot ws last 2 ∧
    (slot ws last 1 - r) + (slot ws last 2 - r) ≤ 2 ∧ slot ws last 3 + 2 ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (FpP q r ws last) := by
  unfold FpP; infer_instance

def fpPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (FpP q r ws last)

theorem fpPat_sound (q r : ℕ) : SoundX q r (fpPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r10, rq, len, s1, s2, s3, small, short⟩ := of_decide_eq_true h
  have c1 : (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 := r19_eq (last := last) exact (k := 0) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 := r19_eq (last := last) exact (k := 1) (by omega)
  have c3 : (ExtTightDipAndWindow.bfs D V u 3).card = slot ws last 2 := r19_eq (last := last) exact (k := 2) (by omega)
  have c4 : (ExtTightDipAndWindow.bfs D V u 4).card ≤ slot ws last 3 := r19_le exact bound (k := 3) (by omega)
  have x := ExtInternalDip.fourth_paid_dip (i := slot ws last 1 - r) (j := slot ws last 2 - r)
    free hu deg r10 rq small (by rw [c1]; exact s1) (by rw [c2]; omega) (by rw [c3]; omega)
  omega

#print axioms fpPat_sound

/-! ### diagonal_sixth_floor -/

def D6P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  q = r ∧ 10 ≤ r ∧ 5 ≤ ws.length ∧ slot ws last 0 = r ∧
    ((slot ws last 1, slot ws last 2, slot ws last 3) = (r, r + 1, r - 1) ∨
      (slot ws last 1, slot ws last 2, slot ws last 3) = (r, r + 2, r - 2) ∨
      (slot ws last 1, slot ws last 2, slot ws last 3) = (r + 1, r - 1, r) ∨
      (slot ws last 1, slot ws last 2, slot ws last 3) = (r + 1, r + 1, r - 2)) ∧
    slot ws last 4 ≤ r + 1 ∧ slot ws last 5 + (slot ws last 4 - r) < r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (D6P q r ws last) := by
  unfold D6P; infer_instance

def d6Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (D6P q r ws last)

theorem d6Pat_sound (q r : ℕ) : SoundX q r (d6Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨qr, r10, len, s1, shape, five, short⟩ := of_decide_eq_true h
  subst qr
  have c1 : (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 := r19_eq (last := last) exact (k := 0) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 := r19_eq (last := last) exact (k := 1) (by omega)
  have c3 : (ExtTightDipAndWindow.bfs D V u 3).card = slot ws last 2 := r19_eq (last := last) exact (k := 2) (by omega)
  have c4 : (ExtTightDipAndWindow.bfs D V u 4).card = slot ws last 3 := r19_eq (last := last) exact (k := 3) (by omega)
  have c5 : (ExtTightDipAndWindow.bfs D V u 5).card = slot ws last 4 := r19_eq (last := last) exact (k := 4) (by omega)
  have c6 : (ExtTightDipAndWindow.bfs D V u 6).card ≤ slot ws last 5 := r19_le exact bound (k := 5) (by omega)
  have x := ExtMeasuredExcursions.diagonal_sixth_floor free hu deg r10 (by rw [c1]; exact s1)
    (by dsimp only; rw [c2, c3, c4]; exact shape) (by rw [c5]; exact five)
  rw [c5] at x
  omega

#print axioms d6Pat_sound

/-! ### no_large_paid_return -/

def NlP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ (12 ≤ r ∨ r < q) ∧ ∃ k ∈ range ws.length, k + 2 ≤ q ∧
    (∑ i ∈ range k, slot ws last i) ≤ 2 * r ∧ r + 3 ≤ slot ws last k ∧ slot ws last k < 2 * r + 1 ∧
    slot ws last (k + 1) + (slot ws last k - (r + 1)) ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (NlP q r ws last) := by
  unfold NlP; infer_instance

def nlPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (NlP q r ws last)

theorem nlPat_sound (q r : ℕ) : SoundX q r (nlPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r10, rq, room, k, km, kq, early, lo, hi, short⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have cN := r19_eq (last := last) exact km
  have cX : (ExtTightDipAndWindow.bfs D V u (k + 2)).card ≤ slot ws last (k + 1) :=
    r19_le exact bound (k := k + 1) (by omega)
  have pc := r19_punc (last := last) exact (k := k) (by omega)
  have x := ExtPositiveReturn.no_large_paid_return (x := slot ws last k - (r + 1)) free hu deg r10 rq room kq
    (by rw [pc]; exact early) (by omega) (by omega) (by rw [cN]; omega)
  omega

#print axioms nlPat_sound

/-! ### returned_suffix_floor -/

def RsP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ ∃ a ∈ range ws.length, slot ws last (a + 1) = q + 1 ∧ 1 ≤ slot ws last (a + 2) ∧
    slot ws last (a + 2) + 1 ≤ r ∧ (∑ i ∈ range (a + 1), slot ws last i) ≤ 2 * r ∧
    ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k + 1 ≤ r ∧ a + k + 3 ≤ q ∧ a + 2 + k ≤ ws.length ∧
      slot ws last (a + 1 + k) ≤ r ∧ slot ws last (a + 2 + k) + 1 ≤ r ∧
      (∀ i ∈ Ico 2 k, slot ws last (a + 1 + i) = r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RsP q r ws last) := by
  unfold RsP; infer_instance

def rsPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (RsP q r ws last)

theorem rsPat_sound (q r : ℕ) : SoundX q r (rsPat q r) := by
  intro D V u ws last free deg hu root exact bound hh
  obtain ⟨r10, rq, a, _, wide, ne, narrow, early, k, _, k2, kr, range, len, top, short, after⟩ :=
    of_decide_eq_true hh
  have cw : (ExtTightDipAndWindow.bfs D V u (a + 2)).card = slot ws last (a + 1) :=
    r19_eq (last := last) exact (k := a + 1) (by omega)
  have cd : (ExtTightDipAndWindow.bfs D V u (a + 3)).card = slot ws last (a + 2) :=
    r19_eq (last := last) exact (k := a + 2) (by omega)
  have ct : (ExtTightDipAndWindow.bfs D V u (a + 2 + k)).card = slot ws last (a + 1 + k) := by
    have := r19_eq (last := last) exact (k := a + 1 + k) (by omega)
    rwa [show a + 1 + k + 1 = a + 2 + k by omega] at this
  have cn : (ExtTightDipAndWindow.bfs D V u (a + 2 + k + 1)).card ≤ slot ws last (a + 2 + k) :=
    r19_le exact bound (k := a + 2 + k) (by omega)
  have pc := r19_punc (last := last) exact (k := a + 1) (by omega)
  have mid : ∀ i, 2 ≤ i → i < k → (ExtTightDipAndWindow.bfs D V u (a + 2 + i)).card = r := by
    intro i i2 ik
    have := r19_eq (last := last) exact (k := a + 1 + i) (by omega)
    rw [show a + 1 + i + 1 = a + 2 + i by omega] at this
    rw [this]
    exact after i (mem_Ico.mpr ⟨i2, ik⟩)
  have x := ExtReturnShield.returned_suffix_floor free hu deg r10 rq k2 kr (by omega)
    (by rw [pc]; exact early) (by rw [cw]; exact wide)
    (Finset.card_pos.mp (by rw [cd]; omega)) (by rw [cd]; exact narrow) mid (by rw [ct]; exact top)
  omega

#print axioms rsPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat22 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat21 q r ws l || ClaudeReg.ssPat q r ws l || ClaudeReg.fpPat q r ws l || ClaudeReg.d6Pat q r ws l ||
    ClaudeReg.nlPat q r ws l || ClaudeReg.rsPat q r ws l

theorem allPat22_sound (q r : ℕ) : SoundX q r (allPat22 q r) := by
  intro D V u ws last free deg hu root exact bound h
  simp only [allPat22, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact allPat21_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.ssPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.fpPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.d6Pat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.nlPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.rsPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat22_sound

end LeanCH.BR.ClaudeSweep2
