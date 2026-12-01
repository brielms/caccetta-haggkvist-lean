import checkpoints.r10_20261128.claude_Reg20
import checkpoints.laws_external_20261130.results.ext_adjacent_dip

/-!
# Registration 21 (claude, 30 Nov)

`w_i` is the width of layer `i` (`slot ws last (i-1)`). `allPat21 = allPat20 || fnPat || wtPat || adPat`.

* `fnPat` (`ExtDiagonalFlatCore.flat_prefix_narrow_next`): `w_1 = … = w_k = r`, `w_{k+1} ≤ r`,
  `1 ≤ k`, `k + 2 ≤ r`, `3 ≤ r ≤ q` ⇒ `w_{k+2} ≥ r`.
* `wtPat` (`ExtWideTopCore.wide_top_half_floor`): `w_1 = … = w_{k-1} = r`, `w_k = r + 1`, `2 ≤ k ≤ (r+1)/2`,
  `10 ≤ r ≤ q` ⇒ `w_{k+1} ≥ r - 1`.
* `adPat` (`ExtAdjacentDip.adjacent_dip_suffix_floor`): `w_1 = … = w_{a+1} = r`, `w_{a+2} = r + 1`,
  `w_{a+3} ≤ r - 1`, `w_{a+2+i} = r` for `2 ≤ i < h`, `w_{a+2+h} ≤ r`, `1 ≤ h`, `a + 2 ≤ (r+1)/2`,
  `a + h + 4 ≤ q`, `10 ≤ r ≤ q` ⇒ `w_{a+3+h} ≥ r`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-! ### flat_prefix_narrow_next -/

def FnP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  3 ≤ r ∧ r ≤ q ∧ ∃ k ∈ range ws.length, 1 ≤ k ∧ k + 2 ≤ r ∧ slot ws last k ≤ r ∧
    slot ws last (k + 1) + 1 ≤ r ∧ (∀ i ∈ range k, slot ws last i = r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (FnP q r ws last) := by
  unfold FnP; infer_instance

def fnPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (FnP q r ws last)

theorem fnPat_sound (q r : ℕ) : SoundX q r (fnPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r3, rq, k, km, k1, kr, top, short, hf⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have c1 := r19_eq (last := last) exact km
  have c2 : (ExtTightDipAndWindow.bfs D V u (k + 2)).card ≤ slot ws last (k + 1) :=
    r19_le exact bound (k := k + 1) (by omega)
  have fl := r19_flat (last := last) exact (p := k) (r := r) (by omega) hf
  have w := ExtDiagonalFlatCore.flat_prefix_narrow_next free hu deg r3 rq k1 kr fl (by rw [c1]; exact top)
  omega

#print axioms fnPat_sound

/-! ### wide_top_half_floor -/

def WtP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k ≤ (r + 1) / 2 ∧
    slot ws last (k - 1) = r + 1 ∧ slot ws last k + 2 ≤ r ∧ (∀ i ∈ range (k - 1), slot ws last i = r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WtP q r ws last) := by
  unfold WtP; infer_instance

def wtPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WtP q r ws last)

theorem wtPat_sound (q r : ℕ) : SoundX q r (wtPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r10, rq, k, km, k2, half, wide, short, hf⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have c1 : (ExtTightDipAndWindow.bfs D V u k).card = slot ws last (k - 1) := by
    have := r19_eq (last := last) exact (k := k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  have c2 : (ExtTightDipAndWindow.bfs D V u (k + 1)).card ≤ slot ws last k :=
    r19_le exact bound (k := k) (by omega)
  have fl := r19_flat (last := last) exact (p := k - 1) (r := r) (by omega) hf
  have w := ExtWideTopCore.wide_top_half_floor free hu deg r10 rq k2 half
    (fun i i1 ik => fl i i1 (by omega)) (by rw [c1]; exact wide)
  omega

#print axioms wtPat_sound

/-! ### adjacent_dip_suffix_floor -/

def AdP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ ∃ a ∈ range ws.length, a + 2 ≤ (r + 1) / 2 ∧ slot ws last (a + 1) = r + 1 ∧
    slot ws last (a + 2) + 1 ≤ r ∧ (∀ i ∈ range (a + 1), slot ws last i = r) ∧
    ∃ h ∈ range (ws.length + 1), 1 ≤ h ∧ a + h + 4 ≤ q ∧ a + 2 + h ≤ ws.length ∧
      slot ws last (a + 1 + h) ≤ r ∧ slot ws last (a + 2 + h) + 1 ≤ r ∧
      (∀ i ∈ Ico 2 h, slot ws last (a + 1 + i) = r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (AdP q r ws last) := by
  unfold AdP; infer_instance

def adPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (AdP q r ws last)

theorem adPat_sound (q r : ℕ) : SoundX q r (adPat q r) := by
  intro D V u ws last free deg hu root exact bound hh
  obtain ⟨r10, rq, a, _, half, wide, dip, hf, h, _, h1, range, len, top, short, after⟩ :=
    of_decide_eq_true hh
  have cw : (ExtTightDipAndWindow.bfs D V u (a + 2)).card = slot ws last (a + 1) :=
    r19_eq (last := last) exact (k := a + 1) (by omega)
  have cd : (ExtTightDipAndWindow.bfs D V u (a + 3)).card = slot ws last (a + 2) :=
    r19_eq (last := last) exact (k := a + 2) (by omega)
  have ct : (ExtTightDipAndWindow.bfs D V u (a + 2 + h)).card = slot ws last (a + 1 + h) := by
    have := r19_eq (last := last) exact (k := a + 1 + h) (by omega)
    rwa [show a + 1 + h + 1 = a + 2 + h by omega] at this
  have cn : (ExtTightDipAndWindow.bfs D V u (a + 2 + h + 1)).card ≤ slot ws last (a + 2 + h) :=
    r19_le exact bound (k := a + 2 + h) (by omega)
  have fl := r19_flat (last := last) exact (p := a + 1) (r := r) (by omega) hf
  have mid : ∀ i, 2 ≤ i → i < h → (ExtTightDipAndWindow.bfs D V u (a + 2 + i)).card = r := by
    intro i i2 ih
    have := r19_eq (last := last) exact (k := a + 1 + i) (by omega)
    rw [show a + 1 + i + 1 = a + 2 + i by omega] at this
    rw [this]
    exact after i (mem_Ico.mpr ⟨i2, ih⟩)
  have w := ExtAdjacentDip.adjacent_dip_suffix_floor free hu deg r10 rq half h1 (by omega)
    (fun i i1 ia => fl i i1 (by omega)) (by rw [cw]; exact wide) (by rw [cd]; exact dip) mid
    (by rw [ct]; exact top)
  omega

#print axioms adPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat21 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat20 q r ws l || ClaudeReg.fnPat q r ws l || ClaudeReg.wtPat q r ws l || ClaudeReg.adPat q r ws l

theorem allPat21_sound (q r : ℕ) : SoundX q r (allPat21 q r) := by
  intro D V u ws last free deg hu root exact bound h
  simp only [allPat21, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact allPat20_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.fnPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wtPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.adPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat21_sound

end LeanCH.BR.ClaudeSweep2
