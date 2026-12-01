import checkpoints.r10_20261128.claude_Reg22
import checkpoints.laws_external_20261130.results.ext_second_rise_discount
import checkpoints.laws_external_20261130.results.ext_last_width_keys

/-!
# Registration 23 (claude, 30 Nov)

`w_i = slot ws last (i-1)`. Depth-generic: `dfPat` (`discounted_floor`, searched over `k`, `d`; `p = min (r-d) (q-k)`,
`h = rsH`, `e = r-1-c`), `rlPat` (`returned_floor_of_loss`, searched over `a`, `k`; `e = r-1-c`).
Fixed levels: `t3nPat` / `t3fPat` (`third_rise_narrow_floor` / `third_rise_full_floor`), `s2Pat` (`second_rise_narrow_floor`),
`rdPat` (`rise_dip_twice`), `tsPat` (`two_separated_rises`).
`shielded_floor` and `protected_in_core` take a vertex set `H` / `Y` and are not registered.
`allPat23 = allPat22 || dfPat || rlPat || t3nPat || t3fPat || s2Pat || rdPat || tsPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-! ### discounted_floor -/

def DfP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  r ≤ q ∧ 2 ≤ ws.length ∧ slot ws last 0 = r ∧ slot ws last 1 ≤ r ∧
    ∃ k ∈ range ws.length, 2 ≤ k ∧ k + 2 ≤ q ∧ slot ws last k ≤ q ∧ slot ws last (k + 1) + 1 ≤ r ∧
      ∃ d ∈ Icc 2 r, 2 * d - 5 ≤ q ∧ rsH (slot ws last k) d r ≤ slot ws last k ∧
        (∑ i ∈ range k, slot ws last i) - min (r - d) (q - k) + rsH (slot ws last k) d r +
          rsH (slot ws last k) d r * (d - ((r - 1 - slot ws last (k + 1)) + 1)) ≤ q * d

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (DfP q r ws last) := by
  unfold DfP; infer_instance

def dfPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (DfP q r ws last)

theorem dfPat_sound (q r : ℕ) : SoundX q r (dfPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨rq, len, s1, s2, k, km, k2, kq, ns, short, d, dm, win, hN, bill⟩ := of_decide_eq_true h
  rw [mem_range] at km
  rw [mem_Icc] at dm
  have c1 : (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 := r19_eq (last := last) exact (k := 0) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 := r19_eq (last := last) exact (k := 1) (by omega)
  have cN := r19_eq (last := last) exact km
  have cX : (ExtTightDipAndWindow.bfs D V u (k + 2)).card ≤ slot ws last (k + 1) :=
    r19_le exact bound (k := k + 1) (by omega)
  have pc := r19_punc (last := last) exact (k := k) (by omega)
  have h1 := rsH_one (slot ws last k) d r
  have h2 := rsH_ge (slot ws last k) d r
  have x := ExtFirstShellDiscount.discounted_floor (k := k) (p := min (r - d) (q - k)) (d := d)
    (h := rsH (slot ws last k) d r) (e := r - 1 - slot ws last (k + 1))
    free hu deg rq k2 kq (by omega) (by omega) (by omega) h1
    (by rw [c1]; exact s1) (by rw [c2]; exact s2) (by rw [cN]; exact ns) (by rw [cN]; exact hN)
    (by rw [cN]; omega) (ExtCapstoneDegree.capstone_degree dm.1 (by omega) win)
    (by rw [pc]; exact bill)
  omega

#print axioms dfPat_sound

/-! ### returned_floor_of_loss -/

def RlP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ ∃ a ∈ range ws.length, slot ws last (a + 1) = q + 1 ∧ slot ws last (a + 2) + 1 ≤ r ∧
    (∑ i ∈ range (a + 1), slot ws last i) ≤ 2 * r ∧
    ∃ k ∈ range (ws.length + 1), 1 ≤ k ∧ a + k + 3 ≤ q ∧ a + 2 + k ≤ ws.length ∧
      (∑ i ∈ Icc 1 (k - 1), slot ws last (a + 1 + i)) ≤ 2 * r ∧
      5 ≤ slot ws last (a + 1 + k) ∧ slot ws last (a + 1 + k) ≤ r + 1 ∧
      slot ws last (a + 2 + k) + 1 ≤ r ∧ (2 ≤ r - slot ws last (a + 2 + k) ∨ slot ws last (a + 1 + k) ≤ q)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RlP q r ws last) := by
  unfold RlP; infer_instance

def rlPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (RlP q r ws last)

theorem rlPat_sound (q r : ℕ) : SoundX q r (rlPat q r) := by
  intro D V u ws last free deg hu root exact bound hh
  obtain ⟨r10, rq, a, _, wide, narrow, early, k, _, k1, budget, len, seg, lo, hi, short, allow⟩ :=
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
  have segEq : (∑ i ∈ Icc 1 (k - 1), (ExtTightDipAndWindow.bfs D V u (a + 2 + i)).card) =
      ∑ i ∈ Icc 1 (k - 1), slot ws last (a + 1 + i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨i1, ik⟩ := mem_Icc.mp hi
    have := r19_eq (last := last) exact (k := a + 1 + i) (by omega)
    rwa [show a + 1 + i + 1 = a + 2 + i by omega] at this
  have x := ExtReturnWide.returned_floor_of_loss (a := a) (k := k) (e := r - 1 - slot ws last (a + 2 + k))
    free hu deg r10 rq k1 (by omega) (by rw [pc]; exact early) (by rw [cw]; exact wide)
    (by rw [cd]; exact narrow) (by rw [segEq]; exact seg) (by rw [ct]; exact lo) (by rw [ct]; exact hi)
    (by rw [ct]; omega)
  omega

#print axioms rlPat_sound

/-! ### fixed-level laws -/

def T3P (q r lo c : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  lo ≤ r ∧ r ≤ q ∧ 5 ≤ ws.length ∧ slot ws last 0 = r ∧ slot ws last 1 ≤ r ∧
    slot ws last 0 + slot ws last 1 + slot ws last 2 + slot ws last 3 ≤ 4 * r + 1 ∧
    slot ws last 4 + 1 = r ∧ slot ws last 5 + c < r

instance (q r lo c : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (T3P q r lo c ws last) := by
  unfold T3P; infer_instance

def t3nPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (T3P q r 11 1 ws last)
def t3fPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (T3P q r 13 0 ws last)

theorem t3_widths {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ} {last : ℕ}
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) (len : 5 ≤ ws.length) :
    (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 ∧
    (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 ∧
    (ExtMarkedPuncture.puncture D V u 4).card = slot ws last 0 + slot ws last 1 + slot ws last 2 + slot ws last 3 ∧
    (ExtTightDipAndWindow.bfs D V u 5).card = slot ws last 4 ∧
    (ExtTightDipAndWindow.bfs D V u 6).card ≤ slot ws last 5 := by
  refine ⟨r19_eq (last := last) exact (k := 0) (by omega), r19_eq (last := last) exact (k := 1) (by omega), ?_,
    r19_eq (last := last) exact (k := 4) (by omega), r19_le exact bound (k := 5) (by omega)⟩
  rw [r19_punc (last := last) exact (k := 4) (by omega)]
  simp [Finset.sum_range_succ]

theorem t3nPat_sound (q r : ℕ) : SoundX q r (t3nPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r11, rq, len, s1, s2, early, dip, short⟩ := of_decide_eq_true h
  obtain ⟨c1, c2, p4, c5, c6⟩ := t3_widths exact bound len
  have x := ExtFirstShellDiscount.third_rise_narrow_floor free hu deg r11 rq (by rw [c1]; exact s1)
    (by rw [c2]; exact s2) (by rw [p4]; exact early) (by rw [c5]; exact dip)
  omega

theorem t3fPat_sound (q r : ℕ) : SoundX q r (t3fPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r13, rq, len, s1, s2, early, dip, short⟩ := of_decide_eq_true h
  obtain ⟨c1, c2, p4, c5, c6⟩ := t3_widths exact bound len
  have x := ExtFirstShellDiscount.third_rise_full_floor free hu deg r13 rq (by rw [c1]; exact s1)
    (by rw [c2]; exact s2) (by rw [p4]; exact early) (by rw [c5]; exact dip)
  omega

#print axioms t3nPat_sound
#print axioms t3fPat_sound

def S2P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  11 ≤ r ∧ r ≤ q ∧ 5 ≤ ws.length ∧ slot ws last 0 = r ∧ slot ws last 1 = r + 1 ∧ slot ws last 2 = r ∧
    slot ws last 3 ≤ r ∧ slot ws last 4 + 1 = r ∧ slot ws last 5 + (if 13 ≤ r then 0 else 1) < r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (S2P q r ws last) := by
  unfold S2P; infer_instance

def s2Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (S2P q r ws last)

theorem s2Pat_sound (q r : ℕ) : SoundX q r (s2Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r11, rq, len, s1, s2, s3, s4, s5, short⟩ := of_decide_eq_true h
  have c1 : (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 := r19_eq (last := last) exact (k := 0) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 := r19_eq (last := last) exact (k := 1) (by omega)
  have c3 : (ExtTightDipAndWindow.bfs D V u 3).card = slot ws last 2 := r19_eq (last := last) exact (k := 2) (by omega)
  have c4 : (ExtTightDipAndWindow.bfs D V u 4).card = slot ws last 3 := r19_eq (last := last) exact (k := 3) (by omega)
  have c5 : (ExtTightDipAndWindow.bfs D V u 5).card = slot ws last 4 := r19_eq (last := last) exact (k := 4) (by omega)
  have c6 : (ExtTightDipAndWindow.bfs D V u 6).card ≤ slot ws last 5 := r19_le exact bound (k := 5) (by omega)
  have x := ExtSecondRiseDiscount.second_rise_narrow_floor free hu deg r11 rq (by rw [c1]; exact s1)
    (by rw [c2]; exact s2) (by rw [c3]; exact s3) (by rw [c4]; exact s4) (by rw [c5]; exact s5)
  split at x <;> split at short <;> omega

#print axioms s2Pat_sound

def RdP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ q ∧ 5 ≤ ws.length ∧ slot ws last 0 = r ∧ slot ws last 1 = r + 1 ∧ slot ws last 2 + 1 ≤ r ∧
    slot ws last 3 ≤ r + 1 ∧ 5 ≤ slot ws last 4 ∧ slot ws last 4 ≤ r ∧ slot ws last 5 + 1 ≤ r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RdP q r ws last) := by
  unfold RdP; infer_instance

def rdPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (RdP q r ws last)

theorem rdPat_sound (q r : ℕ) : SoundX q r (rdPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r10, rq, len, s1, s2, s3, s4, s5a, s5b, short⟩ := of_decide_eq_true h
  have c1 : (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 := r19_eq (last := last) exact (k := 0) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 := r19_eq (last := last) exact (k := 1) (by omega)
  have c3 : (ExtTightDipAndWindow.bfs D V u 3).card = slot ws last 2 := r19_eq (last := last) exact (k := 2) (by omega)
  have c4 : (ExtTightDipAndWindow.bfs D V u 4).card = slot ws last 3 := r19_eq (last := last) exact (k := 3) (by omega)
  have c5 : (ExtTightDipAndWindow.bfs D V u 5).card = slot ws last 4 := r19_eq (last := last) exact (k := 4) (by omega)
  have c6 : (ExtTightDipAndWindow.bfs D V u 6).card ≤ slot ws last 5 := r19_le exact bound (k := 5) (by omega)
  have x := ExtLastWidthKeys.rise_dip_twice free hu deg r10 rq (by rw [c1]; exact s1)
    (by rw [c2]; exact s2) (by rw [c3]; exact s3) (by rw [c4]; exact s4) (by rw [c5]; exact s5a)
    (by rw [c5]; exact s5b)
  omega

#print axioms rdPat_sound

def TsP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  11 ≤ r ∧ r + 2 ≤ q ∧ 6 ≤ ws.length ∧ slot ws last 0 = r ∧ slot ws last 1 ≤ r ∧
    slot ws last 0 + slot ws last 1 + slot ws last 2 + slot ws last 3 + slot ws last 4 ≤ 5 * r + 2 ∧
    slot ws last 5 + 1 = r ∧ slot ws last 6 + (if 13 ≤ r then 0 else 1) < r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (TsP q r ws last) := by
  unfold TsP; infer_instance

def tsPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (TsP q r ws last)

theorem tsPat_sound (q r : ℕ) : SoundX q r (tsPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r11, rq, len, s1, s2, early, dip, short⟩ := of_decide_eq_true h
  have c1 : (ExtTightDipAndWindow.bfs D V u 1).card = slot ws last 0 := r19_eq (last := last) exact (k := 0) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u 2).card = slot ws last 1 := r19_eq (last := last) exact (k := 1) (by omega)
  have c6 : (ExtTightDipAndWindow.bfs D V u 6).card = slot ws last 5 := r19_eq (last := last) exact (k := 5) (by omega)
  have c7 : (ExtTightDipAndWindow.bfs D V u 7).card ≤ slot ws last 6 := r19_le exact bound (k := 6) (by omega)
  have p5 : (ExtMarkedPuncture.puncture D V u 5).card =
      slot ws last 0 + slot ws last 1 + slot ws last 2 + slot ws last 3 + slot ws last 4 := by
    rw [r19_punc (last := last) exact (k := 5) (by omega)]
    simp [Finset.sum_range_succ]
  have x := ExtLastWidthKeys.two_separated_rises free hu deg r11 rq (by rw [c1]; exact s1)
    (by rw [c2]; exact s2) (by rw [p5]; exact early) (by rw [c6]; exact dip)
  split at x <;> split at short <;> omega

#print axioms tsPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat23 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat22 q r ws l || ClaudeReg.dfPat q r ws l || ClaudeReg.rlPat q r ws l || ClaudeReg.t3nPat q r ws l ||
    ClaudeReg.t3fPat q r ws l || ClaudeReg.s2Pat q r ws l || ClaudeReg.rdPat q r ws l || ClaudeReg.tsPat q r ws l

theorem allPat23_sound (q r : ℕ) : SoundX q r (allPat23 q r) := by
  intro D V u ws last free deg hu root exact bound h
  simp only [allPat23, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact allPat22_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.dfPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.rlPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.t3nPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.t3fPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.s2Pat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.rdPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.tsPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat23_sound

end LeanCH.BR.ClaudeSweep2
