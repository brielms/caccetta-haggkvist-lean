import checkpoints.r10_20261128.claude_Reg18
import checkpoints.laws_external_20261130.results.ext_spine_floor
import checkpoints.laws_external_20261130.results.ext_recentered_floor
import checkpoints.laws_external_20261130.results.ext_flat_top_tail
import checkpoints.laws_external_20261130.results.ext_two_wide_half

/-!
# Registration 19 (claude, 30 Nov)

All four laws are stated on true BFS layers (`ExtTightDipAndWindow.bfs = ClaudeReg.bfs`, `bfs_ext_eq`).
`w_i` is the width of layer `i`, so `slot ws last (i-1) = w_i`; the slot after the exact prefix is the
bound `last` on the next layer.

* `whpPat` (`ExtSpineFloor.wide_high_prefix_floor`). For `k ≥ 1` with `k + 2 ≤ q - q/2` and `r ≤ q`,
  let `U = w_1 + … + w_k ≥ k r`, `p = U - k r ≥ k - 1` and `w_{k+1} = r + j` with `j ≥ 1`.
  Then `w_{k+2} ≥ r - (p + j)`.
* `recPat` (`ExtRecenteredFloor.recentered_next_floor`), searched over `k`, `p`, `d` and `a`. Take
  `N = w_{k+1} ≤ 2q`, `c = w_{k+2}` (exact or `last`) with `c + 2 ≤ r`, so `e = r - 1 - c`, and
  `w_1 = … = w_p = r` with `1 ≤ p ≤ k`. Take `2 ≤ d ≤ q` with `2d - 5 ≤ q`, `h = rsH N d r ≤ N`,
  `a ≤ q - d + 2` and `b = q - a`. The profile is dead when
  `U + h + h(d - (e+1)) + (N - q) < 1 + Σ_{j=1}^{min(p-1,b)} min(r or r-1, C(b,j)) + d a`.
* `flatTopPat` (`ExtFlatTopTail.flat_top_after_wide`, plus a sink of the induced graph on the top layer).
  Assume `w_1 = … = w_a = r`, `w_{a+1} + 1 ≤ q`, `1 ≤ w_{a+2} ≤ r`, `a + 3 ≤ q`, `3 ≤ r`, `r + 2 ≤ q`
  and `a = 1 ∨ r + 3 ≤ q`. Then `w_{a+3} ≥ r`: `L(a+2)` has at most `q` vertices, so it has a sink, and
  every head of that sink lies in `L(a+3)`.
* `twoWidePat` (`ExtTwoWideHalf.two_wide_half_floor`, `q ≥ 90`, `r ≥ 12`). Take `w_1..w_{m+1} = r`,
  `w_{m+2} = r + i`, `w_{m+3} = r + j` with `i + j ≥ 1` and `m + 4 ≤ q - q/2`. Then
  `w_{m+4} ≥ r - (i + j)`.

`allPat19 = allPat18 || whpPat || recPat || flatTopPat || twoWidePat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

section slots
variable {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ} {last : ℕ}

theorem r19_eq (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    {k : ℕ} (hk : k < ws.length) : (ExtTightDipAndWindow.bfs D V u (k + 1)).card = slot ws last k := by
  rw [bfs_ext_eq]
  have := bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := k + 1) (by omega) (by omega)
  rwa [Nat.add_sub_cancel] at this

theorem r19_le (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last)
    {k : ℕ} (hk : k ≤ ws.length) : (ExtTightDipAndWindow.bfs D V u (k + 1)).card ≤ slot ws last k := by
  rw [bfs_ext_eq]
  have := bfs_card_le (D := D) (V := V) (u := u) exact bound (i := k + 1) (by omega) (by omega)
  rwa [Nat.add_sub_cancel] at this

theorem r19_punc (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    {k : ℕ} (hk : k ≤ ws.length) :
    (ExtMarkedPuncture.puncture D V u k).card = ∑ i ∈ range k, slot ws last i := by
  rw [ExtMarkedPuncture.puncture_card]
  simp only [bfs_ext_eq]
  exact sum_bfs_slot exact k hk

theorem r19_flat (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    {p r : ℕ} (hp : p ≤ ws.length) (hf : ∀ i ∈ range p, slot ws last i = r) :
    ∀ i, 1 ≤ i → i ≤ p → (ExtTightDipAndWindow.bfs D V u i).card = r := by
  intro i i1 ip
  have e := r19_eq (last := last) exact (k := i - 1) (by omega)
  rw [Nat.sub_add_cancel i1] at e
  rw [e]
  exact hf (i - 1) (mem_range.mpr (by omega))

end slots

/-! ### wide_high_prefix_floor -/

def WhpP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  r ≤ q ∧ ∃ k ∈ range ws.length, 1 ≤ k ∧ k + 2 ≤ q - q / 2 ∧ r + 1 ≤ slot ws last k ∧
    k * r ≤ (∑ i ∈ range k, slot ws last i) ∧ k ≤ (∑ i ∈ range k, slot ws last i) - k * r + 1 ∧
    slot ws last (k + 1) + (((∑ i ∈ range k, slot ws last i) - k * r) + (slot ws last k - r)) < r

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WhpP q r ws last) := by
  unfold WhpP; infer_instance

def whpPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WhpP q r ws last)

theorem whpPat_sound (q r : ℕ) : SoundX q r (whpPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨rq, k, km, k1, deep, wide, kr, paid, short⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have cN := r19_eq (last := last) exact km
  have cX : (ExtTightDipAndWindow.bfs D V u (k + 2)).card ≤ slot ws last (k + 1) := r19_le exact bound (k := k + 1) (by omega)
  have pc := r19_punc (last := last) exact (k := k) (by omega)
  have w := ExtSpineFloor.wide_high_prefix_floor (p := (∑ i ∈ range k, slot ws last i) - k * r)
    (j := slot ws last k - r) free hu deg rq k1 deep (by rw [pc]; omega) paid
    (by rw [cN]; omega) (by omega)
  omega

#print axioms whpPat_sound

/-! ### recentered_next_floor -/

def recSum (q r p b : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 (min (p - 1) b), min (if r < q then r else r - 1) (Nat.choose b j)

def RecP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  3 ≤ r ∧ r ≤ q ∧ ∃ k ∈ range ws.length, k + 2 ≤ q ∧ slot ws last k ≤ 2 * q ∧
    slot ws last (k + 1) + 2 ≤ r ∧
    ∃ d ∈ Icc 2 q, 2 * d - 5 ≤ q ∧ rsH (slot ws last k) d r ≤ slot ws last k ∧
      ∃ p ∈ Icc 1 k, (∀ i ∈ range p, slot ws last i = r) ∧
        ∃ a ∈ range (q - d + 3),
          (∑ i ∈ range k, slot ws last i) + rsH (slot ws last k) d r +
              rsH (slot ws last k) d r * (d - ((r - 1 - slot ws last (k + 1)) + 1)) +
              (slot ws last k - q) <
            (1 + recSum q r p (q - a)) + d * a

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RecP q r ws last) := by
  unfold RecP recSum; infer_instance

def recPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (RecP q r ws last)

theorem recPat_sound (q r : ℕ) : SoundX q r (recPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r3, rq, k, km, kq, nq, short, d, dm, win, hN, p, pm, hf, a, am, cut⟩ := of_decide_eq_true h
  rw [mem_range] at km am
  rw [mem_Icc] at dm pm
  have cN := r19_eq (last := last) exact km
  have cX : (ExtTightDipAndWindow.bfs D V u (k + 2)).card ≤ slot ws last (k + 1) := r19_le exact bound (k := k + 1) (by omega)
  have pc := r19_punc (last := last) exact (k := k) (by omega)
  have fl := r19_flat (last := last) exact (p := p) (r := r) (by omega) hf
  have h1 := rsH_one (slot ws last k) d r
  have h2 := rsH_ge (slot ws last k) d r
  have w := ExtRecenteredFloor.recentered_next_floor (k := k) (p := p) (d := d)
    (h := rsH (slot ws last k) d r) (e := r - 1 - slot ws last (k + 1)) (a := a) (b := q - a)
    free hu deg r3 rq pm.1 pm.2 fl kq (by rw [cN]; exact nq) h1 (by rw [cN]; exact hN)
    (by rw [cN]; omega) (by omega) dm.1 dm.2 win (by omega) (by omega)
    (by rw [pc, cN]; unfold recSum at cut; exact cut)
  omega

#print axioms recPat_sound

/-! ### flat_top_after_wide, profile form -/

/-- A flat prefix, a narrow `L(a+1)` and a top `L(a+2)` of width `≤ r`: the next layer has width `≥ r`.
`L(a+2)` sends no arc below itself (`flat_top_after_wide`), and a sink of the induced graph on `L(a+2)`
(at most `q` vertices) sends all its `≥ r` heads into `L(a+3)`. -/
theorem flat_top_next {D : CH.Digraph} {V : Finset ℕ} {u q r a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (r3 : 3 ≤ r) (a1 : 1 ≤ a)
    (budget : a + 3 ≤ q) (slack : r + 2 ≤ q) (deep : a = 1 ∨ r + 3 ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (flat : ∀ i, 1 ≤ i → i ≤ a → (ExtTightDipAndWindow.bfs D V u i).card = r)
    (wide : (ExtTightDipAndWindow.bfs D V u (a + 1)).card + 1 ≤ q)
    (top : (ExtTightDipAndWindow.bfs D V u (a + 2)).card ≤ r)
    (ne : 1 ≤ (ExtTightDipAndWindow.bfs D V u (a + 2)).card) :
    r ≤ (ExtTightDipAndWindow.bfs D V u (a+3)).card := by
  classical
  have noBack := ExtFlatTopTail.flat_top_after_wide free hu r3 a1 budget slack deep deg flat wide top
  have tv : ExtTightDipAndWindow.bfs D V u (a+2) ⊆ V := ExtTightDipAndWindow.bfs_sub hu (a+2)
  obtain ⟨z, zt, sink⟩ := LeanCH.BR.BRq3.exists_sink (free.mono_set tv) (card_pos.mp (by omega)) (by omega)
  have sub : outN D V z ⊆ ExtTightDipAndWindow.bfs D V u (a+3) := by
    intro x hx
    obtain ⟨j, hj, xj⟩ := ExtTightDipAndWindow.bfs_step free hu (a+2) (by omega) (by omega) z zt x hx
    have arc := (mem_outN.mp hx).2
    rcases (by omega : j < a+2 ∨ j = a+2 ∨ j = a+3) with lt | rfl | rfl
    · exact absurd arc (noBack z zt j lt x xj)
    · exact absurd arc (sink x xj)
    · exact xj
  exact (deg z (tv zt)).trans (card_le_card sub)

#print axioms flat_top_next

def FlatTopP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  3 ≤ r ∧ r + 2 ≤ q ∧ ∃ a ∈ range ws.length, 1 ≤ a ∧ a + 2 ≤ ws.length ∧ a + 3 ≤ q ∧
    (a = 1 ∨ r + 3 ≤ q) ∧ slot ws last a + 1 ≤ q ∧ 1 ≤ slot ws last (a + 1) ∧
    slot ws last (a + 1) ≤ r ∧ slot ws last (a + 2) + 1 ≤ r ∧ (∀ i ∈ range a, slot ws last i = r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (FlatTopP q r ws last) := by
  unfold FlatTopP; infer_instance

def flatTopPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (FlatTopP q r ws last)

theorem flatTopPat_sound (q r : ℕ) : SoundX q r (flatTopPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨r3, slack, a, _, a1, alen, budget, deep, wide, ne, top, short, hf⟩ := of_decide_eq_true h
  have c1 := r19_eq (last := last) exact (k := a) (by omega)
  have c2 : (ExtTightDipAndWindow.bfs D V u (a + 2)).card = slot ws last (a + 1) := r19_eq (last := last) exact (k := a + 1) (by omega)
  have c3 : (ExtTightDipAndWindow.bfs D V u (a + 3)).card ≤ slot ws last (a + 2) := r19_le exact bound (k := a + 2) (by omega)
  have fl := r19_flat (last := last) exact (p := a) (r := r) (by omega) hf
  have w := flat_top_next free hu r3 a1 budget slack deep deg fl (by rw [c1]; exact wide)
    (by rw [c2]; exact top) (by rw [c2]; exact ne)
  omega

#print axioms flatTopPat_sound

/-! ### two_wide_half_floor (q ≥ 90) -/

def TwoWideP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  90 ≤ q ∧ 12 ≤ r ∧ r ≤ q ∧ ∃ m ∈ range ws.length, m + 4 ≤ q - q / 2 ∧ m + 3 ≤ ws.length ∧
    r ≤ slot ws last (m + 1) ∧ r ≤ slot ws last (m + 2) ∧
    1 ≤ (slot ws last (m + 1) - r) + (slot ws last (m + 2) - r) ∧
    slot ws last (m + 3) + ((slot ws last (m + 1) - r) + (slot ws last (m + 2) - r)) < r ∧
    (∀ i ∈ range (m + 1), slot ws last i = r)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (TwoWideP q r ws last) := by
  unfold TwoWideP; infer_instance

def twoWidePat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (TwoWideP q r ws last)

theorem twoWidePat_sound (q r : ℕ) : SoundX q r (twoWidePat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨q90, r12, rq, m, _, deep, mlen, wi, wj, paid, short, hf⟩ := of_decide_eq_true h
  have c2 : (ExtTightDipAndWindow.bfs D V u (m + 2)).card = slot ws last (m + 1) := r19_eq (last := last) exact (k := m + 1) (by omega)
  have c3 : (ExtTightDipAndWindow.bfs D V u (m + 3)).card = slot ws last (m + 2) := r19_eq (last := last) exact (k := m + 2) (by omega)
  have c4 : (ExtTightDipAndWindow.bfs D V u (m + 4)).card ≤ slot ws last (m + 3) := r19_le exact bound (k := m + 3) (by omega)
  have fl := r19_flat (last := last) exact (p := m + 1) (r := r) (by omega) hf
  have w := ExtTwoWideHalf.two_wide_half_floor (i := slot ws last (m + 1) - r)
    (j := slot ws last (m + 2) - r) free hu deg q90 r12 rq deep fl (by rw [c2]; omega)
    (by rw [c3]; omega) paid
  omega

#print axioms twoWidePat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat19 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  allPat18 q r ws l || ClaudeReg.whpPat q r ws l || ClaudeReg.recPat q r ws l ||
    ClaudeReg.flatTopPat q r ws l || ClaudeReg.twoWidePat q r ws l

theorem allPat19_sound (q r : ℕ) : SoundX q r (allPat19 q r) := by
  intro D V u ws last free deg hu root exact bound h
  simp only [allPat19, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact allPat18_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.whpPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.recPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.flatTopPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.twoWidePat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat19_sound

/-- Single-rule variants for attribution (`allPat18 || X`). -/
def allPat18whp (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat18 q r ws l || ClaudeReg.whpPat q r ws l
def allPat18rec (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat18 q r ws l || ClaudeReg.recPat q r ws l
def allPat18top (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat18 q r ws l || ClaudeReg.flatTopPat q r ws l

end LeanCH.BR.ClaudeSweep2
