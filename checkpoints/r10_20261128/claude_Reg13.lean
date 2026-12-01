import checkpoints.r10_20261128.claude_Reg12
import checkpoints.r10_20261128.claude_LawS14m

/-!
# Registration 13: `LP.cvS_cycle_gen` (claude_LawS14) in the climb (claude, 2 Dec)

Range-free and shape-free. With `f_ℓ = w_ℓ + 1 - r` (truncated), `(w_1..w_k | ≤ r-1)` is dead when `3 ≤ r`,
`2 ≤ k`, `k + 1 ≤ q`, `w_k ≥ 1`, `r ≤ w_1 ≤ q`, `w_1 + Σ_{1<ℓ≤k} f_ℓ ≤ q + 1` and
`w_b + Σ_{b<ℓ≤k} f_ℓ ≤ q` for every `2 ≤ b ≤ k`. `allPat13 = allPat12 || cycPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem cvS_cycle_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : ClaudeLawS14.LP D V L q r k u) (ne : (L k).Nonempty)
    (l1 : r ≤ (L 1).card) (w1 : (L 1).card ≤ q)
    (bud1 : (L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 1)
    (bud : ∀ b, 2 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS14.LP.cvS_cycle_gen H ne l1 w1 bud1 bud
  omega

#print axioms cvS_cycle_no_dip

attribute [aesop safe forward (immediate := [H, ne, l1, w1, bud1, bud, dip]) (rule_sets := [CHGraphFamilies])] cvS_cycle_no_dip

def CycP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k + 1 ≤ q ∧ 3 ≤ r ∧ 1 ≤ slot ws last (k - 1) ∧
    slot ws last k + 1 ≤ r ∧ r ≤ slot ws last 0 ∧ slot ws last 0 ≤ q ∧
    slot ws last 0 + ∑ ℓ ∈ Ioc 1 k, (slot ws last (ℓ - 1) + 1 - r) ≤ q + 1 ∧
    ∀ b ∈ Icc 2 k, slot ws last (b - 1) + ∑ ℓ ∈ Ioc b k, (slot ws last (ℓ - 1) + 1 - r) ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (CycP q r ws last) := by
  unfold CycP; infer_instance

def cycPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (CycP q r ws last)

theorem cycPat_sound (q r : ℕ) : SoundX q r (cycPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k2, kq, r3, ne1, dip, l1, w1, bud1, bud⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have cw : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = slot ws last (i - 1) := fun i i1 ik =>
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := i) i1 (by omega)
  have sums : ∀ b, ∑ ℓ ∈ Ioc b k, ((bfs D V u ℓ).card + 1 - r) =
      ∑ ℓ ∈ Ioc b k, (slot ws last (ℓ - 1) + 1 - r) := fun b =>
    Finset.sum_congr rfl (fun ℓ hℓ => by rw [mem_Ioc] at hℓ; rw [cw ℓ (by omega) hℓ.2])
  have H : ClaudeLawS14.LP D V (bfs D V u) q r k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, kq := kq, k2 := k2
      depth := fun i _ => bfs_depth i
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      disj := bfs_disj }
  have c1 := cw 1 le_rfl (by omega)
  exact cvS_cycle_no_dip H (card_pos.mp (by rw [cw k (by omega) le_rfl]; omega))
    (by rw [c1]; exact l1) (by rw [c1]; exact w1) (by rw [c1, sums]; exact bud1)
    (fun b b2 bk => by rw [cw b (by omega) bk, sums]; exact bud b (mem_Icc.mpr ⟨b2, bk⟩))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms cycPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat13 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat12 q r ws l || ClaudeReg.cycPat q r ws l

theorem allPat13_sound (q r : ℕ) : SoundX q r (allPat13 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat12_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.cycPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat13_sound

def row13 (q r : ℕ) : String :=
  let a := floorsWith allPat4 q r
  let c := floorsWith allPat11 q r
  let d := floorsWith allPat12 q r
  let e := floorsWith allPat13 q r
  s!"q={q} r={r} qr={q*r} all4={ShapeClimbMono.boundOf q r a} all11={ShapeClimbMono.boundOf q r c} all12={ShapeClimbMono.boundOf q r d} all13={ShapeClimbMono.boundOf q r e} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r e} floors={e} moved12={moved c d} moved13={moved d e}"

end LeanCH.BR.ClaudeSweep2
