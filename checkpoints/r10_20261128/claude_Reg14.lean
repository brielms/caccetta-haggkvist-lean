import checkpoints.r10_20261128.claude_Reg13
import checkpoints.r10_20261128.claude_LawS16m

/-!
# Registration 14: `LP.cvS_cycle_gen2` (claude_LawS16) in the climb (claude, 5 Dec)

Range-free and shape-free. With `f_ℓ = w_ℓ + 1 - r` (truncated), `(w_1..w_k | ≤ r-1)` is dead when `3 ≤ r`,
`3 ≤ k`, `k + 1 ≤ q`, `w_k ≥ 1`, `r ≤ w_1 ≤ q`, `8 ≤ w_1`, `3 ≤ w_2`, `w_1 + 3 ≤ q + r`,
`w_1 + Σ_{1<ℓ≤k} f_ℓ ≤ q + 2`, `w_2 + Σ_{2<ℓ≤k} f_ℓ ≤ q + 1` and `w_b + Σ_{b<ℓ≤k} f_ℓ ≤ q` for every
`3 ≤ b ≤ k`. `allPat14 = allPat13 || cyc2Pat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem cvS_cycle2_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : ClaudeLawS14.LP D V L q r k u) (ne : (L k).Nonempty) (k3 : 3 ≤ k)
    (l1 : r ≤ (L 1).card) (w1 : (L 1).card ≤ q) (l18 : 8 ≤ (L 1).card) (l2 : 3 ≤ (L 2).card)
    (e1 : (L 1).card + 3 ≤ q + r)
    (bud1 : (L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 2)
    (bud2 : (L 2).card + ∑ ℓ ∈ Ioc 2 k, ((L ℓ).card + 1 - r) ≤ q + 1)
    (bud : ∀ b, 3 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, h⟩ := ClaudeLawS16.LP.cvS_cycle_gen2 H ne k3 l1 w1 l18 l2 e1 bud1 bud2 bud
  omega

#print axioms cvS_cycle2_no_dip

attribute [aesop safe forward (immediate := [H, ne, k3, l1, w1, l18, l2, e1, bud1, bud2, bud, dip]) (rule_sets := [CHGraphFamilies])] cvS_cycle2_no_dip

def Cyc2P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 3 ≤ k ∧ k + 1 ≤ q ∧ 3 ≤ r ∧ 1 ≤ slot ws last (k - 1) ∧
    slot ws last k + 1 ≤ r ∧ r ≤ slot ws last 0 ∧ slot ws last 0 ≤ q ∧
    8 ≤ slot ws last 0 ∧ 3 ≤ slot ws last 1 ∧ slot ws last 0 + 3 ≤ q + r ∧
    slot ws last 0 + ∑ ℓ ∈ Ioc 1 k, (slot ws last (ℓ - 1) + 1 - r) ≤ q + 2 ∧
    slot ws last 1 + ∑ ℓ ∈ Ioc 2 k, (slot ws last (ℓ - 1) + 1 - r) ≤ q + 1 ∧
    ∀ b ∈ Icc 3 k, slot ws last (b - 1) + ∑ ℓ ∈ Ioc b k, (slot ws last (ℓ - 1) + 1 - r) ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Cyc2P q r ws last) := by
  unfold Cyc2P; infer_instance

def cyc2Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (Cyc2P q r ws last)

theorem cyc2Pat_sound (q r : ℕ) : SoundX q r (cyc2Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k3, kq, r3, ne1, dip, l1, w1, l18, l2, e1, bud1, bud2, bud⟩ := of_decide_eq_true h
  rw [mem_range] at km
  have cw : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = slot ws last (i - 1) := fun i i1 ik =>
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := i) i1 (by omega)
  have sums : ∀ b, ∑ ℓ ∈ Ioc b k, ((bfs D V u ℓ).card + 1 - r) =
      ∑ ℓ ∈ Ioc b k, (slot ws last (ℓ - 1) + 1 - r) := fun b =>
    Finset.sum_congr rfl (fun ℓ hℓ => by rw [mem_Ioc] at hℓ; rw [cw ℓ (by omega) hℓ.2])
  have H : ClaudeLawS14.LP D V (bfs D V u) q r k u :=
    { free := free, sub := bfs_sub hu, r3 := r3, kq := kq, k2 := by omega
      depth := fun i _ => bfs_depth i
      quota := fun i _ _ v hv => deg v (bfs_sub hu i hv)
      step := fun i i1 ik => bfs_step free hu i i1 (by omega)
      disj := bfs_disj }
  have c1 := cw 1 le_rfl (by omega)
  have c2 : (bfs D V u 2).card = slot ws last 1 := cw 2 (by omega) (by omega)
  exact cvS_cycle2_no_dip H (card_pos.mp (by rw [cw k (by omega) le_rfl]; omega)) k3
    (by rw [c1]; exact l1) (by rw [c1]; exact w1) (by rw [c1]; exact l18) (by rw [c2]; exact l2)
    (by rw [c1]; exact e1) (by rw [c1, sums]; exact bud1) (by rw [c2, sums]; exact bud2)
    (fun b b3 bk => by rw [cw b (by omega) bk, sums]; exact bud b (mem_Icc.mpr ⟨b3, bk⟩))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := k + 1) (by omega) (by omega)) 1).trans dip)

#print axioms cyc2Pat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat14 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat13 q r ws l || ClaudeReg.cyc2Pat q r ws l

theorem allPat14_sound (q r : ℕ) : SoundX q r (allPat14 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat13_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.cyc2Pat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat14_sound

def row14 (q r : ℕ) : String :=
  let a := floorsWith allPat4 q r
  let c := floorsWith allPat11 q r
  let d := floorsWith allPat12 q r
  let e := floorsWith allPat13 q r
  let f := floorsWith allPat14 q r
  s!"q={q} r={r} qr={q*r} all4={ShapeClimbMono.boundOf q r a} all11={ShapeClimbMono.boundOf q r c} all12={ShapeClimbMono.boundOf q r d} all13={ShapeClimbMono.boundOf q r e} all14={ShapeClimbMono.boundOf q r f} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r f} floors={f} moved13={moved d e} moved14={moved e f}"

end LeanCH.BR.ClaudeSweep2
