import checkpoints.r10_20261128.claude_Reg3

/-!
# Registration 4: `lawU_wide_top_payment` (claude_LawS) in the climb (claude, 30 Nov)

Profile `(r^{k-1}, ≤ r+1, ≤ r-2)` impossible for `4 ≤ r ≤ q`, `2 ≤ k`, `k + 1 ≤ r`
(`ClaudeLawS.lawU_wide_top_payment`: `r ≤ |L (k+1)| + 1`). `allPat4 = allPat3 || wideTopPat`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

theorem wide_top_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ r + 1)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (dip : (L (k + 1)).card + 2 ≤ r) : False := by
  have := ClaudeLawS.lawU_wide_top_payment L free sub r4 rq k2 kr depth size wide disj quota step pred
  omega

#print axioms wide_top_no_dip

attribute [aesop safe forward (immediate := [free, sub, r4, rq, k2, kr, depth, size, wide, disj,
  quota, step, pred, dip]) (rule_sets := [CHGraphFamilies])] wide_top_no_dip

def WideTopP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ k + 1 ≤ r ∧ (∀ i ∈ range (k - 1), slot ws last i = r) ∧
    slot ws last (k - 1) ≤ r + 1 ∧ slot ws last k + 2 ≤ r ∧ 4 ≤ r ∧ r ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (WideTopP q r ws last) := by
  unfold WideTopP; infer_instance

def wideTopPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (WideTopP q r ws last)

theorem wideTopPat_sound (q r : ℕ) : SoundX q r (wideTopPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k2, kr, run, wide, dip, r4, rq⟩ := of_decide_eq_true h
  rw [mem_range] at km
  refine wide_top_no_dip (bfs D V u) free (bfs_sub hu) r4 rq k2 kr (fun i _ => bfs_depth i)
    (fun i i1 ik => by
      rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega)))
    ((bfs_card_eq (last := last) exact (by omega) (by omega)).trans_le wide)
    (bfs_disj _ _ (by omega))
    (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (bfs_pred free (by omega) hu k (by omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (by omega) (by omega)) 2).trans dip)

#print axioms wideTopPat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
def allPat4 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat3 q r ws l || ClaudeReg.wideTopPat q r ws l

theorem allPat4_sound (q r : ℕ) : ShapeClimbX.SoundX q r (allPat4 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat3_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.wideTopPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat4_sound

def row4 (q r : ℕ) : String :=
  let n := floorsWith allPat3 q r
  let m := floorsWith allPat4 q r
  s!"q={q} r={r} qr={q*r} allPat3={ShapeClimbMono.boundOf q r n} +wideTop={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} floors={m} moved={moved n m}"
end LeanCH.BR.ClaudeSweep2
