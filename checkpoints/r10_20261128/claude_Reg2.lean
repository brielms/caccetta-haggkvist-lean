import checkpoints.r10_20261128.claude_LawS
import checkpoints.r10_20261128.claude_Sweep2

/-!
# Registration 2: `nw_floor3` (claude_H3a) in the climb (claude, 30 Nov)

Profile law `(r, q+1, ≤ r-1) ⇒ |L 4| ≥ r` on rows `5 ≤ r ≤ q` (`ClaudeLawS.nw_floor3_payment`),
over the bfs bridge of claude_Reg1. `allPat2 = allPat || nw3Pat`, generic soundness, and the
measurement helpers `row2` / `block2`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-- **No dip after `(r, q+1, ≤ r-1)`**, profile form of `nw_floor3_payment`. -/
theorem nw3_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r5 : 5 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 3 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = q + 1) (h3 : (L 3).card + 1 ≤ r)
    (quota : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (d12 : Disjoint (L 1) (L 2)) (d23 : Disjoint (L 2) (L 3)) (ne : (L 3).Nonempty)
    (dip : (L 4).card + 1 ≤ r) : False := by
  have := ClaudeLawS.nw_floor3_payment L free sub r5 rq depth h1 h2 h3 quota step d12 d23 ne
  omega

#print axioms nw3_no_dip

attribute [aesop safe forward (immediate := [free, sub, r5, rq, depth, h1, h2, h3, quota, step, d12,
  d23, ne, dip]) (rule_sets := [CHGraphFamilies])] nw3_no_dip

/-- Slots `r, q + 1, c, d` with `1 ≤ c ≤ r - 1`, `d ≤ r - 1`, `5 ≤ r ≤ q`, `3 ≤ |ws|`. -/
def NW3P (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  3 ≤ ws.length ∧ slot ws last 0 = r ∧ slot ws last 1 = q + 1 ∧ 1 ≤ slot ws last 2 ∧
    slot ws last 2 + 1 ≤ r ∧ slot ws last 3 + 1 ≤ r ∧ 5 ≤ r ∧ r ≤ q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (NW3P q r ws last) := by
  unfold NW3P; infer_instance

def nw3Pat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (NW3P q r ws last)

theorem nw3Pat_sound (q r : ℕ) : SoundX q r (nw3Pat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨len, s0, s1, s2a, s2, s3, r5, rq⟩ := of_decide_eq_true h
  have c3 : (bfs D V u 3).card = slot ws last 2 :=
    bfs_card_eq (D := D) (V := V) (u := u) (last := last) exact (i := 3) (by omega) (by omega)
  refine nw3_no_dip (bfs D V u) free (bfs_sub hu) r5 rq (fun i _ => bfs_depth i)
    (by rw [bfs_card_eq (last := last) exact (i := 1) (by omega) (by omega)]; exact s0)
    (by rw [bfs_card_eq (last := last) exact (i := 2) (by omega) (by omega)]; exact s1)
    (by rw [c3]; exact s2)
    (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 i3 => bfs_step free hu i i1 (by omega))
    (bfs_disj _ _ (by omega)) (bfs_disj _ _ (by omega))
    (card_pos.mp (by rw [c3]; omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (i := 4) (by omega) (by omega)) 1).trans s3)

#print axioms nw3Pat_sound

end LeanCH.BR.ClaudeReg

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def allPat2 (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := allPat q r ws l || ClaudeReg.nw3Pat q r ws l

theorem allPat2_sound (q r : ℕ) : SoundX q r (allPat2 q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact allPat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.nw3Pat_sound q r D V u ws last free deg hu root exact bound h

#print axioms allPat2_sound

def row2 (q r : ℕ) : String :=
  let n := floorsWith allPat q r
  let m := floorsWith allPat2 q r
  s!"q={q} r={r} qr={q*r} new={ShapeClimbMono.boundOf q r n} +nw3={ShapeClimbMono.boundOf q r m} gap={(q*r:ℤ) - ShapeClimbMono.boundOf q r m} full={fullFloors q r} floors={m} moved={moved n m}"

def block2 (q r : ℕ) : String :=
  let n := floorsWith allPat2 q r
  match (List.range (q - q/2 - 1)).find? (fun k => n.getD (k + 2) 0 < 1 + r * (k + 2)) with
  | none => "all floors full"
  | some k =>
    let F := n.getD (k + 2) 0
    let fs := n.take (k + 2)
    let bank := library q (bankDegree r)
    let T := tableAt q r bank fs k
    let deg := bank.map Comparison.degree
    let s := (List.range (F + 1)).flatMap fun x => if x < fs.getD (k + 1) 0 then [] else
      (List.range (x - fs.getD k 0 + 1)).flatMap fun c =>
        if bank.any (fun b => decide (Pass x c F r b.degree (q * b.degree + 1) (b.left + b.right))) then []
        else ((splits r k (x - 1 - c)).filter
          (fun ws => good fs k ws && !Dead4F T q r deg fs (ws ++ [c]) (F - x) && !allPat2 q r (ws ++ [c]) (F - x))).map
            (fun ws => (x, c, ws ++ [c]))
    s!"  block: radius {k+2}: floor {F} (full {1 + r*(k+2)}); {s.length} survivors; first 12: {s.take 12}"

end LeanCH.BR.ClaudeSweep2
