-- Compiled in import order by checkpoints/shen_extension/check_capstone.sh.
import checkpoints.r10_20261128.r10mod.R10Base
import checkpoints.r10_20261128.claude_Reg1

/-!
# Sweep 2: what the registered payment laws buy in the climb (claude, 29 Nov)

`allPat q r` is the six old layer laws (`Probe4.pat`) together with the new patterns of
claude_Reg1 (`newPat`: flat-prefix no-dip on every row, unit-wide and multi-unit no-dip).
`allPat_sound` and `allBound_sound` are generic in `q`, `r`. The `#eval` lines are measurements
only: base climb, old six laws, old + new laws, per `(q, r)`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion CHRuleCatalog ProjectedQuotaTransfer
open RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast
open R10Close
open ShapeClimbAt (library_bankAt)

def allPat (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool := Probe4.pat q r ws l || ClaudeReg.newPat q r ws l

theorem allPat_sound (q r : ℕ) : SoundX q r (allPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Probe4.pat_sound q r D V u ws last free deg hu root exact bound h
  · exact ClaudeReg.newPat_sound q r D V u ws last free deg hu root exact bound h

/-- Floors at radii `0 … q - q/2` from the climb with old + new laws. -/
def floorsA (q r : ℕ) : List ℕ :=
  ShapeClimbX.layersX (allPat q r) q r (library q (bankDegree r))
    (ShapeClimbMono.seedAt q r (bankDegree r) (q - q/2 - 1)) (q - q/2 - 1)

def allBound (q r : ℕ) : ℕ := if 2 ≤ q ∧ 1 ≤ r then ShapeClimbMono.boundOf q r (floorsA q r) else 0

theorem floorsA_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ∀ i, Floor q r i ((floorsA q r).getD i 0) := by
  have pf : 0 < projectionFloor := Nat.succ_pos _
  have known : ∀ q' t, t ≤ bankDegree r → NoHost q' t := fun q' t ht =>
    ShapeClimbMono.lower_hosts_every q' t (by
      have := ht.trans (min_le_right (r - 1) (projectionFloor - 1))
      omega)
  have cr : bankDegree r < r := lt_of_le_of_lt (min_le_left ..) (by omega)
  have bank := library_bankAt (r := r) hq cr (known q)
  have seeds := ShapeClimbMono.seedAt_sound (q := q) (K := q - q/2 - 1) cr known
  exact (ShapeClimbX.layersX_sound (allPat_sound q r) (by omega) bank seeds _ (by omega)).2

/-- Every `q`-free digraph of minimum out-degree `r` has more than `allBound q r` labels. -/
theorem allBound_sound {q r : ℕ} {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V q)
    (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) : allBound q r < V.card := by
  unfold allBound
  split
  next h => exact ShapeClimbMono.boundOf_sound h.1 (floorsA_sound h.1 h.2) free ne deg
  next => exact card_pos.mpr ne

#print axioms allPat_sound
#print axioms allBound_sound

/-! ### Measurements (pruned evaluation; `layersXF_eq` makes it the same list) -/

def floorsWith (X : ℕ → ℕ → List ℕ → ℕ → Bool) (q r : ℕ) : List ℕ :=
  ShapeClimbX.layersXF (X q r) q r (library q (bankDegree r))
    (ShapeClimbMono.seedAtF q r (bankDegree r) (q - q/2 - 1)) (q - q/2 - 1)

def fullFloors (q r : ℕ) : List ℕ := (List.range (q - q/2 + 1)).map (fun i => 1 + r * i)

def moved (a b : List ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range a.length).filter (fun i => a.getD i 0 ≠ b.getD i 0)).map (fun i => (i, a.getD i 0, b.getD i 0))

def row (q r : ℕ) : String :=
  let b := floorsWith (fun _ _ _ _ => false) q r
  let o := floorsWith Probe4.pat q r
  let n := floorsWith allPat q r
  let bb := ShapeClimbMono.boundOf q r b
  let ob := ShapeClimbMono.boundOf q r o
  let nb := ShapeClimbMono.boundOf q r n
  s!"q={q} r={r} q-r={(q:ℤ)-r} qr={q*r} base={bb} old={ob} new={nb} gap={(q*r:ℤ)-nb} full={fullFloors q r} old={o} new={n} moved(old->new)={moved o n}"

/-- Survivors at radius `k + 2` and value `F` for the climb with `allPat`. -/
def survivorsA (q r k : ℕ) (fs : List ℕ) (F : ℕ) : List (ℕ × ℕ × List ℕ) :=
  let bank := library q (bankDegree r)
  let T := tableAt q r bank fs k
  let deg := bank.map Comparison.degree
  (List.range (F + 1)).flatMap fun x => if x < fs.getD (k + 1) 0 then [] else
    (List.range (x - fs.getD k 0 + 1)).flatMap fun c =>
      if bank.any (fun b => decide (Pass x c F r b.degree (q * b.degree + 1) (b.left + b.right))) then []
      else ((splits r k (x - 1 - c)).filter
        (fun ws => good fs k ws && !Dead4F T q r deg fs (ws ++ [c]) (F - x) && !allPat q r (ws ++ [c]) (F - x))).map
          (fun ws => (x, c, ws ++ [c]))

/-- At the first radius `ρ = k + 2 ≤ q - q/2` whose floor is not full, the profiles that block
raising it by one: `(ρ, floor, [(|B_{ρ-1}|, |L_{ρ-1}|, widths L_1 … L_{ρ-1})], next-layer bound)`. -/
def firstBlock (q r : ℕ) : String :=
  let n := floorsWith allPat q r
  match (List.range (q - q/2 - 1)).find? (fun k => n.getD (k + 2) 0 < 1 + r * (k + 2)) with
  | none => "all floors full"
  | some k =>
    let F := n.getD (k + 2) 0
    let s := survivorsA q r k (n.take (k + 2)) F
    s!"radius {k+2}: floor {F} (full {1 + r*(k+2)}); {s.length} survivors; first 12: {s.take 12}"

end LeanCH.BR.ClaudeSweep2
