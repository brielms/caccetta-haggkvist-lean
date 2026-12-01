import checkpoints.r10_20261128.claude_SweepFull
import checkpoints.laws_external_20261130.results.ext_plain_completion

namespace LeanCH.BR.ExtRestartClimb
open Finset BRq2 BRq3 ClaudeSweep2 ShapeClimbX ShapeClimb ShapeClimbFast ShapeClimbAt4
open BypassRepair MixedRadiusCompletion CHRuleCatalog ProjectedQuotaTransfer RecursivePrefixBudget ShapeClimbDead3 R10Close
open ShapeClimbAt (library_bankAt)

/-- Tests the registered rules on the observed prefix and again after each
certified adjacent return. X supplies further degree-generic rules. -/
def base (q r : ℕ) (X : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) :=
  allPat23 q r ws last || X ws last || ExtAdjacentDipPattern.adjacentDipPat q r ws last ||
  ExtPlainCompletion.plainPat q r ws last || ExtDiscountPattern.discountPat q r ws last

def withReturns (q r : ℕ) (X : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) :=
  ExtRestartPattern.iterate q r (base q r X) ws.length ws last

theorem withReturns_sound {q r : ℕ} {X : List ℕ → ℕ → Bool} (hx : SoundX q r X) :
    SoundX q r (withReturns q r X) := by
  have hbase : SoundX q r (base q r X) := by
    intro D V u ws last free deg hu root exact bound hit
    simp only [base,Bool.or_eq_true] at hit
    rcases hit with (((h | h) | h) | h) | h
    · exact allPat23_sound q r D V u ws last free deg hu root exact bound h
    · exact hx D V u ws last free deg hu root exact bound h
    · exact ExtAdjacentDipPattern.adjacentDipPat_sound q r D V u ws last free deg hu root exact bound h
    · exact ExtPlainCompletion.plainPat_sound q r D V u ws last free deg hu root exact bound h
    · exact ExtDiscountPattern.discountPat_sound q r D V u ws last free deg hu root exact bound h
  intro D V u ws last free deg hu root exact bound hit
  exact ExtRestartPattern.iterate_sound hbase ws.length D V u ws last free deg hu root exact bound hit

/-- The integer printed by the optimized climb is a strict order bound
for every certified predicate. -/
theorem measured_bound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (X : ℕ → ℕ → List ℕ → ℕ → Bool) (sound : SoundX q r (X q r))
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V q) (ne : V.Nonempty)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ShapeClimbMono.boundOf q r (floorsWith X q r) < V.card := by
  apply ShapeClimbMono.boundOf_sound hq _ free ne deg
  have eq : floorsWith X q r = ShapeClimbX.layersX (X q r) q r (library q (bankDegree r))
      (ShapeClimbMono.seedAt q r (bankDegree r) (q-q/2-1)) (q-q/2-1) := by
    simp only [floorsWith,ShapeClimbMono.seedAtF,ShapeClimbMono.seedAt,
      ShapeClimbX.layersXF_eq,ShapeClimbFast.layers3F_eq]
  rw [eq]
  have pf : 0 < projectionFloor := Nat.succ_pos _
  have known : ∀ q' t, t ≤ bankDegree r → NoHost q' t := fun q' t ht =>
    ShapeClimbMono.lower_hosts_every q' t (by
      have := ht.trans (min_le_right (r-1) (projectionFloor-1))
      omega)
  have cr : bankDegree r < r := lt_of_le_of_lt (min_le_left ..) (by omega)
  have bank := library_bankAt (r := r) hq cr (known q)
  have seeds := ShapeClimbMono.seedAt_sound (q := q) (K := q-q/2-1) cr known
  exact (ShapeClimbX.layersX_sound sound (by omega) bank seeds _ (by omega)).2

#print axioms withReturns_sound
#print axioms measured_bound
end LeanCH.BR.ExtRestartClimb
