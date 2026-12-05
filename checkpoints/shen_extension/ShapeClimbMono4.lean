import checkpoints.shen_extension.ShapeClimbMono
import checkpoints.shen_extension.ShapeClimbAt4

/-!
# The seeded reach climb with flat runs and dips

`ShapeClimbMono` over the dead test `ShapeClimbDead4.Dead4` instead of `ShapeClimbDead3.Dead3`:

* `layersS4`: the climb `ShapeClimbDead4.climb4` started, at each radius, from the larger of the
  previous floor and a supplied floor `seed` (`layersS4_sound`).
* `seedAt4`: the unseeded climb `ShapeClimbDead4.layers4` at cutoff `q - 1`; its floors hold at
  cutoff `q` (`ShapeClimbMono.floor_of_lower`). The new patterns at cutoff `q - 1` need
  `r < q - 1`; where that fails they never fire and `layers4` is the `Dead3` climb.
* `floorsM4`, `boundM4 q r c := ShapeClimbMono.boundOf q r (floorsM4 q r c)`, `boundM4_sound`.
* The fast twin `boundMF4` over `ShapeClimbAt4.climb4F`, `ShapeClimbAt4.layers4F`
  (`boundMF4_eq`), the guarded bound `guardedBoundM4`, `guardedBoundMF4_eq` and the window
  exclusion `at_completedGM4`.

Everything is generic in `q`, `r` and `c`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ShapeClimbMono4
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion CHRuleCatalog ProjectedQuotaTransfer
open RecursivePrefixBudget ShapeClimbDead4 ShapeClimbMono
open ShapeClimbAt (library_bankAt)

/-! ### The seeded climb with `Dead4` -/

/-- The climb with flat runs and dips, started at each radius from the larger of the previous
floor and `seed`. -/
def layersS4 (q r : ℕ) (bank : List Comparison) (seed : List ℕ) : ℕ → List ℕ
  | 0 => [1, r + 1]
  | k + 1 =>
    let fs := layersS4 q r bank seed k
    let start := max (fs.getD (k + 1) 0) (seed.getD (k + 2) 0)
    fs ++ [climb4 q r k fs bank start (fs.getD (k + 1) 0 + r - start)]

theorem layersS4_sound {q r bank seed} (hq : 1 ≤ q)
    (sound : ∀ b ∈ bank, Valid q b ∧ b.degree ≤ r ∧ NoHost q b.degree)
    (seeds : ∀ i, Floor q r i (seed.getD i 0)) (k : ℕ) (time : k + 1 ≤ q) :
    (layersS4 q r bank seed k).length = k + 2 ∧
      ∀ i, Floor q r i ((layersS4 q r bank seed k).getD i 0) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun i => ?_⟩
    match i with
    | 0 => exact fun D V _ _ u hu => card_pos.mpr ⟨u, self_mem_ball hu⟩
    | 1 =>
      intro D V free deg u hu
      change r + 1 ≤ (ball D V u 1).card
      rw [ReachLedger.ball_one free hq hu]
      have := deg u hu
      omega
    | i + 2 => simpa [layersS4] using (floor_zero : Floor q r (i + 2) 0)
  | succ k ih =>
    obtain ⟨len, floors⟩ := ih (by omega)
    have start : Floor q r (k + 2)
        (max ((layersS4 q r bank seed k).getD (k + 1) 0) (seed.getD (k + 2) 0)) :=
      floor_max
        (fun D V free deg u hu => (floors (k + 1) D V free deg u hu).trans
          (card_le_card (ball_mono_radius (Nat.le_succ (k + 1)))))
        (seeds (k + 2))
    have top : Floor q r (k + 2)
        (climb4 q r k (layersS4 q r bank seed k) bank
          (max ((layersS4 q r bank seed k).getD (k + 1) 0) (seed.getD (k + 2) 0))
          ((layersS4 q r bank seed k).getD (k + 1) 0 + r -
            max ((layersS4 q r bank seed k).getD (k + 1) 0) (seed.getD (k + 2) 0))) := by
      by_cases fit : max ((layersS4 q r bank seed k).getD (k + 1) 0) (seed.getD (k + 2) 0) ≤
          (layersS4 q r bank seed k).getD (k + 1) 0 + r
      · exact climb4_sound (bank := bank) floors time sound _ _ start (by omega)
      · rw [show (layersS4 q r bank seed k).getD (k + 1) 0 + r -
            max ((layersS4 q r bank seed k).getD (k + 1) 0) (seed.getD (k + 2) 0) = 0 by omega]
        exact start
    refine ⟨by simp [layersS4, len], fun i => ?_⟩
    simp only [layersS4]
    rcases Nat.lt_or_ge i (k + 2) with h | h
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact floors i
    · rcases Nat.eq_or_lt_of_le h with rfl | h
      · rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.sub_self]
        exact top
      · rw [List.getD_eq_default _ _ (by simp [len]; omega)]
        exact floor_zero

/-- The floors of the unseeded climb with flat runs and dips at cutoff `q - 1`, when its radii
`0 … K + 1` are in time. -/
def seedAt4 (q r c K : ℕ) : List ℕ :=
  if 3 ≤ q ∧ K + 2 ≤ q then layers4 (q - 1) r (library (q - 1) c) K else []

theorem seedAt4_sound {q r c K} (cr : c < r) (known : ∀ q' t, t ≤ c → NoHost q' t) :
    ∀ i, Floor q r i ((seedAt4 q r c K).getD i 0) := by
  intro i
  unfold seedAt4
  split
  next h =>
    obtain ⟨-, fl⟩ := layers4_sound (q := q - 1) (by omega)
      (library_bankAt (by omega) cr (known (q - 1))) K (by omega)
    exact floor_of_lower (Nat.sub_le q 1) (fl i)
  next => simpa using (floor_zero : Floor q r i 0)

/-- Floors at radii `0 … q/2 + 1` at cutoff `q` with flat runs and dips, seeded from cutoff
`q - 1`. -/
def floorsM4 (q r c : ℕ) : List ℕ :=
  layersS4 q r (library q c) (seedAt4 q r c (q / 2)) (q / 2)

theorem floorsM4_sound {q r c} (hq : 2 ≤ q) (cr : c < r) (known : ∀ q' t, t ≤ c → NoHost q' t) :
    ∀ i, Floor q r i ((floorsM4 q r c).getD i 0) :=
  (layersS4_sound (by omega) (library_bankAt hq cr (known q)) (seedAt4_sound cr known) (q / 2)
    (by omega)).2

/-! ### The order bound -/

/-- The order bound of the seeded climb with flat runs and dips, degree `r`, bank of degrees
`≤ c`. -/
def boundM4 (q r c : ℕ) : ℕ := boundOf q r (floorsM4 q r c)

theorem boundM4_sound {q r c} (hq : 2 ≤ q) (cr : c < r) (known : ∀ q' t, t ≤ c → NoHost q' t)
    {D V} (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    boundM4 q r c < V.card :=
  boundOf_sound hq (floorsM4_sound hq cr known) free ne deg

/-! ### The same number over the pruned evaluation -/

open ShapeClimbFast ShapeClimbAt4 in
def layersSF4 (q r : ℕ) (bank : List Comparison) (seed : List ℕ) : ℕ → List ℕ
  | 0 => [1, r + 1]
  | k + 1 =>
    let fs := layersSF4 q r bank seed k
    let start := max (fs.getD (k + 1) 0) (seed.getD (k + 2) 0)
    fs ++ [climb4F (tableAt q r bank fs k) q r k fs bank start (fs.getD (k + 1) 0 + r - start)]

theorem layersSF4_eq (q r : ℕ) (bank : List Comparison) (seed : List ℕ) :
    ∀ k, layersSF4 q r bank seed k = layersS4 q r bank seed k
  | 0 => rfl
  | k + 1 => by
    simp only [layersSF4, layersS4, ShapeClimbFast.tableAt, layersSF4_eq q r bank seed k,
      ShapeClimbAt4.climb4F_eq]

def seedAtF4 (q r c K : ℕ) : List ℕ :=
  if 3 ≤ q ∧ K + 2 ≤ q then ShapeClimbAt4.layers4F (q - 1) r (library (q - 1) c) K else []

def floorsMF4 (q r c : ℕ) : List ℕ :=
  layersSF4 q r (library q c) (seedAtF4 q r c (q / 2)) (q / 2)

theorem floorsMF4_eq (q r c : ℕ) : floorsMF4 q r c = floorsM4 q r c := by
  simp only [floorsMF4, floorsM4, seedAtF4, seedAt4, layersSF4_eq, ShapeClimbAt4.layers4F_eq]

def boundMF4 (q r c : ℕ) : ℕ := boundOf q r (floorsMF4 q r c)

theorem boundMF4_eq (q r c : ℕ) : boundMF4 q r c = boundM4 q r c := by
  simp only [boundMF4, boundM4, floorsMF4_eq]

/-! ### Guarded bound and window -/

/-- The seeded bound with flat runs and dips, used only at degrees at most `span` above the
closed prefix `limit`. -/
def guardedBoundM4 (q r limit span : ℕ) : ℕ :=
  if r ≤ limit + span then boundM4 q r (min (r - 1) (limit - 1)) else 0

def guardedBoundMF4 (q r limit span : ℕ) : ℕ :=
  if r ≤ limit + span then boundMF4 q r (min (r - 1) (limit - 1)) else 0

theorem guardedBoundMF4_eq (q r limit span : ℕ) :
    guardedBoundMF4 q r limit span = guardedBoundM4 q r limit span := by
  simp only [guardedBoundMF4, guardedBoundM4, boundMF4_eq]

theorem excludedGM4 {p : Input} {limit span} (bad : Bad p)
    (known : ∀ q' t, t < limit → NoHost q' t) :
    ¬ShapeClimbAt3.WindowGWith (guardedBoundM4 (cutoff p) p.s limit span) p.n p.s (cutoff p)
      limit := by
  rintro ⟨cut, pos, lim, npos, paid⟩
  unfold guardedBoundM4 at paid
  split at paid
  · have certificate : GuardedFamilyRules.OrderBound (cutoff p) p.s
        (boundM4 (cutoff p) p.s (min (p.s - 1) (limit - 1))) :=
      ⟨lt_of_lt_of_le bad.order paid, fun _ _ free ne deg => boundM4_sound cut
        (lt_of_le_of_lt (min_le_left ..) (by omega))
        (fun q' t ht => known q' t (by have := ht.trans (min_le_right ..); omega)) free ne deg⟩
    exact GuardedFamilyRules.forbidden bad certificate ⟨le_rfl, le_rfl, by omega⟩
  · omega

theorem at_completedGM4 {p : Input} (bad : Bad p) (span : ℕ) :
    ¬ShapeClimbAt3.WindowGWith (guardedBoundM4 (cutoff p) p.s projectionFloor span) p.n p.s
      (cutoff p) projectionFloor :=
  excludedGM4 bad (fun q' t low => lower_hosts_every q' t low)

#print axioms layersS4_sound
#print axioms boundM4_sound
#print axioms boundMF4_eq
#print axioms guardedBoundMF4_eq
#print axioms at_completedGM4
end LeanCH.BR.ShapeClimbMono4
