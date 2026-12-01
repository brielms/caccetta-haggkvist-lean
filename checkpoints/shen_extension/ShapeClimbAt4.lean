import checkpoints.shen_extension.ShapeClimbDead4
import checkpoints.shen_extension.ShapeClimbTight

/-!
# The climb with flat runs and dips at the true degree, fast, with the tight-pair gain

* `layers4F`: the floors `ShapeClimbDead4.layers4` by the depth-first search of
  `ShapeClimbFast` (`go`, `deadAllF`, the reach table `mkT`, the peel skip `peelCap`); proved
  equal (`layers4F_eq`). The new patterns are a cheap extra disjunct of the dead test, so the
  pruning lemma `ShapeClimbFast.dead3_of_cap` carries over (`dead4_of_cap`).
* `boundAt4` (two-ball count and the strict gain of `ShapeClimbAt3`), `boundAt4T` (plus the
  tight-pair gain of `ShapeClimbTight`) over `layers4` and the bank `library q c`;
  soundness `boundAt4T_sound`; the fast number `boundAt4TF`, proved equal (`boundAt4TF_eq`).
* The guarded bound and window for the coverage map, `at_completedG4T`.

Everything is generic in `q`, `r` and `c`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ShapeClimbAt4
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget CHRuleCatalog
open ProjectedQuotaTransfer
open ShapeClimbRoot ShapeClimbDead ShapeClimb ShapeClimbDead2 ShapeClimbDead3 ReachCapacity
open ShapeClimbDead4 ShapeClimbFast
open ShapeClimbAt (library_bankAt)

/-! ### The fast evaluation -/

def Dead4F (T : Tbl) (q r : ℕ) (degrees fs ws : List ℕ) (last : ℕ) : Bool :=
  New4 q r degrees ws last || Dead3F T q r degrees fs ws last

theorem dead4F_eq (q r : ℕ) (degrees fs ws : List ℕ) (last RB EB : ℕ) :
    Dead4F (mkT q r degrees fs RB EB) q r degrees fs ws last = Dead4 q r degrees fs ws last := by
  simp only [Dead4F, Dead4, dead3F_eq, Bool.or_comm]

theorem dead4_of_cap (T : Tbl) (q r : ℕ) (degrees fs : List ℕ) (c last : ℕ) (pre : List ℕ)
    (a : ℕ) (rest : List ℕ) (h : a < peelCap q r degrees pre) :
    Dead4F T q r degrees fs ((pre ++ a :: rest) ++ [c]) last = true := by
  simp only [Dead4F, dead3_of_cap T q r degrees fs c last pre a rest h, Bool.or_true]

def deadAll4F (T : Tbl) (q r : ℕ) (degrees fs : List ℕ) (k x c F : ℕ) : Bool :=
  deadAllF r fs (fun ws => Dead4F T q r degrees fs (ws ++ [c]) (F - x))
    (fun _ => false) (peelCap q r degrees) k (x - 1 - c)

theorem deadAll4F_eq (q r : ℕ) (degrees fs : List ℕ) (RB EB k x c F : ℕ) :
    deadAll4F (mkT q r degrees fs RB EB) q r degrees fs k x c F = deadAll4 q r degrees fs k x c F := by
  rw [deadAll4F, deadAllF_eq _ _ _ _ _
    (fun _ _ h => by simp at h)
    (fun pre a rest h => dead4_of_cap _ q r degrees fs c (F - x) pre a rest h)]
  unfold deadAll4
  refine all_congr' (fun ws _ => ?_)
  rw [dead4F_eq]

def CanRaise4F (T : Tbl) (q r k : ℕ) (fs : List ℕ) (F : ℕ) (bank : List Comparison) : Prop :=
  ∀ x ∈ Icc (fs.getD (k + 1) 0) F, ∀ c ∈ range (x - fs.getD k 0 + 1),
    (bank.any (fun b => decide (Pass x c F r b.degree (q * b.degree + 1) (b.left + b.right))) ||
      deadAll4F T q r (bank.map Comparison.degree) fs k x c F) = true

instance {T q r k fs F bank} : Decidable (CanRaise4F T q r k fs F bank) := by
  unfold CanRaise4F; infer_instance

theorem canRaise4F_iff (q r k : ℕ) (fs : List ℕ) (F : ℕ) (bank : List Comparison) (RB EB : ℕ) :
    CanRaise4F (mkT q r (bank.map Comparison.degree) fs RB EB) q r k fs F bank ↔
      CanRaise4 q r k fs F bank := by
  simp only [CanRaise4F, CanRaise4, deadAll4F_eq]

def climb4F (T : Tbl) (q r k : ℕ) (fs : List ℕ) (bank : List Comparison) (value fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => value
  | fuel + 1 =>
    if CanRaise4F T q r k fs value bank then climb4F T q r k fs bank (value + 1) fuel else value

theorem climb4F_eq (q r k : ℕ) (fs : List ℕ) (bank : List Comparison) (RB EB : ℕ) :
    ∀ fuel value, climb4F (mkT q r (bank.map Comparison.degree) fs RB EB) q r k fs bank value fuel =
      climb4 q r k fs bank value fuel := by
  intro fuel
  induction fuel with
  | zero => intro value; rfl
  | succ n ih =>
    intro value
    simp only [climb4F, climb4]
    by_cases h : CanRaise4 q r k fs value bank
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((canRaise4F_iff ..).mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h), ih]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((canRaise4F_iff ..).mp h'))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]

def layers4F (q r : ℕ) (bank : List Comparison) : ℕ → List ℕ
  | 0 => [1, r + 1]
  | k + 1 =>
    let fs := layers4F q r bank k
    fs ++ [climb4F (tableAt q r bank fs k) q r k fs bank (fs.getD (k + 1) 0) r]

theorem layers4F_eq (q r : ℕ) (bank : List Comparison) :
    ∀ k, layers4F q r bank k = layers4 q r bank k
  | 0 => rfl
  | k + 1 => by
    simp only [layers4F, layers4, tableAt, layers4F_eq q r bank k, climb4F_eq]

theorem layers4_length (q r : ℕ) (bank : List Comparison) :
    ∀ k, (layers4 q r bank k).length = k + 2
  | 0 => rfl
  | k + 1 => by simp [layers4, layers4_length q r bank k]

/-- Earlier floors are kept by later radii. -/
theorem layers4_getD_le (q r : ℕ) (bank : List Comparison) {k K i : ℕ} (kK : k ≤ K)
    (ik : i < k + 2) : (layers4 q r bank K).getD i 0 = (layers4 q r bank k).getD i 0 := by
  induction K, kK using Nat.le_induction with
  | base => rfl
  | succ K kK ih =>
    simp only [layers4]
    rw [List.getD_append _ _ _ _ (by rw [layers4_length]; omega), ih]

/-! ### The order bound -/

def middle4 (q r : ℕ) (bank : List Comparison) : Comparison :=
  let fs := layers4 q r bank (q / 2)
  ⟨r, fs.getD (q / 2) 0, if q - q / 2 = q / 2 then fs.getD (q / 2) 0 else fs.getD (q / 2 + 1) 0⟩

theorem middle4_valid {q r bank} (hq : 2 ≤ q)
    (sound : ∀ b ∈ bank, Valid q b ∧ b.degree ≤ r ∧ NoHost q b.degree) :
    Valid q (middle4 q r bank) := by
  obtain ⟨-, fl⟩ := layers4_sound (by omega : 1 ≤ q) sound (q / 2) (by omega)
  refine ⟨fl (q / 2), ?_⟩
  change Floor q r (q - q / 2) (if q - q / 2 = q / 2 then _ else _)
  split
  next e => simpa only [e] using fl (q / 2)
  next e => simpa only [show q - q / 2 = q / 2 + 1 by omega] using fl (q / 2 + 1)

/-- The top comparison of the climb with flat runs and dips at degree `r`, bank of degrees `≤ c`. -/
def resultAt4 (q r c : ℕ) : Comparison := middle4 q r (library q c)

def strictGainAt4 (q r c : ℕ) (b : Comparison) : Prop :=
  2 * (q / 2 / 2) = q / 2 ∧
    b.left + 2 ≤ 2 * (layers4 q r (library q c) (q / 2 / 2)).getD (q / 2 / 2) 0

instance {q r c b} : Decidable (strictGainAt4 q r c b) := by unfold strictGainAt4; infer_instance

def boundAt4 (q r c : ℕ) : ℕ :=
  let b := resultAt4 q r c
  b.left + b.right + (if strictGainAt4 q r c b then 1 else 0) - 2

theorem resultAt4_valid {q r c} (hq : 2 ≤ q) (cr : c < r) (known : ∀ t, t ≤ c → NoHost q t) :
    Valid q (resultAt4 q r c) :=
  middle4_valid hq (library_bankAt hq cr known)

theorem boundAt4_sound {q r c} (hq : 2 ≤ q) (hr : 0 < r) (cr : c < r)
    (known : ∀ t, t ≤ c → NoHost q t)
    {D V} (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    boundAt4 q r c < V.card := by
  have _ := hr
  let b := resultAt4 q r c
  obtain ⟨left, right⟩ := resultAt4_valid hq cr known
  change Floor q r (q / 2) b.left at left
  change Floor q r (q - q / 2) b.right at right
  change b.left + b.right + (if strictGainAt4 q r c b then 1 else 0) - 2 < V.card
  have pos := card_pos.mpr ne
  split
  next gain =>
    obtain ⟨eq, more⟩ := gain
    obtain ⟨-, bank⟩ := layers4_sound (by omega : 1 ≤ q) (library_bankAt hq cr known) (q / 2 / 2)
      (by omega)
    have size := SharedBankOrderTransfer.strict_order (k := q / 2 / 2) free ne
      (by omega : 2 * (q / 2 / 2) + (q - q / 2) ≤ q) (bank (q / 2 / 2) D V free deg)
      (eq.symm ▸ left D V free deg) (right D V free deg) more
    omega
  next =>
    have size := order_of_floors (by omega : q / 2 + (q - q / 2) ≤ q) left right D V free deg ne
    omega

/-! ### The tight-pair gain -/

def leftAt4 (q r c : ℕ) : ℕ := (resultAt4 q r c).left

def rightAt4 (q r c : ℕ) : ℕ := (resultAt4 q r c).right

def Tight4 (q r c : ℕ) : Prop := q % 2 = 1 ∧ rightAt4 q r c + 1 ≤ leftAt4 q r c + r

instance {q r c} : Decidable (Tight4 q r c) := by unfold Tight4; infer_instance

/-- The order bound of the climb with flat runs and dips, with the tight-pair gain. -/
def boundAt4T (q r c : ℕ) : ℕ :=
  boundAt4 q r c +
    (if ¬strictGainAt4 q r c (resultAt4 q r c) ∧ Tight4 q r c ∧
        2 ≤ leftAt4 q r c + rightAt4 q r c then 1 else 0)

theorem boundAt4T_sound {q r c} (hq : 2 ≤ q) (hr : 0 < r) (cr : c < r)
    (known : ∀ t, t ≤ c → NoHost q t)
    {D V} (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    boundAt4T q r c < V.card := by
  have base := boundAt4_sound hq hr cr known free ne deg
  unfold boundAt4T
  split
  next h =>
    obtain ⟨ns, ⟨odd, gain⟩, two⟩ := h
    obtain ⟨left, right⟩ := resultAt4_valid hq cr known
    change Floor q r (q / 2) (leftAt4 q r c) at left
    change Floor q r (q - q / 2) (rightAt4 q r c) at right
    have e : boundAt4 q r c = leftAt4 q r c + rightAt4 q r c - 2 := by
      show (resultAt4 q r c).left + (resultAt4 q r c).right +
        (if strictGainAt4 q r c (resultAt4 q r c) then 1 else 0) - 2 = _
      simp only [ns, ↓reduceIte]
      rfl
    rw [e]
    by_contra small
    have small' : V.card + 1 ≤ leftAt4 q r c + rightAt4 q r c := by omega
    exact TightPair.tight_pair_false free (by omega : 2*(q/2) ≤ q) ne (left D V free deg)
      (right D V free deg) (c := r + 1)
      (fun v hv => by
        have one : q - 2*(q/2) = 1 := by omega
        rw [one, ReachLedger.ball_one free (by omega) hv]
        have := deg v hv
        omega)
      small' (by omega)
  next => simpa using base

/-- `boundAt4T`, with the floors computed once by `layers4F`. -/
def boundAt4TF (q r c : ℕ) : ℕ :=
  let fs := layers4F q r (library q c) (q / 2)
  let left := fs.getD (q / 2) 0
  let right := if q - q / 2 = q / 2 then fs.getD (q / 2) 0 else fs.getD (q / 2 + 1) 0
  left + right +
      (if 2 * (q / 2 / 2) = q / 2 ∧ left + 2 ≤ 2 * fs.getD (q / 2 / 2) 0 then 1 else 0) - 2 +
    (if ¬(2 * (q / 2 / 2) = q / 2 ∧ left + 2 ≤ 2 * fs.getD (q / 2 / 2) 0) ∧
        (q % 2 = 1 ∧ right + 1 ≤ left + r) ∧ 2 ≤ left + right then 1 else 0)

theorem boundAt4TF_eq (q r c : ℕ) : boundAt4TF q r c = boundAt4T q r c := by
  simp only [boundAt4TF, boundAt4T, Tight4, leftAt4, rightAt4, boundAt4, resultAt4, middle4,
    strictGainAt4, layers4F_eq,
    layers4_getD_le q r (library q c) (Nat.div_le_self (q / 2) 2)
      (by omega : q / 2 / 2 < q / 2 / 2 + 2)]
  congr

theorem boundAt4TF_sound {q r c} (hq : 2 ≤ q) (hr : 0 < r) (cr : c < r)
    (known : ∀ t, t ≤ c → NoHost q t)
    {D V} (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    boundAt4TF q r c < V.card := by
  rw [boundAt4TF_eq]
  exact boundAt4T_sound hq hr cr known free ne deg

/-! ### Guarded bound and window -/

/-- The bound, used only at degrees at most `span` above the closed prefix `limit`. -/
def guardedBoundAt4T (q r limit span : ℕ) : ℕ :=
  if r ≤ limit + span then boundAt4T q r (min (r - 1) (limit - 1)) else 0

def guardedBoundAt4TF (q r limit span : ℕ) : ℕ :=
  if r ≤ limit + span then boundAt4TF q r (min (r - 1) (limit - 1)) else 0

theorem guardedBoundAt4TF_eq (q r limit span : ℕ) :
    guardedBoundAt4TF q r limit span = guardedBoundAt4T q r limit span := by
  simp only [guardedBoundAt4TF, guardedBoundAt4T, boundAt4TF_eq]

theorem excludedG4T {p : Input} {limit span} (bad : Bad p)
    (known : ∀ t, t < limit → NoHost (cutoff p) t) :
    ¬ShapeClimbAt3.WindowGWith (guardedBoundAt4T (cutoff p) p.s limit span) p.n p.s (cutoff p)
      limit := by
  rintro ⟨cut, pos, lim, npos, paid⟩
  unfold guardedBoundAt4T at paid
  split at paid
  · have certificate : GuardedFamilyRules.OrderBound (cutoff p) p.s
        (boundAt4T (cutoff p) p.s (min (p.s - 1) (limit - 1))) :=
      ⟨lt_of_lt_of_le bad.order paid, fun _ _ free ne deg => boundAt4T_sound cut pos
        (lt_of_le_of_lt (min_le_left ..) (by omega))
        (fun t ht => known t (by have := ht.trans (min_le_right ..); omega)) free ne deg⟩
    exact GuardedFamilyRules.forbidden bad certificate ⟨le_rfl, le_rfl, by omega⟩
  · omega

theorem at_completedG4T {p : Input} (bad : Bad p) (span : ℕ) :
    ¬ShapeClimbAt3.WindowGWith (guardedBoundAt4T (cutoff p) p.s projectionFloor span) p.n p.s
      (cutoff p) projectionFloor :=
  excludedG4T bad (available_lower_hosts bad)

#print axioms layers4F_eq
#print axioms boundAt4T_sound
#print axioms boundAt4TF_eq
#print axioms boundAt4TF_sound
#print axioms guardedBoundAt4TF_eq
#print axioms at_completedG4T
end LeanCH.BR.ShapeClimbAt4
