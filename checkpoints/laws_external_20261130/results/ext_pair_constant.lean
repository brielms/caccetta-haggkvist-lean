import checkpoints.laws_external_20261130.results.ext_pair_boundary

namespace LeanCH.BR.ExtPairConstant
open Finset ExtPairSharp ExtPairBoundary

def cubeDegree (q : ℕ) := min q (((q^3-1)/231).sqrt)

/-- Largest degree required at a fixed small cutoff. This includes the four
signed offsets and the capstone-adjacent line after its first base case. -/
def degreeCap (q : ℕ) :=
  max (cubeDegree q)
    (max (q-32) (max (if 228 ≤ q then q-1 else 0)
    (max (if 226 ≤ q then q-2 else 0)
    (max (if 224 ≤ q then q-3 else 0)
    (max (if 222 ≤ q then q-4 else 0)
         (if 52 ≤ q ∧ q%2=0 then (q+6)/2 else 0))))))

def smallDegree (q : ℕ) := (q/2+2)/2
def smallT (q R : ℕ) :=
  let d := smallDegree q
  min (firstDepth q R) ((d*(q/2+2-d)+R-1)/R)
def smallZ (q R : ℕ) :=
  let d := smallDegree q
  min (firstDepth q R) ((d*(q/2+2)-d-R+R-1)/R)

/-- A bounded check of just two explicit polynomials per cutoff, independent
of all levels, width profiles, endpoint pairs, and completion degree searches. -/
private theorem polynomial_certificates : ∀ i : Fin 232,
    Certificate i.val (degreeCap i.val) (smallDegree i.val)
      (smallT i.val (degreeCap i.val)) (smallZ i.val (degreeCap i.val)) := by
  decide +kernel

theorem region_of_degree_cap {q r : ℕ} (rq : r ≤ q) (rc : r ≤ degreeCap q) : PairRegion q r := by
  by_cases large : 232 ≤ q
  · exact region_q_ge_232 rq large
  exact region_of_certificate rq rc (polynomial_certificates ⟨q,by omega⟩)

theorem region_of_231 {q r : ℕ} (rq : r ≤ q) (cube : 231 * r ^ 2 < q ^ 3) : PairRegion q r := by
  apply region_of_degree_cap rq
  apply le_trans (b:=cubeDegree q) _ (le_max_left _ _)
  apply le_min rq
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0<231)).mpr
  rw [Nat.mul_comm]
  omega

theorem optimal_constant (c : ℕ) :
    (∀ q r : ℕ, r ≤ q → c*r^2 < q^3 → PairRegion q r) ↔ 231 ≤ c := by
  constructor
  · intro works
    by_contra! small
    apply ExtPairClosed.diagonal_231_fails
    apply works 231 231 le_rfl
    norm_num
    omega
  · intro large q r rq cube
    exact region_of_231 rq ((Nat.mul_le_mul_right (r^2) large).trans_lt cube)

theorem ch_cubic_231 {q r : ℕ} (rq : r ≤ q) (cube : 231 * r ^ 2 < q ^ 3) :
    ExtRowInduction.CHdegAt q r := ch_pair_region rq (region_of_231 rq cube)

theorem near_diagonal {q r : ℕ}
    (line : (q = r + 1 ∧ 227 ≤ r) ∨ (q = r + 2 ∧ 224 ≤ r) ∨
            (q = r + 3 ∧ 221 ≤ r) ∨ (q = r + 4 ∧ 218 ≤ r)) : PairRegion q r := by
  apply region_of_degree_cap (by rcases line with h|h|h|h <;> omega)
  unfold degreeCap
  rcases line with h|h|h|h
  · rw [ite_eq_left (by omega : 228 ≤ q)]; omega
  · rw [ite_eq_left (by omega : 226 ≤ q)]; omega
  · rw [ite_eq_left (by omega : 224 ≤ q)]; omega
  · rw [ite_eq_left (by omega : 222 ≤ q)]; omega

/-- A uniform upper bound on the start of the eventual interval. -/
theorem region_add_32 {r q : ℕ} (large : r + 32 ≤ q) : PairRegion q r := by
  apply region_of_degree_cap (by omega)
  unfold degreeCap
  omega

/-- Exact eventual threshold, scanning at most 32 offsets for every r. -/
def eventualCutoff (r : ℕ) :=
  r+(range 32).sup (fun i => if PairRegion (r+i) r then 0 else i+1)

theorem eventualCutoff_spec {r b : ℕ} (rb : r ≤ b) :
    (∀ q, b ≤ q → PairRegion q r) ↔ eventualCutoff r ≤ b := by
  classical
  let f (i : ℕ) := if PairRegion (r+i) r then 0 else i+1
  change (∀ q, b ≤ q → PairRegion q r) ↔ r+(range 32).sup f ≤ b
  constructor
  · intro all
    have bound : (range 32).sup f ≤ b-r := by
      apply Finset.sup_le
      intro i _
      by_cases pass : PairRegion (r+i) r
      · simp [f,pass]
      · have before : r+i<b := by by_contra! no; exact pass (all _ no)
        simp only [f,ite_eq_right pass]
        omega
    omega
  · intro cut q bq
    by_cases late : r+32 ≤ q
    · exact region_add_32 late
    by_contra bad
    let i := q-r
    have idx : r+i=q := by dsimp only [i]; omega
    have atI : i ∈ range 32 := mem_range.mpr (by dsimp only [i]; omega)
    have contribution : f i=i+1 := by simp only [f,idx,ite_eq_right bad]
    have one := Finset.le_sup (f:=f) atI
    rw [contribution] at one
    omega

#print axioms region_add_32
#print axioms eventualCutoff_spec
private theorem near_window_base : PairRegion 50 28 := by
  intro k deep half e x _
  obtain ⟨k,hk⟩ := k
  change ExtDeepFloor.K 50 28 < k+2 at deep
  change k+2 ≤ 50-50/2 at half
  have index : ExtDeepFloor.K 50 28=24 := by decide
  have eq : k=23 := by omega
  subst k
  refine ⟨⟨13,by decide⟩,by decide,by change 13 ≤ 23+2; decide,by decide,?_⟩
  revert x e
  simp only
  decide +kernel

theorem near_window {r : ℕ} (hr : 28 ≤ r) : PairRegion (2*r-6) r := by
  by_cases eq : r=28
  · subst r; exact near_window_base
  apply region_of_degree_cap (by omega)
  unfold degreeCap
  rw [ite_eq_left (show 52 ≤ 2*r-6 ∧ (2*r-6)%2=0 by omega)]
  omega

private theorem last_offset_failures :
    ¬ PairRegion 227 226 ∧ ¬ PairRegion 225 223 ∧ ¬ PairRegion 223 220 ∧
    ¬ PairRegion 221 217 ∧ ¬ PairRegion 48 27 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro ok
    have w := ok ⟨112,by decide⟩ (by decide) (by decide) ⟨5,by decide⟩ ⟨0,by decide⟩ (fun _ => rfl)
    revert w; decide +kernel
  · intro ok
    have w := ok ⟨111,by decide⟩ (by decide) (by decide) ⟨5,by decide⟩ ⟨0,by decide⟩ (fun _ => rfl)
    revert w; decide +kernel
  · intro ok
    have w := ok ⟨110,by decide⟩ (by decide) (by decide) ⟨6,by decide⟩ ⟨0,by decide⟩ (fun _ => rfl)
    revert w; decide +kernel
  · intro ok
    have w := ok ⟨109,by decide⟩ (by decide) (by decide) ⟨7,by decide⟩ ⟨0,by decide⟩ (fun _ => rfl)
    revert w; decide +kernel
  · intro ok
    have w := ok ⟨22,by decide⟩ (by decide) (by decide) ⟨2,by decide⟩ ⟨0,by decide⟩ (fun _ => rfl)
    revert w; decide +kernel

theorem exact_offsets {j b : ℕ} (j1 : 1 ≤ j) (j4 : j ≤ 4) :
    (∀ r, b ≤ r → PairRegion (r+j) r) ↔ 230-3*j ≤ b := by
  obtain ⟨a,c,d,e,_⟩ := last_offset_failures
  constructor
  · intro all
    by_contra! small
    interval_cases j
    · exact a (all 226 (by omega))
    · exact c (all 223 (by omega))
    · exact d (all 220 (by omega))
    · exact e (all 217 (by omega))
  · intro hi r hr
    apply near_diagonal
    interval_cases j <;> omega

theorem exact_window_threshold (b : ℕ) :
    (∀ r, b ≤ r → PairRegion (2*r-6) r) ↔ 28 ≤ b := by
  constructor
  · intro all
    by_contra! small
    exact last_offset_failures.2.2.2.2 (all 27 (by omega))
  · intro hb r hr; exact near_window (by omega)

#print axioms exact_offsets
#print axioms exact_window_threshold
#print axioms region_of_231
#print axioms optimal_constant
#print axioms ch_cubic_231
#print axioms near_diagonal
#print axioms near_window
end LeanCH.BR.ExtPairConstant
