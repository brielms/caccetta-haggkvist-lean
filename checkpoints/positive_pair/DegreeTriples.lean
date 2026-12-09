import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The out-degree and non-neighbor variance identity

The fork count is ordered in the two heads. The independent triple count is
ordered in all three vertices. The counts are twice and six times the usual
unordered counts, respectively.
-/
namespace LeanCH.DegreeTriples
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private def eqBit (i j : V) : ℝ := if i = j then 1 else 0

def edge (A : V → V → Bool) (i j : V) : ℝ := if A i j then 1 else 0

def missing (A : V → V → Bool) (i j : V) : ℝ :=
  if i ≠ j ∧ A i j = false ∧ A j i = false then 1 else 0

def outDegree (A : V → V → Bool) (i : V) : ℝ := ∑ j, edge A i j

def nonNeighbors (A : V → V → Bool) (i : V) : ℝ := ∑ j, missing A i j

private def triples (F : V → V → V → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, F i j k

def orderedForks (A : V → V → Bool) : ℝ :=
  triples fun i j k => edge A i j * edge A i k * missing A j k

def orderedIndependent (A : V → V → Bool) : ℝ :=
  triples fun i j k => missing A i j * missing A i k * missing A j k

private def score (A : V → V → Bool) (i j k : V) : ℝ :=
  3 * (edge A i j * edge A i k) - 3 * (missing A i j * missing A i k) -
  (2 - eqBit j k) * (3 * edge A i j - (1 - eqBit i j)) -
  3 * (edge A i j * edge A i k * missing A j k) +
  missing A i j * missing A i k * missing A j k -
  3 * (eqBit j k * (edge A i j - edge A j i))

omit [Fintype V] in
set_option maxHeartbeats 2000000 in
private theorem score_orbit (A : V → V → Bool)
    (ori : ∀ i j, A i j = true → A j i = false)
    (tri : ∀ i j k, A i j = true → A j k = true → A k i = false) (i j k : V) :
    score A i j k + score A i k j + score A j i k + score A j k i +
      score A k i j + score A k j i = 0 := by
  have loop (u : V) : A u u = false := by
    cases h : A u u with
    | false => rfl
    | true => exact h.symm.trans (ori u u h)
  have forward := tri i j k
  have backward := tri i k j
  by_cases h : i = j
  · subst j
    by_cases l : i = k
    · subst k
      simp [score, missing, edge, eqBit, loop]
    · have ik := ori i k
      cases e : A i k <;> cases f : A k i <;>
        norm_num [score, missing, edge, eqBit, loop, l, Ne.symm l, e, f]
      all_goals simp_all
  by_cases l : i = k
  · subst k
    have ij := ori i j
    cases e : A i j <;> cases f : A j i <;>
      norm_num [score, missing, edge, eqBit, loop, h, Ne.symm h, e, f]
    all_goals simp_all
  by_cases r : j = k
  · subst k
    have ij := ori i j
    cases e : A i j <;> cases f : A j i <;>
      norm_num [score, missing, edge, eqBit, loop, h, Ne.symm h, e, f]
    all_goals simp_all
  have ij := ori i j
  have ik := ori i k
  have jk := ori j k
  cases e : A i j <;> cases f : A j i <;> cases g : A i k <;> cases z : A k i <;>
    cases u : A j k <;> cases v : A k j <;>
    simp_all [score, edge, missing, eqBit, Ne.symm h, Ne.symm l, Ne.symm r] <;> norm_num

omit [DecidableEq V] in
private theorem orbit_sum {F : V → V → V → ℝ}
    (h : ∀ i j k, F i j k + F i k j + F j i k + F j k i +
      F k i j + F k j i = 0) : triples F = 0 := by
  have s12 (G : V → V → V → ℝ) : triples (fun i j k => G j i k) = triples G := sum_comm
  have s23 (G : V → V → V → ℝ) : triples (fun i j k => G i k j) = triples G :=
    sum_congr rfl fun _ _ => sum_comm
  have b := s23 F
  have c := s12 F
  have d := (s12 (fun i j k => F i k j)).trans b
  have e := (s23 (fun i j k => F j i k)).trans c
  have f := (s12 (fun i j k => F k i j)).trans e
  have add (G H : V → V → V → ℝ) : triples (fun i j k => G i j k + H i j k) =
      triples G + triples H := by simp [triples, sum_add_distrib]
  have z : triples (fun i j k => F i j k + F i k j + F j i k + F j k i +
      F k i j + F k j i) = 0 := by simp [triples, h]
  rw [add, add, add, add, add] at z
  linarith

/-- The degree second-moment identity before subtracting the squared means. -/
theorem second_moment (A : V → V → Bool)
    (ori : ∀ i j, A i j = true → A j i = false)
    (tri : ∀ i j k, A i j = true → A j k = true → A k i = false) :
    let m : ℝ := Fintype.card V
    3 * ((∑ i, outDegree A i ^ 2) - ∑ i, nonNeighbors A i ^ 2) =
      (2 * m - 1) * (3 * (∑ i, outDegree A i) - m * (m - 1)) +
      3 * orderedForks A - orderedIndependent A := by
  classical
  let m : ℝ := Fintype.card V
  have mass (i : V) : ∑ j, eqBit i j = 1 := by simp [eqBit]
  have sums (G : V → V → ℝ) : triples (fun i j k => G i j * G i k) = ∑ i, (∑ j, G i j) ^ 2 := by
    simp [triples, sq, ← mul_sum, ← sum_mul]
  have diag (G : V → V → ℝ) : triples (fun i j k => eqBit j k * G i j) = ∑ i, ∑ j, G i j := by
    simp [triples, ← sum_mul, mass]
  have constant (G : V → V → ℝ) : triples (fun i j k => (2 - eqBit j k) * G i j) =
      (2 * m - 1) * ∑ i, ∑ j, G i j := by
    simp [triples, ← sum_mul, sum_sub_distrib, mass, ← mul_sum, m, mul_comm]
  have symm : (∑ i : V, ∑ j : V, edge A j i) = ∑ i, ∑ j, edge A i j := sum_comm
  have z := orbit_sum (score_orbit A ori tri)
  have sub (G H : V → V → V → ℝ) : triples (fun i j k => G i j k - H i j k) =
      triples G - triples H := by simp [triples, sum_sub_distrib]
  have add (G H : V → V → V → ℝ) : triples (fun i j k => G i j k + H i j k) =
      triples G + triples H := by simp [triples, sum_add_distrib]
  have smul (G : V → V → V → ℝ) : triples (fun i j k => 3 * G i j k) = 3 * triples G := by
    simp [triples, ← mul_sum]
  unfold score at z
  rw [sub, add, sub, sub, sub, smul, smul, smul, smul, sums, sums, constant, diag] at z
  simp only [sum_sub_distrib, ← mul_sum, symm, sub_self, mass, sum_const, card_univ, nsmul_eq_mul] at z
  dsimp only
  unfold outDegree nonNeighbors orderedForks orderedIndependent
  dsimp [m] at z
  linear_combination z

private theorem sum_missing (A : V → V → Bool)
    (ori : ∀ i j, A i j = true → A j i = false) :
    (∑ i, nonNeighbors A i) = (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) -
      2 * ∑ i, outDegree A i := by
  classical
  have parts (i j : V) : missing A i j = 1 - eqBit i j - edge A i j - edge A j i := by
    by_cases h : i = j
    · subst j
      have ii := ori i i
      cases e : A i i <;> simp_all [missing, eqBit, edge]
    · have ij := ori i j
      cases e : A i j <;> cases f : A j i <;> simp_all [missing, eqBit, edge]
  have swap : (∑ i : V, ∑ j : V, edge A j i) = ∑ i, ∑ j, edge A i j := sum_comm
  unfold nonNeighbors outDegree
  simp_rw [parts]
  simp [sum_sub_distrib, eqBit, swap]
  ring

noncomputable def mean (f : V → ℝ) : ℝ := (∑ i, f i) / Fintype.card V

noncomputable def variance (f : V → ℝ) : ℝ := (∑ i, f i ^ 2) / Fintype.card V - (mean f) ^ 2

omit [DecidableEq V] in
private theorem variance_nonneg (f : V → ℝ) (hm : 0 < Fintype.card V) : 0 ≤ variance f := by
  have mpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hm
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  rw [card_univ] at cs
  unfold variance mean
  field_simp
  nlinarith only [cs, mpos]

/-- The exact population-variance identity for a triangle-free oriented graph. -/
theorem variance_identity (A : V → V → Bool) (hm : 0 < Fintype.card V)
    (ori : ∀ i j, A i j = true → A j i = false)
    (tri : ∀ i j k, A i j = true → A j k = true → A k i = false) :
    let delta := mean (outDegree A) - (Fintype.card V - 1 : ℝ) / 3
    variance (outDegree A) = variance (nonNeighbors A) + 3 * delta ^ 2 + delta +
      (orderedForks A - orderedIndependent A / 3) / Fintype.card V := by
  have mpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hm
  have moment := second_moment A ori tri
  dsimp only at moment ⊢
  unfold variance mean
  rw [sum_missing A ori]
  linear_combination (norm := (field_simp [mpos.ne']; ring))
    (1 / (3 * (Fintype.card V : ℝ))) * moment

/-- All three degree bounds under the single triple-count inequality. -/
theorem degree_bounds (A : V → V → Bool) (hm : 1 < Fintype.card V)
    (ori : ∀ i j, A i j = true → A j i = false)
    (tri : ∀ i j k, A i j = true → A j k = true → A k i = false)
    (count : orderedIndependent A ≤ 3 * orderedForks A) :
    let a := (Fintype.card V - 1 : ℝ) / 3
    let mu := mean (outDegree A)
    let var := variance (outDegree A)
    2 * (max 0 (mu - a)) ^ 2 ≤ var ∧ 2 / 3 * (mu - a) ≤ var ∧
      (mu ^ 2 - a ^ 2) / (Fintype.card V - 1 : ℝ) ≤ var := by
  dsimp only
  let m : ℝ := Fintype.card V
  let a := (m - 1) / 3
  let mu := mean (outDegree A)
  let var := variance (outDegree A)
  change 2 * (max 0 (mu - a)) ^ 2 ≤ var ∧ 2 / 3 * (mu - a) ≤ var ∧
    (mu ^ 2 - a ^ 2) / (m - 1) ≤ var
  have m2 : 2 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 2 ≤ Fintype.card V by omega)
  have mpos : 0 < m := by linarith
  have bpos : 0 < m - 1 := by linarith
  have ordpos : 0 < Fintype.card V := by omega
  have varpos : 0 ≤ var := variance_nonneg _ ordpos
  have mup : 0 ≤ mu := div_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun j _ => show 0 ≤ edge A i j by
      unfold edge
      split <;> norm_num) mpos.le
  have g := variance_identity A ordpos ori tri
  change var = variance (nonNeighbors A) + 3 * (mu - a) ^ 2 + (mu - a) +
    (orderedForks A - orderedIndependent A / 3) / m at g
  have more : 3 * (mu - a) ^ 2 + (mu - a) ≤ var := by
    linarith only [g, variance_nonneg (nonNeighbors A) ordpos,
      div_nonneg (by linarith only [count] : 0 ≤ orderedForks A - orderedIndependent A / 3) mpos.le]
  by_cases h : 0 ≤ mu - a
  · rw [max_eq_right h]
    refine ⟨by nlinarith [sq_nonneg (mu - a)], by nlinarith [sq_nonneg (mu - a)], ?_⟩
    apply (div_le_iff₀ bpos).mpr
    have exp : mu ^ 2 - a ^ 2 = (mu - a) ^ 2 + 2 / 3 * (mu - a) * (m - 1) := by
      dsimp [a]
      ring
    rw [exp]
    nlinarith only [mul_le_mul_of_nonneg_right more bpos.le,
      mul_nonneg (sq_nonneg (mu - a)) (show 0 ≤ 3 * (m - 1) - 1 by linarith),
      mul_nonneg h bpos.le]
  · rw [max_eq_left (le_of_not_ge h)]
    have d : mu ≤ a := by linarith
    refine ⟨by simpa using varpos, by linarith, ?_⟩
    exact (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ mup d 2)) bpos.le).trans varpos

/-- If each triple contains a pair which are equal or adjacent, its independent
triple count vanishes and the triple-count hypothesis of `degree_bounds` holds. -/
theorem count_of_no_independent_triple (A : V → V → Bool)
    (h : ∀ i j k, missing A i j = 0 ∨ missing A i k = 0 ∨ missing A j k = 0) :
    orderedIndependent A ≤ 3 * orderedForks A := by
  have zero (i j k : V) : missing A i j * missing A i k * missing A j k = 0 := by
    rcases h i j k with h | h | h <;> simp [h]
  have none : orderedIndependent A = 0 := by simp [orderedIndependent, triples, zero]
  have edge_nn (i j : V) : 0 ≤ edge A i j := by
    unfold edge
    split <;> norm_num
  have missing_nn (i j : V) : 0 ≤ missing A i j := by
    unfold missing
    split <;> norm_num
  have forks : 0 ≤ orderedForks A := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    sum_nonneg fun k _ => mul_nonneg (mul_nonneg (edge_nn i j) (edge_nn i k)) (missing_nn j k)
  rw [none]
  linarith

end LeanCH.DegreeTriples

/-- info: 'LeanCH.DegreeTriples.count_of_no_independent_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DegreeTriples.count_of_no_independent_triple

/-- info: 'LeanCH.DegreeTriples.variance_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DegreeTriples.variance_identity

/-- info: 'LeanCH.DegreeTriples.degree_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DegreeTriples.degree_bounds

