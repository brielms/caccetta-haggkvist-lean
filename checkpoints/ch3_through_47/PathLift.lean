import checkpoints.ch3_through_47.PathCuts

/-! # Weighted expansion of sets of ordered pairs

For integer prices, replace each vertex by an independent set.
Only pairs over distinct nonadjacent vertices are used as gaps.
-/

set_option autoImplicit false
namespace LeanCH.CH3Through47.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {U : Finset (V × V)}
    {w b : V → ℝ}

def pairMass (w : V → ℝ) (U : Finset (V × V)) : ℝ :=
  ∑ p ∈ U, w p.1 * w p.2

def budget (w b : V → ℝ) : ℝ :=
  ∑ i, w i * b i

def rowSet (U : Finset (V × V)) (i : V) : Finset V :=
  univ.filter fun j => (i, j) ∈ U

def reached (D : V → V → Prop) [DecidableRel D] (i : V) (T : Finset V) : Finset V :=
  (rowSet (gaps D) i).filter fun k => ∃ j ∈ T, D j k

lemma row_mem : j ∈ rowSet U i ↔ (i, j) ∈ U := by simp [rowSet]

lemma reach_mem {T : Finset V} :
    y ∈ reached D i T ↔ (i, y) ∈ gaps D ∧ ∃ j ∈ T, D j y := by
  simp only [reached, mem_filter, row_mem]

lemma row_total (U : Finset (V × V)) : (∑ i, (rowSet U i).card) = U.card := by
  have eq : (∑ i, (rowSet U i).card) =
      ∑ p : V × V, if p ∈ U then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    simp [rowSet]
  rw [eq, ← sum_filter]
  simp

lemma pair_rows (w : V → ℝ) (U : Finset (V × V)) :
    pairMass w U = ∑ i, w i * ∑ j ∈ rowSet U i, w j := by
  rw [pairMass, ← univ_inter U, ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [rowSet, sum_filter, mul_sum, mul_ite, mul_zero, mem_filter, mem_univ, true_and]

omit [Fintype V] [DecidableEq V] in
theorem scale_pair (w : V → ℝ) (X : Finset (V × V)) (c : ℝ) :
    pairMass (fun i => c * w i) X = c ^ 2 * pairMass w X := by
  rw [pairMass, pairMass, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

abbrev Copy (n : V → ℕ) := Σ i, Fin (n i)

def repeatPairs (n : V → ℕ) (U : Finset (V × V)) : Finset (Copy n × Copy n) :=
  univ.filter fun p => (p.1.1, p.2.1) ∈ U

def liftD (D : V → V → Prop) (n : V → ℕ) (x y : Copy n) : Prop := D x.1 y.1

instance instLift (D : V → V → Prop) [DecidableRel D] (n : V → ℕ) :
    DecidableRel (liftD D n) :=
  fun x y => inferInstanceAs (Decidable (D x.1 y.1))

variable {n : V → ℕ} {a c : Copy n}

lemma repeat_iff : (a, c) ∈ repeatPairs n U ↔ (a.1, c.1) ∈ U := by simp [repeatPairs]

lemma repeat_size (n : V → ℕ) (U : Finset (V × V)) :
    ((repeatPairs n U).card : ℝ) = pairMass (fun i => (n i : ℝ)) U := by
  rw [pair_rows, ← row_total, Nat.cast_sum, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have each (t : Fin (n i)) :
      ((rowSet (repeatPairs n U) ⟨i, t⟩).card : ℝ) = ∑ j ∈ rowSet U i, (n j : ℝ) := by
    rw [show (rowSet (repeatPairs n U) ⟨i, t⟩).card =
        ∑ y : Copy n, if (i, y.1) ∈ U then (1 : ℕ) else 0 by
          rw [← sum_filter]
          simp [rowSet, repeatPairs]]
    rw [Fintype.sum_sigma, Nat.cast_sum]
    rw [rowSet, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : (i, j) ∈ U <;> simp [h]
  simp_rw [each]
  simp

def fiberAll (n : V → ℕ) (S : Finset V) : Finset (Copy n) := univ.filter fun x => x.1 ∈ S

lemma fiberAll_mem {S : Finset V} : a ∈ fiberAll n S ↔ a.1 ∈ S := by simp [fiberAll]

lemma fiberAll_size (n : V → ℕ) (S : Finset V) :
    ((fiberAll n S).card : ℝ) = ∑ i ∈ S, (n i : ℝ) := by
  rw [fiberAll, card_filter, Fintype.sum_sigma, Nat.cast_sum,
    ← univ_inter S, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

end
end LeanCH.CH3Through47.PathPrune
