import checkpoints.direct_capstone.DirectCH.PathCuts

/-! # Weighted expansion of sets of ordered pairs

For integer prices, replace each vertex by an independent set.
The two copies of a vertex need no edges between them. Only pairs
over distinct nonadjacent vertices are used as gaps.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

def pairMass (w : V → ℝ) (U : Finset (V × V)) : ℝ :=
  ∑ p ∈ U, w p.1 * w p.2

def rowSet (U : Finset (V × V)) (i : V) : Finset V :=
  univ.filter fun j => (i, j) ∈ U

def reached (D : V → V → Prop) [DecidableRel D] (i : V) (T : Finset V) : Finset V :=
  (rowSet (gaps D) i).filter fun k => ∃ j ∈ T, D j k

/-- An upper bound for the deficit at each tail. -/
def Covers (D : V → V → Prop) [DecidableRel D] (w b : V → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, (∑ j ∈ T, w j) ≤ (∑ j ∈ reached D i T, w j) + b i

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
      ((rowSet (repeatPairs n U) ⟨i,t⟩).card : ℝ) = ∑ j ∈ rowSet U i, (n j : ℝ) := by
    rw [show (rowSet (repeatPairs n U) ⟨i,t⟩).card =
        ∑ y : Copy n, if (i,y.1) ∈ U then (1 : ℕ) else 0 by
          rw [← sum_filter]
          simp [rowSet, repeatPairs]]
    rw [Fintype.sum_sigma, Nat.cast_sum]
    rw [rowSet, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : (i,j) ∈ U <;> simp [h]
  simp_rw [each]
  simp

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
theorem lift_free (hf : IsQFree D 3) (n : V → ℕ) : IsQFree (liftD D n) 3 := by
  have proj (k : ℕ) (a c : Copy n) :
      hasWalk (liftD D n) k a c → hasWalk D k a.1 c.1 := by
    induction k generalizing a with
    | zero => exact fun h => congrArg Sigma.fst (show a = c from h)
    | succ k ih =>
      rintro ⟨x, h, t⟩
      exact ⟨x.1, h, ih x t⟩
  exact fun k lo hi x h => hf k lo hi x.1 (proj k x x h)

lemma repeat_arrows (D : V → V → Prop) [DecidableRel D] (n : V → ℕ) :
    arrows (liftD D n) = repeatPairs n (arrows D) := by
  ext ⟨x,y⟩
  simp [repeat_iff, liftD]

lemma repeat_charge (D : V → V → Prop) [DecidableRel D] (n : V → ℕ)
    (X : Finset (V × V)) :
    charge (liftD D n) (repeatPairs n X) ⊆ repeatPairs n (charge D X) := by
  rintro ⟨u,v⟩ h
  obtain ⟨e, k, hvk, hku⟩ := mem_charge.mp h
  rw [repeat_arrows] at e
  exact repeat_iff.mpr (mem_charge.mpr ⟨repeat_iff.mp e, k.1,
    repeat_iff.mp hvk, hku⟩)

end
end LeanCH.DirectCapstone.PathPrune
