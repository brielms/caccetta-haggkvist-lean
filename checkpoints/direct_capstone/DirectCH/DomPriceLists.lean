import checkpoints.direct_capstone.DirectCH.DomPrices

/-! # Integer lists as certificates for the sharp fractional domination bound

Each occurrence of a tail spends one unit on all its successors. Each
occurrence of a head collects a unit of incoming load. Repeated labels
are allowed. The two lists need not have the same length.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DomPrices
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]

def increments (p : V → Prop) [DecidablePred p] : List V → ℕ
  | [] => 0
  | j :: js => (if p j then 1 else 0) + increments p js

def weight (ys : List V) (i : V) : ℝ := (ys.count i : ℝ)

omit [Fintype V] in
lemma cons_weight (i : V) (ys : List V) (j : V) :
    weight (i :: ys) j = (if j = i then 1 else 0) + weight ys j := by
  by_cases h : j = i
  · subst j
    simp [weight, add_comm]
  simp [weight, h, Ne.symm h]

lemma weight_total (ys : List V) : ∑ i, weight ys i = (ys.length : ℝ) := by
  induction ys with
  | nil => simp [weight]
  | cons i ys ih =>
    simp only [cons_weight, sum_add_distrib, ih]
    simp [add_comm]

omit [Fintype V] in
lemma weight_off {ys : List V} {i : V} (hi : i ∉ ys) : weight ys i ≤ 0 := by
  simp [weight, List.count_eq_zero_of_not_mem hi]

lemma weight_sum (p : V → Prop) [DecidablePred p] (ys : List V) :
    (∑ i, if p i then weight ys i else 0) = (increments p ys : ℝ) := by
  induction ys with
  | nil => simp [weight, increments]
  | cons i ys ih =>
    simp only [increments, Nat.cast_add, ← ih]
    have val : ((if p i then 1 else 0 : ℕ) : ℝ) =
        ∑ j : V, if j = i then (if p j then (1 : ℝ) else 0) else 0 := by
      simp
    rw [val, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cons_weight]
    split_ifs <;> simp_all

/-- Take one unit for every appearance of a head, allowing repetitions. -/
theorem list_cert {P : Finset V} (ys vs : List V)
    (present : ∀ i ∈ ys, i ∈ P)
    (cap : ∀ j, 1 < increments (fun i => D i j) ys → ForcedSlack D P P j)
    (pay : ∀ i ∈ P, increments (D i) vs ≤
      increments (fun j => i ≠ j ∧ ¬D i j ∧ ¬D j i) ys) :
    Cert D P P (vs.length : ℝ) (weight ys) (weight vs) := by
  refine ⟨fun i hi => weight_off (fun mem => hi (present i mem)), ?_,
    fun j => Nat.cast_nonneg _, (weight_total vs).ge, ?_⟩
  · intro j free
    rw [inLoad, sum_inN_eq, weight_sum]
    exact_mod_cast le_of_not_gt (fun bad => free (cap j bad))
  · intro i hi
    rw [outLoad, sum_outN_eq, nonEdgeLoad, weight_sum, weight_sum]
    exact_mod_cast pay i hi

/-- An inclusion of the surviving parents plus one extra positive
parent is enough to discard an overloaded head. -/
theorem force_of_rows {P : Finset V} {j k i : V}
    (sub : ∀ u, D u k → u ∈ P → D u j) (hi : i ∈ P) (hit : D i j) (miss : ¬ D i k) :
    ForcedSlack D P P j := by
  refine ⟨k, fun u hu => ?_, i, hi, hit, miss⟩
  exact mem_inN.mpr (sub u (mem_inN.mp (mem_inter.mp hu).1) (mem_inter.mp hu).2)

end
end LeanCH.DirectCapstone.DomPrices
