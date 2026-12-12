import checkpoints.direct_capstone.DirectCH.ContactRegular

/-! # A unique common distribution at the two shifted endpoints

For a positive weak law the outgoing and incoming shifted tests
have the same unique probability solution. The proof allows zero
coordinates, where both inequalities are strict in opposite directions.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

structure Saddle (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  lower : ∀ i, 1 ≤ p i + 3 * outgoing D p i
  upper : ∀ i, p i + 3 * incoming D p i ≤ 1
  exact_out : ∀ i, p i + 3 * outgoing D p i = 1 ↔ 0 < p i
  exact_in : ∀ i, p i + 3 * incoming D p i = 1 ↔ 0 < p i

theorem saddle_of_base [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < w i) (base : Base D w) :
    ∃ p, Saddle D p ∧ Tree D p (active p) := by
  obtain ⟨_, q, C⟩ := coupled_reverse hf pos base
  have cap (i) : q i + 3 * incoming D q i ≤ 1 ∧
      (q i + 3 * incoming D q i = 1 ↔ 0 < q i) := coupled_cap C i
  have law (i) : q i + 2 * incoming D q i + outgoing D q i = 1 := by
    have h := C.right i
    rw [show holes (revAdj D) i = holes D i by ext; simp [holes, revAdj, and_comm]] at h
    unfold incoming outgoing
    change (∑ j ∈ inN D i, q j) = _ at h
    linarith only [h, C.unit, mass hf q i]
  refine ⟨q, ⟨C.nn, C.unit, fun i => ?_, fun i => (cap i).1, fun i => ?_, fun i => (cap i).2⟩,
    (tree_of_smaller C (classified _)).reverse⟩
  · linarith only [(cap i).1, law i]
  rw [← (cap i).2]
  constructor <;> intro h <;> linarith only [h, law i]

private theorem masked_unique {z : V → ℝ}
    (mp : ∀ i ∉ S, p i = 0) (mz : ∀ i ∉ S, z i = 0)
    (ep : ∀ i ∈ S, p i + 3 * outgoing D p i = 1)
    (ez : ∀ i ∈ S, z i + 3 * outgoing D z i = 1) : z = p := by
  classical
  let G (i j : V) := i ∈ S ∧ j ∈ S ∧ D i j
  let extend (a : V → ℝ) (i : V) := if i ∈ S then a i else 1
  have eval (a : V → ℝ) (ma : ∀ i ∉ S, a i = 0)
      (ea : ∀ i ∈ S, a i + 3 * outgoing D a i = 1) (i : V) :
      extend a i + 3 * outgoing G (extend a) i = 1 := by
    by_cases hi : i ∈ S
    · have eq : outgoing G (extend a) i = outgoing D a i := by
        simp only [outgoing, outN, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S
        · simp [G, hi, hj, extend]
        simp [G, hj, ma _ hj]
      rw [eq, show extend a i = a i from ite_eq_left hi]
      exact ea _ hi
    simp [extend, hi, outgoing, outN, G]
  have eq := Primitive.shift_unique (D := G) (eval z mz ez) (eval p mp ep)
  funext i
  by_cases hi : i ∈ S
  · simpa [extend, hi] using congrFun eq i
  rw [mz _ hi, mp _ hi]

omit [Fintype V] [DecidableEq V] in
private lemma rigid_pair {a b c d : V → ℝ} {T : Finset V}
    (ap : ∀ i, 0 ≤ a i) (bp : ∀ i, 0 ≤ b i)
    (ac : ∀ i, 1 ≤ c i) (bd : ∀ i, d i ≤ 1)
    (ua : ∑ i ∈ T, a i = 1) (ub : ∑ i ∈ T, b i = 1)
    (cross : (∑ i ∈ T, a i * c i) = ∑ i ∈ T, b i * d i) :
    ∀ i ∈ T, (0 < a i → c i = 1) ∧ (0 < b i → d i = 1) := by
  have lo : (∑ i ∈ T, a i) ≤ ∑ i ∈ T, a i * c i :=
    sum_le_sum fun i _ => le_mul_of_one_le_right (ap i) (ac i)
  have hi : (∑ i ∈ T, b i * d i) ≤ ∑ i ∈ T, b i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (bp i) (bd i)
  intro i hiT
  constructor
  · intro a0
    by_contra ne
    have h := sum_lt_sum (s := T) (fun j _ => le_mul_of_one_le_right (ap j) (ac j))
      ⟨i, hiT, lt_mul_of_one_lt_right a0 ((ac i).lt_of_ne (Ne.symm ne))⟩
    linarith only [h, cross, ua, ub, hi]
  intro b0
  by_contra ne
  have h := sum_lt_sum (s := T) (fun j _ => mul_le_of_le_one_right (bp j) (bd j))
    ⟨i, hiT, mul_lt_of_lt_one_right b0 ((bd i).lt_of_ne ne)⟩
  linarith only [h, cross, ua, ub, lo]

namespace Saddle
variable (P : Saddle D p)
include P

theorem unique_forward (nn : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (fit : ∀ i, 1 ≤ w i + 3 * outgoing D w i) : w = p := by
  have h := rigid_pair P.nn nn fit P.upper P.total unit (transpose_load (D := D) p w)
  exact masked_unique (S := active p) (fun i hi => le_antisymm
    (le_of_not_gt fun g => hi (mem_active.mpr g)) (P.nn i))
    (fun i hi => le_antisymm (le_of_not_gt fun g =>
      hi (mem_active.mpr ((P.exact_in i).mp ((h i (mem_univ _)).2 g)))) (nn i))
    (fun i hi => (P.exact_out i).mpr (mem_active.mp hi))
    (fun i hi => (h i (mem_univ _)).1 (mem_active.mp hi))

theorem unique_reverse (nn : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (fit : ∀ i, w i + 3 * incoming D w i ≤ 1) : w = p := by
  have h := rigid_pair nn P.nn P.lower fit unit P.total (transpose_load (D := D) w p)
  exact masked_unique (D := revAdj D) (S := active p) (fun i hi => le_antisymm
    (le_of_not_gt fun g => hi (mem_active.mpr g)) (P.nn i))
    (fun i hi => le_antisymm (le_of_not_gt fun g =>
      hi (mem_active.mpr ((P.exact_out i).mp ((h i (mem_univ _)).1 g)))) (nn i))
    (fun i hi => (P.exact_in i).mpr (mem_active.mp hi))
    (fun i hi => (h i (mem_univ _)).2 (mem_active.mp hi))

end Saddle
end
end LeanCH.DirectCapstone.Contact
