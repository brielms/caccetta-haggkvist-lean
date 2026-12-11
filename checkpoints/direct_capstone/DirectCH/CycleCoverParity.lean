import checkpoints.direct_capstone.DirectCH.InverseSign
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Odd and even directed cycle covers

Each cycle of a fixed-point-free permutation contributes a minus sign
to the determinant of negative adjacency. At a least support the odd
covers strictly outnumber the even covers. If three disjoint cycles
cannot fit, an odd cover is Hamiltonian.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
noncomputable section
open Finset
open Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    {a b : V → ℝ}

/-- All spanning permutations whose arcs are present. -/
def covers (D : V → V → Prop) [DecidableRel D] : Finset (Perm V) :=
  univ.filter fun σ => ∀ i, D i (σ i)

lemma mem_covers {σ : Perm V} : σ ∈ covers D ↔ ∀ i, D i (σ i) := by
  simp [covers]

theorem det_cycle_count (loop : ∀ i, ¬ D i i) :
    (-Matrix.of (adjMat D)).det = ∑ σ ∈ covers D, (-1 : ℝ) ^ σ.cycleType.card := by
  rw [← Matrix.det_transpose, Matrix.det_apply', covers, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases h : ∀ i, D i (σ i)
  · have all : σ.support = univ := by
      ext i
      simp only [Perm.mem_support, mem_univ, iff_true]
      exact fun e => loop i (by simpa only [e] using h i)
    have sign : ((σ.sign : ℤ) : ℝ) = (-1 : ℝ) ^ (Fintype.card V + σ.cycleType.card) := by
      rw [σ.sign_of_cycleType, σ.sum_cycleType, all, card_univ]
      simp
    rw [sign, ite_eq_left h]
    simp only [h, adjMat, ↓reduceIte, prod_const, card_univ]
    rw [pow_add, mul_comm (_ ^ Fintype.card V) (_ ^ σ.cycleType.card), mul_assoc,
      ← pow_add, ← two_mul, (even_two_mul (Fintype.card V)).neg_one_pow, mul_one]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hz : ∏ j, -adjMat D j (σ j) = 0 := prod_eq_zero (mem_univ i) (by simp [adjMat, hi])
  rw [hz, mul_zero]

/-- Counting the lengths of the individual cycles in any cover. -/
theorem cover_length (free : IsQFree D q) {σ : Perm V} (cover : σ ∈ covers D) :
    σ.cycleType.card * (q + 1) ≤ Fintype.card V := by
  have path (n : ℕ) (x : V) : hasWalk D n x ((σ ^ n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      exact ⟨_, mem_covers.mp cover x, ih _⟩
  have each (p : Perm V) (hp : p ∈ σ.cycleFactorsFinset) : q + 1 ≤ p.support.card := by
    have size := (Perm.mem_cycleFactorsFinset_iff.mp hp).1.two_le_card_support
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < p.support.card)
    have cycle := σ.pow_mod_card_support_cycleOf_self_apply p.support.card x
    rw [← (Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ p hp x).mpr hx, Nat.mod_self,
      pow_zero, Perm.one_apply] at cycle
    have w := path p.support.card x
    rw [← cycle] at w
    by_contra! short
    exact free _ (by omega) (by omega) x w
  have cmp := sum_le_sum (s := σ.cycleFactorsFinset) (fun p hp => each p hp)
  apply le_trans _ σ.sum_cycleType_le
  rw [σ.cycleType_def, Multiset.card_map, Finset.card_val]
  rw [sum_const, smul_eq_mul, Finset.sum_eq_multiset_sum] at cmp
  exact cmp

variable [Nonempty V] (T : Tight D q a b)
include T

/-- Strict excess of odd cycle covers at every order. -/
theorem Tight.cover_parity :
    ((covers D).filter (fun σ => Even σ.cycleType.card)).card <
      ((covers D).filter (fun σ => Odd σ.cycleType.card)).card := by
  have neg := T.det_negative
  rw [det_cycle_count (isQFree_irrefl (by have := T.right.hq; omega) T.right.free)] at neg
  have count : ∑ σ ∈ covers D, (-1 : ℝ) ^ σ.cycleType.card =
      (((covers D).filter (fun σ => Even σ.cycleType.card)).card : ℝ) -
        ((covers D).filter (fun σ => Odd σ.cycleType.card)).card := by
    rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rcases Nat.even_or_odd σ.cycleType.card with h | h
    · simp [h.neg_one_pow, h, Nat.not_odd_iff_even.mpr h]
    simp [h.neg_one_pow, h, Nat.not_even_iff_odd.mpr h]
  rw [count, sub_neg] at neg
  exact_mod_cast neg

theorem Tight.odd_cover :
    ∃ σ : Perm V, (∀ i, D i (σ i)) ∧ Odd σ.cycleType.card := by
  obtain ⟨σ, hσ⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) T.cover_parity)
  exact ⟨σ, mem_covers.mp (mem_filter.mp hσ).1, (mem_filter.mp hσ).2⟩

/-- Below three times the girth a least support is Hamiltonian. -/
theorem Tight.hamiltonian (small : Fintype.card V < 3 * (q + 1)) :
    ∃ σ : Perm V, (∀ i, D i (σ i)) ∧ σ.IsCycle := by
  obtain ⟨σ, hσ, odd⟩ := T.odd_cover
  have len := (cover_length T.right.free (mem_covers.mpr hσ)).trans_lt small
  have bound := Nat.lt_of_mul_lt_mul_right len
  exact ⟨σ, hσ, Perm.card_cycleType_eq_one.mp (by obtain ⟨k, hk⟩ := odd; omega)⟩

end

end LeanCH.DirectCapstone.UnitLoads
