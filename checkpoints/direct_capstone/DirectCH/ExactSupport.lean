import checkpoints.direct_capstone.DirectCH.PairBypass

/-! # An exact binary matrix formulation of literal CH -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace UnitLoads

variable {q m : ℕ}

/-- Round a scaled real witness. The original mass bound need not
be strict, since the integer test adds the vertex's own price. -/
theorem Failure.not_CH (bad : Failure q m) : ¬ CH.CaccettaHaggkvistConjecture := by
  obtain ⟨hq, hm, D, _, hf, w, pos, fit⟩ := bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨b, _, best⟩ := exists_min_image univ w univ_nonempty
  let s := ((Fintype.card (Fin m) : ℝ) + 1) / w b
  have hs : 0 < s := div_pos (by positivity) (pos b)
  have big : (Fintype.card (Fin m) : ℝ) < s * w b := by
    unfold s
    rw [div_mul_cancel₀ _ (pos b).ne']
    linarith
  let a := fun i => ⌈s * w i⌉₊
  have ha (i) : 0 < a i := by
    have h : 0 < (a i : ℝ) := (mul_pos hs (pos i)).trans_le (Nat.le_ceil _)
    exact_mod_cast h
  apply not_literal_CH_of_oneSided_integer_dual (by omega : 0 < q) D hf a
    (sum_pos (fun i _ => ha i) univ_nonempty)
  intro i _
  apply DegreeProduct.ceil_preserves s hs w w pos i
  apply big.trans_le
  apply mul_le_mul_of_nonneg_left _ hs.le
  linarith only [best i (mem_univ _), fit.1,
    mul_le_mul_of_nonneg_left (fit.2 i) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- Unit weights divided by the minimum degree give the initial
failure at the literal cutoff. -/
theorem failure_of_not_CH (bad : ¬ CH.CaccettaHaggkvistConjecture) : ∃ q m, Failure q m := by
  unfold CH.CaccettaHaggkvistConjecture at bad
  push Not at bad
  obtain ⟨n, r, G, hn, hr, loop, out, no⟩ := bad
  have large : ¬ n ≤ 2 * r := fun h => no (ch_q_le_two hn hr loop out h)
  let q := CH.ceilDiv n r
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have cap : n ≤ q * r := by
    unfold q CH.ceilDiv
    have h := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at h
    have := Nat.mod_lt (n + r - 1) hr
    omega
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨q, n, by omega, hn, chAdj G n, inferInstance, ch_noCycle_to_isQFree loop no,
    fun _ => (r : ℝ)⁻¹, fun _ => inv_pos.mpr rp, ?_, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_iff₀ rp).mpr (by exact_mod_cast cap)
  intro i
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  exact (le_div_iff₀ rp).mpr (by rw [one_mul]; exact_mod_cast ch_minOutdeg_to_finset_card out i)

/-- All subsequent arguments may work on a maximal graph at the least
cutoff and order. Completion preserves all lower bounds. -/
theorem least (bad : ¬ CH.CaccettaHaggkvistConjecture) :
    ∃ q m, 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D) (w : Fin m → ℝ),
      First D q w ∧ ShortReturnComplete D q := by
  classical
  have hex := failure_of_not_CH bad
  let q := Nat.find hex
  have e : ∃ m, Failure q m := Nat.find_spec hex
  let m := Nat.find e
  have prev : Prior q m := by
    intro k l h hk
    rcases h with h | ⟨rfl, h⟩
    · exact h.not_ge (Nat.find_min' hex (show ∃ n, Failure k n from ⟨l, hk⟩))
    exact h.not_ge (Nat.find_min' e hk)
  obtain ⟨hq, hm, D, _, hf, w, pos, fit⟩ := (show Failure q m from Nat.find_spec e)
  obtain ⟨E, sub, he, sat⟩ := exists_shortReturnComplete D hf
  refine ⟨q, m, hm, E, inferInstance, w, ⟨hq, he, ?_, pos, fit.1, ?_⟩, sat⟩
  · rwa [Fintype.card_fin]
  intro i
  have le : outN D i ⊆ outN E i := fun _ h => mem_outN.mpr (sub _ _ (mem_outN.mp h))
  exact (fit.2 i).trans (sum_le_sum_of_subset_of_nonneg le fun j _ _ => (pos j).le)

/-- The concrete configuration supplied by a literal counterexample. -/
structure Tight {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (q : ℕ) (a b : V → ℝ) : Prop where
  right : First D q a
  left : First (revAdj D) q b
  row : ∀ i, ∑ j ∈ outN D i, a j = 1
  col : ∀ j, ∑ i ∈ inN D j, b i = 1
  mass : (∑ i, a i) = ∑ i, b i
  sat : ShortReturnComplete D q

theorem tight_of_not_CH (bad : ¬ CH.CaccettaHaggkvistConjecture) :
    ∃ q m, 3 ≤ q ∧ 2 * q + 3 ≤ m ∧
      ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D) (a b : Fin m → ℝ), Tight D q a b := by
  obtain ⟨q, m, hm, D, _, w, F, sat⟩ := least bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, b, fa, fb, row, col, mass⟩ := F.balanced
  exact ⟨q, m, F.cutoff, by simpa using F.order, D, inferInstance, a, b, fa, fb, row, col, mass, sat⟩

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {a b : V → ℝ}

namespace Tight
variable [Nonempty V] (T : Tight D q a b)
include T

/-- Each edge has a return of length exactly q. -/
theorem covered (x y : V) (e : D x y) : hasWalk D q y x := by
  have hq := T.right.hq
  have free := T.right.free
  have ne : x ≠ y := by rintro rfl; exact isQFree_irrefl (by omega) free _ e
  obtain ⟨z, zx, no⟩ := T.right.separate x y ne
  obtain ⟨k, hk, w⟩ := (T.sat y z).resolve_left no
  have close := hasWalk_append w (show hasWalk D 1 z x from ⟨_, zx, rfl⟩)
  have eq : k + 1 = q := by
    by_contra bad
    exact free (k + 1 + 1) (by omega) (by omega) x ⟨_, e, close⟩
  rwa [← eq]

theorem separate_out (x y : V) (hne : x ≠ y) : ∃ z, D x z ∧ ¬ D y z :=
  T.left.separate x y hne

theorem min_in (j : V) : 2 ≤ (inN D j).card :=
  T.left.branch j

end Tight

open scoped Matrix

/-- Row sums of the ordinary inverse of the binary adjacency matrix. -/
def inversePrices [DecidableEq V] (D : V → V → Prop) [DecidableRel D] : V → ℝ :=
  (Matrix.of (adjMat D))⁻¹ *ᵥ (fun _ => 1)

theorem inversePrices_row [DecidableEq V] (inv : IsUnit (Matrix.of (adjMat D))) (i : V) :
    ∑ j ∈ outN D i, inversePrices D j = 1 := by
  rw [← matVec_adjMat_eq_outN]
  let A := Matrix.of (adjMat D)
  change (A *ᵥ (A⁻¹ *ᵥ fun _ => 1)) i = 1
  rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp inv), Matrix.one_mulVec]

theorem inversePrices_eq [DecidableEq V] (inv : IsUnit (Matrix.of (adjMat D)))
    (row : ∀ i, ∑ j ∈ outN D i, a j = 1) : inversePrices D = a := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr inv
  funext i
  change matVec (adjMat D) (inversePrices D) i = matVec (adjMat D) a i
  rw [matVec_adjMat_eq_outN, matVec_adjMat_eq_outN, row, inversePrices_row inv]

end UnitLoads

open UnitLoads

/-- An exact all-order target on binary matrices alone. Both the
positive row sums and the positive column sums of the inverse may
be assumed, as may maximality and both minimum degrees. -/
theorem literal_CH_iff_inverse_mass :
    CH.CaccettaHaggkvistConjecture ↔
    ∀ (q m : ℕ), 3 ≤ q → 2 * q + 3 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
      ShortReturnComplete D q → (∀ i, 2 ≤ (outN D i).card) → (∀ i, 2 ≤ (inN D i).card) →
      IsUnit (Matrix.of (adjMat D)) →
      (∀ i, 0 < inversePrices D i) → (∀ j, 0 < inversePrices (revAdj D) j) →
      (q : ℝ) < ∑ i, inversePrices D i := by
  constructor
  · intro ch q m hq hm D _ hf _ _ _ inv pos _
    by_contra! le
    have fail : Failure q m := ⟨by omega, by omega, D, inferInstance, hf, inversePrices D,
      pos, le, fun i => (inversePrices_row inv i).ge⟩
    exact fail.not_CH ch
  intro h
  by_contra bad
  obtain ⟨q, m, hq, hm, D, _, a, b, T⟩ := tight_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have ea := inversePrices_eq T.right.invertible T.row
  have eb := inversePrices_eq T.left.invertible (a := b) T.col
  have ht := h q m hq hm D T.right.free T.sat T.right.branch T.min_in T.right.invertible
    (by rw [ea]; exact T.right.pos) (by rw [eb]; exact T.left.pos)
  rw [ea] at ht
  exact ht.not_ge T.right.fits.1

end
end LeanCH.DirectCapstone
