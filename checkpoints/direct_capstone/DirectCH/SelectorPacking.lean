import checkpoints.direct_capstone.DirectCH.Selector
import checkpoints.direct_capstone.DirectCH.IntervalPacking

/-! # Selectors from fractional packings of outgoing neighborhoods

The row and column sums of P are q − 2. Its weighted outgoing rows
are bounded by the nonedge relation. Then B = (2I + P) / q is a
stochastic selector, with only nonedge signs needed for the Gram test.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

/-- Rows up to distance q − 2 can be sampled without creating a
reverse arc to the starting point in a q-free graph. -/
def SelectorRadius {V : Type*} (q : ℕ) (D : V → V → Prop) (B : V → V → ℝ) : Prop :=
  ∀ i j, B i j ≠ 0 → ∃ k ≤ q - 2, hasWalk D k i j

namespace SelectorPacking
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  {D : V → V → Prop} [DecidableRel D] {P : V → V → ℝ}

def kernel (q : ℕ) (P : V → V → ℝ) (i j : V) : ℝ :=
  ((if i = j then 2 else 0) + P i j) / q

structure Pack (q : ℕ) (D : V → V → Prop) [DecidableRel D] (P : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : ∀ i, (∑ j, P i j) = (q : ℝ) - 2
  cols : ∀ j, (∑ i, P i j) = (q : ℝ) - 2
  fits : ∀ i k, (∑ j ∈ inN D k, P i j) ≤
    if i ≠ k ∧ ¬ D i k ∧ ¬ D k i then 1 else 0

private lemma entry (hf : IsQFree D 2) (h : Pack q D P)
    (i k : V) (w : ℝ) (nn : i ≠ k → ¬ D i k → ¬ D k i → 0 ≤ w) :
    (∑ j ∈ inN D k, P i j) * w + (if i = k then w else 0) +
      (if D i k then w else 0) + (if D k i then w else 0) ≤ w := by
  have fit := h.fits i k
  have pos : 0 ≤ ∑ j ∈ inN D k, P i j := sum_nonneg fun j _ => h.nn i j
  by_cases eq : i = k
  · subst k
    simp [isQFree_irrefl (by decide : 1 ≤ 2) hf] at fit ⊢
    rw [le_antisymm fit pos]
    simp
  by_cases ij : D i k
  · simp [eq, ij, isQFree_asym le_rfl hf ij] at fit ⊢
    rw [le_antisymm fit pos]
    simp
  by_cases ji : D k i
  · simp [eq, ij, ji] at fit ⊢
    rw [le_antisymm fit pos]
    simp
  simp [eq, ij, ji] at fit ⊢
  exact mul_le_of_le_one_left (nn eq ij ji) fit

private lemma act (hq : 3 ≤ q) (h : Pack q D P) (i : V) (x : V → ℝ) :
    (q : ℝ) * (∑ j, kernel q P i j * selectorCost q D x j) =
      2 * selectorCost q D x i + (∑ j, P i j * x j) +
        q * (∑ k, (∑ j ∈ inN D k, P i j) * x k) - ((q : ℝ) - 2) * ∑ k, x k := by
  have qp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have a (c : V → ℝ) :
      (q : ℝ) * (∑ j, kernel q P i j * c j) = 2 * c i + ∑ j, P i j * c j := by
    rw [mul_sum]
    simp only [kernel, ← mul_assoc, mul_div_cancel₀ _ qp.ne', add_mul, ite_mul, zero_mul,
      sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  have b : (∑ j, P i j * (∑ k ∈ outN D j, x k)) =
      ∑ k, (∑ j ∈ inN D k, P i j) * x k := by
    simp only [sum_inN_eq, sum_outN_eq, sum_mul, mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
    rw [sum_comm]
  have c (j) : P i j * selectorCost q D x j = P i j * x j +
      (q : ℝ) * (P i j * (∑ k ∈ outN D j, x k)) - P i j * (∑ k, x k) := by
    unfold selectorCost
    ring
  rw [a]
  simp_rw [c]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, h.rows, b]
  ring

private lemma row_le (hq : 3 ≤ q) (hf : IsQFree D 2) (h : Pack q D P)
    (i : V) (x : V → ℝ) (nn : ∀ k, i ≠ k → ¬ D i k → ¬ D k i → 0 ≤ x k) :
    (q : ℝ) * (∑ j, kernel q P i j * selectorCost q D x j) ≤
      (∑ j, P i j * x j) - ((q : ℝ) - 2) * x i +
        q * ((∑ k ∈ outN D i, x k) - ∑ k ∈ inN D i, x k) := by
  have b := sum_le_sum (s := univ) fun k _ => entry hf h i k (x k) (nn k)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte] at b
  rw [act hq h, selectorCost, sum_outN_eq, sum_inN_eq D i x]
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

omit [DecidableEq V] in
private lemma gram_average {m : ℕ} {a : ℝ} (P : V → V → ℝ)
    (nn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = a) (hc : ∀ j, ∑ i, P i j = a)
    (v : V → Fin m → ℝ) (G : V → V → ℝ) (eq : ∀ i j, G i j = ∑ t, v i t * v j t) :
    (∑ i, ∑ j, P i j * G i j) ≤ a * ∑ i, G i i := by
  have one (i j) : 2 * (P i j * G i j) ≤ P i j * G i i + P i j * G j j := by
    have le : 2 * G i j ≤ G i i + G j j := by
      rw [eq, eq, eq, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun t _ => by nlinarith [sq_nonneg (v i t - v j t)]
    linarith only [mul_le_mul_of_nonneg_left le (nn i j)]
  have b := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  rw [sum_congr rfl (fun i _ => sum_add_distrib), sum_add_distrib,
    sum_comm (f := fun i j => P i j * G j j)] at b
  simp only [← sum_mul, ← mul_sum, hr, hc] at b
  linarith

/-- The stronger test allows negative inner products on every arc. -/
theorem vector (hq : 3 ≤ q) (hf : IsQFree D 2) (h : Pack q D P)
    {m : ℕ} (v : V → Fin m → ℝ)
    (nn : ∀ i k, i ≠ k → ¬ D i k → ¬ D k i → 0 ≤ ∑ t, v i t * v k t) :
    (∑ i, ∑ j, kernel q P i j *
      selectorCost q D (fun k => ∑ t, v i t * v k t) j) ≤ 0 := by
  let G := fun i k => ∑ t, v i t * v k t
  have swap : (∑ i, ∑ k ∈ outN D i, G i k) = ∑ i, ∑ k ∈ inN D i, G i k := by
    simp only [sum_outN_eq, sum_inN_eq]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show G j i = G i j from sum_congr rfl fun _ _ => mul_comm _ _]
  have le := sum_le_sum (s := univ) fun i _ => row_le hq hf h i (G i) (nn i)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, swap, sub_self, mul_zero,
    add_zero] at le
  have b := gram_average P h.nn h.rows h.cols v G fun _ _ => rfl
  have qp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact nonpos_of_mul_nonpos_right (le.trans (sub_nonpos.mpr b)) qp

theorem bound (hq : 3 ≤ q) (hf : IsQFree D 2) (h : Pack q D P) :
    SelectorBound q D (kernel q P) := by
  have qp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨fun i j => div_nonneg (add_nonneg ?_ (h.nn i j)) qp.le, fun i => ?_,
    fun _ v nn => vector hq hf h v (fun i k _ _ _ => nn i k)⟩
  · split <;> norm_num
  simp only [kernel, ← sum_div, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
    h.rows, add_sub_cancel]
  field_simp

def translates (q : ℕ) (f : Fin (q - 2) → Equiv.Perm V) (i j : V) : ℝ :=
  ∑ a, if f a i = j then 1 else 0

theorem pack_of_permutations (hq : 3 ≤ q) (f : Fin (q - 2) → Equiv.Perm V)
    (apart : ∀ i, Pairwise fun a b => Disjoint (outN D (f a i)) (outN D (f b i)))
    (sep : ∀ i a k, k ∈ outN D (f a i) → i ≠ k ∧ ¬ D i k ∧ ¬ D k i) :
    Pack q D (translates q f) := by
  have cnt : (∑ _a : Fin (q - 2), (1 : ℝ)) = q - 2 := by
    simp [Nat.cast_sub (show 2 ≤ q by omega)]
  refine ⟨fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num, fun i => ?_,
    fun j => ?_, fun i k => ?_⟩
  · unfold translates
    rw [sum_comm]
    simpa using cnt
  · unfold translates
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) cnt
    rw [← Equiv.sum_comp (f a).symm (fun i => if f a i = j then (1 : ℝ) else 0)]
    simp
  let S := fun a => k ∈ outN D (f a i)
  have atMost : (∑ j ∈ inN D k, translates q f i j) =
      ∑ a, if S a then (1 : ℝ) else 0 := by
    unfold translates
    rw [sum_comm]
    simp [S, mem_inN, mem_outN]
  rw [atMost]
  by_cases ex : ∃ a, S a
  · obtain ⟨a, ha⟩ := ex
    rw [ite_eq_left (sep i a k ha), sum_eq_single a, ite_eq_left ha]
    · exact fun b _ ne => ite_eq_right (show ¬ S b from fun hb =>
        disjoint_left.mp (apart i ne) hb ha)
    simp
  push Not at ex
  rw [sum_eq_zero fun a _ => ite_eq_right (ex a)]
  split <;> norm_num

omit [Fintype V] [DecidableRel D] in
theorem radius_of_permutations (f : Fin (q - 2) → Equiv.Perm V)
    (walk : ∀ i a, ∃ d ≤ q - 2, hasWalk D d i (f a i)) :
    SelectorRadius q D (kernel q (translates q f)) := by
  intro i j ne
  by_cases e : i = j
  · exact ⟨0, Nat.zero_le _, e⟩
  by_cases ex : ∃ a, f a i = j
  · obtain ⟨a, rfl⟩ := ex
    exact walk i a
  push Not at ex
  exact (ne (by simp [kernel, translates, e, ex])).elim

open Fin.NatCast
open scoped Fin.CommRing

variable {n r : ℕ}

private lemma arc [NeZero n] (r : ℕ) (i j : Fin n) :
    intervalCirculant n r i j ↔ 1 ≤ (j - i).val ∧ (j - i).val ≤ r := by
  rw [Fin.val_sub, show n - i.val + j.val = j.val + n - i.val by omega]
  rfl

private lemma orient [NeZero n] (hn : 2 * r < n) :
    IsQFree (intervalCirculant n r) 2 := by
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, a, eq⟩ := h
    change j = i at eq
    subst j
    simp [arc] at a
  obtain ⟨j, a, t, b, eq⟩ := h
  change t = i at eq
  subst t
  rw [arc] at a b
  rw [← neg_sub j i, ← zero_sub, Fin.val_sub, Fin.val_zero, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega)] at b
  omega

def middle (q r n : ℕ) [NeZero n] (a : Fin (q - 2)) : Equiv.Perm (Fin n) :=
  Equiv.addRight (((a.val + 1) * r : ℕ) : Fin n)

private lemma position [NeZero n] (_hq : 3 ≤ q) (hn : q * r + 1 ≤ n)
    (i j : Fin n) (a : Fin (q - 2))
    (e : j ∈ outN (intervalCirculant n r) (middle q r n a i)) :
    (a.val + 1) * r < (j - i).val ∧ (j - i).val ≤ (a.val + 2) * r := by
  let u := (a.val + 1) * r
  have ub : u + r ≤ q * r := by
    rw [show u + r = (a.val + 2) * r from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right r (by omega)
  rw [mem_outN, arc] at e
  change 1 ≤ (j - (i + (u : Fin n))).val ∧ (j - (i + (u : Fin n))).val ≤ r at e
  rw [sub_add_eq_sub_sub, Fin.val_sub, Fin.val_natCast, Nat.mod_eq_of_lt (show u < n by omega)] at e
  rw [show (a.val + 2) * r = u + r from Nat.succ_mul _ _]
  change u < _ ∧ _
  by_cases b : u ≤ (j-i).val
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem interval [NeZero n] (hq : 3 ≤ q) (hn : q * r + 1 ≤ n) :
    SelectorBound q (intervalCirculant n r) (kernel q (translates q (middle q r n))) ∧
    SelectorRadius q (intervalCirculant n r) (kernel q (translates q (middle q r n))) := by
  have hr : 2 * r < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right r (show 2 ≤ q by omega)) (by omega)
  constructor
  · apply bound hq (orient hr)
    apply pack_of_permutations hq
    · intro i a b ne
      refine disjoint_left.mpr fun j ha hb => ?_
      obtain ⟨al, au⟩ := position hq hn i j a ha
      obtain ⟨bl, bu⟩ := position hq hn i j b hb
      rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => ne (Fin.ext h)) with lt | gt
      · exact bl.not_ge (au.trans (Nat.mul_le_mul_right r (by omega)))
      exact al.not_ge (bu.trans (Nat.mul_le_mul_right r (by omega)))
    intro i a j e
    obtain ⟨lo, hi⟩ := position hq hn i j a e
    have lb : r < (j - i).val :=
      lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right r (show 1 ≤ a.val + 1 by omega)) lo
    have ub : (j - i).val + r < n := by
      have := Nat.mul_le_mul_right r (show a.val + 2 + 1 ≤ q by omega)
      rw [Nat.succ_mul] at this
      omega
    refine ⟨fun eq => ?_, ?_, ?_⟩
    · subst j
      simp at lb
    · rw [arc]
      omega
    rw [arc, ← neg_sub j i, ← zero_sub, Fin.val_sub, Fin.val_zero,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    omega
  refine radius_of_permutations _ fun i a => ?_
  by_cases zero : r = 0
  · exact ⟨0, Nat.zero_le _, by simp [hasWalk, middle, zero]⟩
  have steps (t : ℕ) (u : Fin n) :
      hasWalk (intervalCirculant n r) t u (u + ((t * r : ℕ) : Fin n)) := by
    induction t generalizing u with
    | zero => simp [hasWalk]
    | succ t ih =>
      refine ⟨u + (r : Fin n), ?_, ?_⟩
      · rw [arc, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Nat.succ_mul, Nat.cast_add, add_comm (((t * r : ℕ) : Fin n)) (r : Fin n), ← add_assoc]
      exact ih _
  exact ⟨a.val + 1, by omega, steps _ _⟩

end SelectorPacking
end
end LeanCH.DirectCapstone
