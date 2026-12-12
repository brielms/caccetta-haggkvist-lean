import checkpoints.direct_capstone.DirectCH.NonedgeEnergy

/-! # Nonedge energy from a cover of the complementary rows

Suppose the incidence matrix of off-diagonal nonarcs is a sum of q − 1
row permutations of the adjacency matrix. Then the nonedge energy is
nonnegative for every signed price and every shift. A fractional cover
with the same row and column totals suffices as well. Tight interval
circulants have such a cover by consecutive intervals.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy

open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {q r : ℕ}
  {D : V → V → Prop} [DecidableRel D]

/-- The exact remainder after comparing the centered outgoing loads to
the centered complementary loads. -/
theorem complement_identity (hf : IsQFree D 2) (x : V → ℝ) (t : ℝ)
    (total : (q : ℝ) * (∑ i, ∑ j ∈ outN D i, x j) =
      ((Fintype.card V : ℝ) - 1) * ∑ i, x i) :
    (q : ℝ) * value q D x t =
      (q : ℝ) * (((q : ℝ) - 1) ^ 2 *
        (∑ i, (t - ∑ j ∈ outN D i, x j) ^ 2) -
        ∑ i, (((q : ℝ) - 1) * t - ((∑ j, x j) - x i - ∑ j ∈ outN D i, x j)) ^ 2) +
      ((Fintype.card V : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) * t - ∑ i, x i) ^ 2 := by
  let z := (q : ℝ) * t - ∑ j, x j
  have entry (i : V) :
      (((q : ℝ) - 1) * t - ((∑ j, x j) - x i - ∑ j ∈ outN D i, x j)) ^ 2 =
      (t - ∑ j ∈ outN D i, x j) ^ 2 + z ^ 2 + x i ^ 2 -
      2 * (x i * t - x i * ∑ j ∈ outN D i, x j) +
      2 * z * (x i - t + ∑ j ∈ outN D i, x j) := by
    unfold z
    ring
  have h := sum_congr (s₁ := univ) rfl fun i _ => entry i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul] at h
  rw [value, mass_identity hf, h]
  unfold z
  linear_combination 2 * ((q : ℝ) * t - ∑ j, x j) * total

private lemma value_of_bound [Nonempty V] (hq : 2 ≤ q) (hf : IsQFree D 2)
    (x : V → ℝ) (t : ℝ)
    (total : (q : ℝ) * (∑ i, ∑ j ∈ outN D i, x j) =
      ((Fintype.card V : ℝ) - 1) * ∑ i, x i)
    (bound : (∑ i, (((q : ℝ) - 1) * t -
        ((∑ j, x j) - x i - ∑ j ∈ outN D i, x j)) ^ 2) ≤
      ((q : ℝ) - 1) ^ 2 * ∑ i, (t - ∑ j ∈ outN D i, x j) ^ 2) :
    0 ≤ value q D x t := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < q by linarith)
  rw [complement_identity hf x t total]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr bound))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hqr)) (sq_nonneg _))

/-- A nonnegative matrix with row and column sums q − 1 can act on
outgoing rows to produce their off-diagonal complements. Only its action
on the given signed price is needed here. -/
theorem value_of_fractional_cover [Nonempty V] (hq : 2 ≤ q) (hf : IsQFree D 2)
    (x : V → ℝ) (t : ℝ) (R : V → V → ℝ) (nn : ∀ i j, 0 ≤ R i j)
    (rows : ∀ i, ∑ j, R i j = (q : ℝ) - 1)
    (cols : ∀ j, ∑ i, R i j = (q : ℝ) - 1)
    (cover : ∀ i, (∑ j, R i j * ∑ z ∈ outN D j, x z) =
      (∑ j, x j) - x i - ∑ j ∈ outN D i, x j) :
    0 ≤ value q D x t := by
  have add (f : V → ℝ) :
      (∑ i, ∑ j, R i j * f j) = ((q : ℝ) - 1) * ∑ j, f j := by
    rw [sum_comm]
    simp only [← sum_mul, cols, ← mul_sum]
  apply value_of_bound hq hf
  · have h := add (fun j => ∑ z ∈ outN D j, x z)
    simp only [cover, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    linarith only [h]
  let y (j : V) := t - ∑ z ∈ outN D j, x z
  let b (i : V) := ((q : ℝ) - 1) * t - ((∑ j, x j) - x i - ∑ j ∈ outN D i, x j)
  have action (i : V) : ∑ j, R i j * y j = b i := by
    unfold b y
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rows, cover]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have pos : 0 < (q : ℝ) - 1 := by linarith
  have one (i : V) : b i ^ 2 ≤ ((q : ℝ) - 1) * ∑ j, R i j * y j ^ 2 := by
    have step (j : V) :
        2 * ((q : ℝ) - 1) * b i * (R i j * y j) ≤
        ((q : ℝ) - 1) ^ 2 * (R i j * y j ^ 2) + b i ^ 2 * R i j := by
      nlinarith only [mul_nonneg (nn i j) (sq_nonneg (((q : ℝ) - 1) * y j - b i))]
    have h := sum_le_sum (s := univ) fun j _ => step j
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, rows, action] at h
    apply le_of_mul_le_mul_left _ pos
    linarith only [h]
  have h := sum_le_sum (s := univ) fun i _ => one i
  rw [← mul_sum, add (fun j => y j ^ 2), ← mul_assoc, ← sq] at h
  exact h

/-- The covering permutations can be chosen without reference to the prices. -/
theorem value_of_complement_cover [Nonempty V] (hq : 2 ≤ q) (hf : IsQFree D 2)
    (p : Fin (q - 1) → Equiv.Perm V)
    (cover : ∀ i j, (∑ a, if D (p a i) j then (1 : ℝ) else 0) =
      (if j = i then 0 else 1) - (if D i j then 1 else 0))
    (x : V → ℝ) (t : ℝ) : 0 ≤ value q D x t := by
  let R (i j : V) := ∑ a, if p a i = j then (1 : ℝ) else 0
  have count : (∑ _a : Fin (q - 1), (1 : ℝ)) = (q : ℝ) - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ q)]
  apply value_of_fractional_cover hq hf x t R
  · intro i j
    exact sum_nonneg fun _ _ => by split <;> norm_num
  · intro i
    unfold R
    rw [sum_comm]
    simpa using count
  · intro j
    unfold R
    rw [sum_comm]
    have h (a : Fin (q - 1)) : (∑ i, if p a i = j then (1 : ℝ) else 0) = 1 := by
      simpa using Equiv.sum_comp (p a) (fun i => if i = j then (1 : ℝ) else 0)
    simpa only [h] using count
  intro i
  have h (j : V) :
      ((if j = i then (0 : ℝ) else 1) - (if D i j then 1 else 0)) * x j =
      x j - (if j = i then x j else 0) - (if D i j then x j else 0) := by
    split_ifs <;> ring
  unfold R
  simp only [sum_mul]
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, sum_outN_eq]
  rw [sum_comm]
  have term (j : V) : (∑ a, if D (p a i) j then x j else 0) =
      x j - (if j = i then x j else 0) - (if D i j then x j else 0) := by
    simpa only [← cover i j, sum_mul, ite_mul, one_mul, zero_mul] using h j
  simp only [term, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

private lemma arc_iff {n : ℕ} [NeZero n] (r : ℕ) (i j : Fin n) :
    intervalCirculant n r i j ↔ 1 ≤ (j - i).val ∧ (j - i).val ≤ r := by
  rw [Fin.val_sub, show n - i.val + j.val = j.val + n - i.val by omega]
  rfl

theorem tight_oriented (hq : 2 ≤ q) (r : ℕ) :
    IsQFree (intervalCirculant (q * r + 1) r) 2 := by
  have no (i : Fin (q * r + 1)) : ¬ intervalCirculant (q * r + 1) r i i := by
    simp [arc_iff]
  have asym (i j : Fin (q * r + 1)) (a : intervalCirculant (q * r + 1) r i j)
      (b : intervalCirculant (q * r + 1) r j i) : False := by
    rw [arc_iff] at a b
    rw [← neg_sub j i, ← zero_sub, Fin.val_sub, Fin.val_zero] at b
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at b
    have := Nat.mul_le_mul_right r hq
    omega
  intro k lo hi i w
  interval_cases k
  · obtain ⟨j, a, eq⟩ := w
    change j = i at eq
    exact no i (eq ▸ a)
  obtain ⟨j, a, k, b, eq⟩ := w
  change k = i at eq
  exact asym i j a (eq ▸ b)

/-- Translate by the next, second next, and so on through the last
length-r interval after the outgoing row itself. -/
def tightTranslation (q r : ℕ) (a : Fin (q - 1)) : Equiv.Perm (Fin (q * r + 1)) :=
  Equiv.addRight ⟨(a.val + 1) * r, by
    have := Nat.mul_le_mul_right r (show a.val + 1 ≤ q by omega)
    omega⟩

private lemma translated (a : Fin (q - 1)) (i j : Fin (q * r + 1)) :
    intervalCirculant (q * r + 1) r (tightTranslation q r a i) j ↔
    (a.val + 1) * r < (j - i).val ∧ (j - i).val ≤ (a.val + 2) * r := by
  let k : Fin (q * r + 1) := ⟨(a.val + 1) * r, by
    have := Nat.mul_le_mul_right r (show a.val + 1 ≤ q by omega)
    omega⟩
  have hk : k.val = (a.val + 1) * r := rfl
  have hk' : (a.val + 2) * r = k.val + r := by rw [hk]; ring
  have limit : (a.val + 2) * r ≤ q * r :=
    Nat.mul_le_mul_right r (show a.val + 2 ≤ q by omega)
  rw [arc_iff]
  change 1 ≤ (j - (i + k)).val ∧ (j - (i + k)).val ≤ r ↔ _
  rw [sub_add_eq_sub_sub, Fin.val_sub]
  by_cases lo : k.val ≤ (j - i).val
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private def band (r d a : ℕ) : ℝ :=
  if (a + 1) * r < d ∧ d ≤ (a + 2) * r then 1 else 0

private lemma band_sum (r d n : ℕ) :
    (∑ a ∈ range n, band r d a) =
      (if r < d then (1 : ℝ) else 0) - (if (n + 1) * r < d then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, band, show n + 1 + 1 = n + 2 by omega]
    have h : (n + 1) * r ≤ (n + 2) * r := Nat.mul_le_mul_right r (by omega)
    split_ifs <;> first | ring1 | omega

theorem tight_cover (hq : 2 ≤ q) (r : ℕ) (i j : Fin (q * r + 1)) :
    (∑ a, if intervalCirculant (q * r + 1) r (tightTranslation q r a i) j
            then (1 : ℝ) else 0) =
      (if j = i then 0 else 1) -
        (if intervalCirculant (q * r + 1) r i j then 1 else 0) := by
  have eq (a : Fin (q - 1)) :
      (if intervalCirculant (q * r + 1) r (tightTranslation q r a i) j
         then (1 : ℝ) else 0) = band r (j - i).val a.val := by
    simp only [translated, band]
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (band r (j - i).val), band_sum,
    Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hi : ¬ q * r < (j - i).val := by omega
  have he : (j - i).val = 0 ↔ j = i := by
    rw [← Fin.val_zero (q * r + 1), ← Fin.ext_iff, sub_eq_zero]
  simp only [arc_iff, hi, ↓reduceIte, sub_zero, ← he]
  split_ifs <;> norm_num <;> omega

/-- Every tight interval circulant satisfies the stronger energy for all
real prices and shifts, without any assumption on nonedge products. -/
theorem value_tightCirculant (hq : 2 ≤ q) (r : ℕ)
    (x : Fin (q * r + 1) → ℝ) (t : ℝ) :
    0 ≤ value q (intervalCirculant (q * r + 1) r) x t :=
  value_of_complement_cover hq (tight_oriented hq r) (tightTranslation q r)
    (tight_cover hq r) x t

end
end LeanCH.DirectCapstone.NonedgeEnergy
