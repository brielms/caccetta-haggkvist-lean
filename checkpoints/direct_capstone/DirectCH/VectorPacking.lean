import checkpoints.direct_capstone.DirectCH.IntervalPacking
import checkpoints.direct_capstone.DirectCH.ThinningDual

/-! # Vector nonedge energy from disjoint blocks of rows

Suppose q outgoing rows together with g individual labels partition the
vertices. Assume q − 2 of the rows have no edges in either direction to
the g omitted labels. If all the row and label choices are permutations
as the pivot varies, the vector energy is nonnegative.

For the interval circulant of order n take g = n − qr. The omitted
labels are the consecutive gap after q consecutive length-r intervals.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy

open Finset
noncomputable section

variable {V ι : Type*} [Fintype V] [Fintype ι] {q n r g : ℕ}
  {D : V → V → Prop} [DecidableRel D]

private lemma total_perm {m : ℕ} (p : Fin m → Equiv.Perm V) (x : V → ℝ) :
    (∑ i, ∑ a, x (p a i)) = (m : ℝ) * ∑ i, x i := by
  rw [sum_comm]
  simp_rw [fun a => Equiv.sum_comp (p a) x]
  simp

private lemma mixed_le {k m : ℕ} (p : Fin k → Equiv.Perm V)
    (s : Fin m → Equiv.Perm V) (e : V → ℝ) :
    (∑ i, (∑ a, e (p a i)) * ∑ b, e (s b i)) ≤
      (k : ℝ) * (m : ℝ) * ∑ i, e i ^ 2 := by
  have step (i : V) :
      2 * ((∑ a, e (p a i)) * ∑ b, e (s b i)) ≤
      (m : ℝ) * (∑ a, e (p a i) ^ 2) + (k : ℝ) * ∑ b, e (s b i) ^ 2 := by
    have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ =>
      show 2 * (e (p a i) * e (s b i)) ≤ e (p a i) ^ 2 + e (s b i) ^ 2 from by
        nlinarith only [sq_nonneg (e (p a i) - e (s b i))]
    simpa only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  have h := sum_le_sum (s := univ) fun i _ => step i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    total_perm p (fun i => e i ^ 2), total_perm s (fun i => e i ^ 2)] at h
  linarith only [h]

private lemma packed_coordinate (hq : 3 ≤ q) (hg : 1 ≤ g) (hn : g ≤ Fintype.card V)
    (p : Fin q → Equiv.Perm V) (s : Fin (q - 2) → Equiv.Perm V)
    (h : Fin g → Equiv.Perm V) (x y : V → ℝ) (t : ℝ)
    (cover : ∀ i, (∑ a, y (p a i)) + ∑ b, x (h b i) = ∑ j, x j) :
    0 ≤ (g : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) * ((∑ i, (t - y i) ^ 2) - t ^ 2)) +
      ∑ i, (∑ b, x (h b i)) * ∑ a, y (s a i) := by
  let e (i : V) := t - y i
  let H := (q : ℝ) * t - ∑ i, x i
  have left (i : V) : (∑ b, x (h b i)) = (∑ a, e (p a i)) - H := by
    unfold e H
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [cover i]
  have right (i : V) : (∑ a, y (s a i)) = ((q : ℝ) - 2) * t - ∑ a, e (s a i) := by
    unfold e
    simp [sum_sub_distrib, Nat.cast_sub (by omega : 2 ≤ q)]
  have balance : (q : ℝ) * ((∑ i, e i) - (g : ℝ) * t) =
      ((Fintype.card V : ℝ) - g) * H := by
    have hsum := sum_congr (s₁ := univ) rfl fun i _ => left i
    rw [sum_sub_distrib, total_perm, total_perm, sum_const, card_univ, nsmul_eq_mul] at hsum
    unfold H at *
    linear_combination -hsum
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have gain : 0 ≤ H * ((∑ i, e i) - (g : ℝ) * t) := by
    apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < q by linarith)
    rw [mul_left_comm, balance]
    have hn' : (g : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    rw [mul_left_comm, ← sq]
    exact mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg _)
  have step (i : V) :
      (∑ b, x (h b i)) * (∑ a, y (s a i)) =
      (∑ b, x (h b i)) * (((q : ℝ) - 2) * t) +
      H * (∑ a, e (s a i)) - (∑ a, e (p a i)) * ∑ a, e (s a i) := by
    rw [right, left]
    ring
  have main := sum_congr (s₁ := univ) rfl fun i _ => step i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, total_perm, total_perm,
    Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat] at main
  have pair := mixed_le p s e
  rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat] at pair
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have other := mul_nonneg (mul_nonneg (sub_nonneg.mpr hg')
    (mul_nonneg (Nat.cast_nonneg q) (show 0 ≤ (q : ℝ) - 2 by linarith)))
    (sum_nonneg (s := univ) fun i _ => sq_nonneg (e i))
  have pos := mul_nonneg (show 0 ≤ (q : ℝ) - 2 by linarith) gain
  rw [main]
  change 0 ≤ (g : ℝ) * ((q : ℝ) * ((q : ℝ) - 2) * ((∑ i, e i ^ 2) - t ^ 2)) + _
  unfold H at *
  linarith only [other, pos, pair]

variable [DecidableEq V]

/-- A unit-capped matrix works with arbitrary finite-dimensional
vector prices under the sign requirement only on the nonedges. -/
theorem vector_of_thinning (ok : HasNonedgeThinning q D)
    (v : V → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value q D (fun i => v i k) (t k) := by
  let e := (Fintype.equivFin ι).symm
  have h := nonedgeThinningVec_of_primal ok (Fin (Fintype.card ι))
    (fun i k => v i (e k)) (fun k => t (e k))
  have row (i) :
      (∑ k, (t (e k) - ∑ j ∈ outN D i, v j (e k)) ^ 2) =
        ∑ k, (t k - ∑ j ∈ outN D i, v j k) ^ 2 :=
    Equiv.sum_comp e (fun k => (t k - ∑ j ∈ outN D i, v j k) ^ 2)
  have gram (i j) :
      (∑ k, v i (e k) * v j (e k)) = ∑ k, v i k * v j k :=
    Equiv.sum_comp e (fun k => v i k * v j k)
  have cost (i j : V) :
      (if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then max (∑ k, v i k * v j k) 0 else 0) =
        ∑ k, if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then v i k * v j k else 0 := by
    split_ifs with h
    · simp [max_eq_left (hne i j h.1 h.2.1 h.2.2)]
    simp
  unfold nonedgeThinningEnergy at h
  simp_rw [row, gram, cost] at h
  rw [Equiv.sum_comp e (fun k => t k ^ 2)] at h
  convert h using 1
  unfold value missingMass
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_comm]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Average the indicators of the selected rows against the omitted
labels. Each ordered pair is counted at most once per gap position.
Symmetrizing the average gives an actual bounded thinning matrix. -/
theorem thinning_of_packing (hq : 3 ≤ q) (hg : 1 ≤ g) (hn : g ≤ Fintype.card V)
    (p : Fin q → Equiv.Perm V) (h : Fin g → Equiv.Perm V)
    (a : Fin (q - 2) ↪ Fin q)
    (cover : ∀ (x : V → ℝ) i,
      (∑ k, ∑ j ∈ outN D (p k i), x j) + ∑ b, x (h b i) = ∑ j, x j)
    (sep : ∀ i b u j, D (p (a u) i) j →
      h b i ≠ j ∧ ¬ D (h b i) j ∧ ¬ D j (h b i))
    : HasNonedgeThinning q D := by
  let T (b : Fin g) (x j : V) : ℝ :=
    ∑ u, if D (p (a u) ((h b).symm x)) j then 1 else 0
  let R (x j) := (∑ b, T b x j) / (g : ℝ)
  let W (x j) := (R x j + R j x) / 2
  have gp : (0 : ℝ) < g := by exact_mod_cast hg
  have nn (b x j) : 0 ≤ T b x j := sum_nonneg fun _ _ => by split <;> norm_num
  have lower (x j) : 0 ≤ R x j :=
    div_nonneg (sum_nonneg fun b _ => nn b x j) gp.le
  have row (b : Fin g) (x : V) (w : V → ℝ) :
      (∑ j, T b x j * w j) = ∑ u, ∑ j ∈ outN D (p (a u) ((h b).symm x)), w j := by
    simp only [T, sum_mul, ite_mul, one_mul, zero_mul, sum_outN_eq]
    rw [sum_comm]
  have bound (b x j) : T b x j ≤ 1 := by
    let w := fun k => if k = j then (1 : ℝ) else 0
    let f := fun u => ∑ k ∈ outN D (p u ((h b).symm x)), w k
    have hw (k) : 0 ≤ w k := by unfold w; split <;> norm_num
    have sub : (∑ u, f (a u)) ≤ ∑ u, f u := by
      rw [← sum_image (f := f) (g := a) (fun _ _ _ _ e => a.injective e)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sum_nonneg fun k _ => hw k)
    have one := (sub.trans (le_add_of_nonneg_right
      (sum_nonneg (s := univ) (fun c _ => hw (h c ((h b).symm x)))))).trans_eq
        (cover w ((h b).symm x))
    have le := (row b x w).trans_le one
    simpa [w] using le
  have hi (x j) : R x j ≤ 1 := by
    apply (div_le_iff₀ gp).mpr
    simpa using sum_le_sum (s := univ) fun b _ => bound b x j
  have support (x j) (no : ¬ (x ≠ j ∧ ¬ D x j ∧ ¬ D j x)) : R x j = 0 := by
    unfold R
    rw [sum_eq_zero, zero_div]
    intro b _
    apply sum_eq_zero
    intro u _
    exact ite_eq_right fun e => no (by simpa using sep ((h b).symm x) b u j e)
  refine ⟨W, fun i j => by unfold W; rw [add_comm], fun i j =>
    div_nonneg (add_nonneg (lower i j) (lower j i)) (by norm_num), ?_, ?_⟩
  · intro i j
    unfold W
    split_ifs with f
    · linarith only [hi i j, hi j i]
    have rev : ¬ (j ≠ i ∧ ¬ D j i ∧ ¬ D i j) :=
      fun h => f ⟨Ne.symm h.1, h.2.2, h.2.1⟩
    simp [support _ _ f, support _ _ rev]
  intro x t
  have sym :
      (∑ i, ∑ j, W i j * (x i * x j)) = ∑ i, ∑ j, R i j * (x i * x j) := by
    have one (i j) : W i j * (x i * x j) =
        (R i j * (x i * x j) + R j i * (x j * x i)) / 2 := by unfold W; ring
    simp_rw [one, ← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun i j => R j i * (x j * x i))]
    ring
  have each (b) : (∑ i, ∑ j, T b i j * (x i * x j)) =
      ∑ i, x (h b i) * ∑ u, ∑ j ∈ outN D (p (a u) i), x j := by
    rw [← Equiv.sum_comp (h b) (fun i => ∑ j, T b i j * (x i * x j))]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm (T b _ _) (x (h b i)), ← mul_sum, row,
      Equiv.symm_apply_apply]
  have all : (g : ℝ) * (∑ i, ∑ j, R i j * (x i * x j)) =
      ∑ i, (∑ b, x (h b i)) * ∑ u, ∑ j ∈ outN D (p (a u) i), x j := by
    have one (i j) : (g : ℝ) * (R i j * (x i * x j)) =
        ∑ b, T b i j * (x i * x j) := by
      unfold R
      rw [← mul_assoc, mul_div_cancel₀ _ gp.ne', ← sum_mul]
    rw [mul_sum]
    simp_rw [mul_sum (a := (g : ℝ)), one]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    simp_rw [each]
    rw [sum_comm]
    simp_rw [sum_mul]
  apply nonneg_of_mul_nonneg_right _ gp
  unfold nonedgeThinningScalar
  rw [sym, mul_add, all]
  exact packed_coordinate hq hg hn p (fun u => p (a u)) h x
    (fun i => ∑ j ∈ outN D i, x j) t (cover x)

/-- The same partition works for every vector shift. -/
theorem vector_of_packing (hq : 3 ≤ q) (hg : 1 ≤ g) (hn : g ≤ Fintype.card V)
    (p : Fin q → Equiv.Perm V) (h : Fin g → Equiv.Perm V)
    (a : Fin (q - 2) ↪ Fin q)
    (cover : ∀ (x : V → ℝ) i,
      (∑ k, ∑ j ∈ outN D (p k i), x j) + ∑ b, x (h b i) = ∑ j, x j)
    (sep : ∀ i b u j, D (p (a u) i) j →
      h b i ≠ j ∧ ¬ D (h b i) j ∧ ¬ D j (h b i))
    (v : V → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value q D (fun i => v i k) (t k) := by
  exact vector_of_thinning (thinning_of_packing hq hg hn p h a cover sep) v t hne

open Fin.NatCast
open scoped Fin.CommRing

private lemma interval_iff [NeZero n] (r : ℕ) (i j : Fin n) :
    intervalCirculant n r i j ↔ 1 ≤ (j - i).val ∧ (j - i).val ≤ r := by
  rw [Fin.val_sub, show n - i.val + j.val = j.val + n - i.val by omega]
  rfl

private lemma interval_load [NeZero n] (hr : r < n) (x : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ outN (intervalCirculant n r) i, x j) =
      ∑ a ∈ range r, x (i + ((a + 1 : ℕ) : Fin n)) := by
  symm
  refine sum_bij (fun a _ => i + ((a + 1 : ℕ) : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_range] at ha
    rw [mem_outN, interval_iff, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro a ha b hb e
    rw [mem_range] at ha hb
    have eq := add_left_cancel e
    rw [Fin.ext_iff, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    omega
  intro j hj
  rw [mem_outN, interval_iff] at hj
  refine ⟨(j - i).val - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hj.1]
  have eq : (((j - i).val : ℕ) : Fin n) = j - i := by
    rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt (j - i).isLt]
  rw [eq, add_sub_cancel]

private lemma range_blocks (f : ℕ → ℝ) (q r : ℕ) :
    (∑ a ∈ range q, ∑ b ∈ range r, f (a * r + b)) = ∑ t ∈ range (q * r), f t := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private def start [NeZero n] (r : ℕ) (a : Fin q) : Equiv.Perm (Fin n) :=
  Equiv.addRight ((a.val * r : ℕ) : Fin n)

private def gap [NeZero n] (q r : ℕ) (b : Fin g) : Equiv.Perm (Fin n) :=
  Equiv.addRight ((q * r + b.val + 1 : ℕ) : Fin n)

private def middle (hq : 3 ≤ q) : Fin (q - 2) ↪ Fin q where
  toFun a := ⟨a.val + 1, by omega⟩
  inj' := by
    intro a b eq
    have h : a.val + 1 = b.val + 1 := congrArg Fin.val eq
    exact Fin.ext (by omega)

private lemma consecutive [NeZero n] (hr : r < n) (eq : q * r + g = n)
    (x : Fin n → ℝ) (i : Fin n) :
    (∑ a : Fin q, ∑ j ∈ outN (intervalCirculant n r) (start r a i), x j) +
      ∑ b : Fin g, x (gap q r b i) = ∑ j, x j := by
  let f (s : ℕ) := x (i + ((s + 1 : ℕ) : Fin n))
  have one (a : Fin q) :
      (∑ j ∈ outN (intervalCirculant n r) (start r a i), x j) =
        ∑ b ∈ range r, f (a.val * r + b) := by
    rw [interval_load hr]
    refine sum_congr rfl fun b _ => ?_
    change x (i + ((a.val * r : ℕ) : Fin n) + ((b + 1 : ℕ) : Fin n)) =
      x (i + ((a.val * r + b + 1 : ℕ) : Fin n))
    rw [add_assoc, ← Nat.cast_add, Nat.add_assoc]
  have all : ∑ a ∈ range n, f a = ∑ j, x j := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Equiv.Perm (Fin n) := Equiv.addLeft (i + 1)
    have h (a : Fin n) : f a.val = x (e a) := by
      have eq' : (a.val : Fin n) = a := by
        rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt a.isLt]
      change x (i + ((a.val + 1 : ℕ) : Fin n)) = x (i + 1 + a)
      rw [Nat.cast_add, eq', Nat.cast_one, add_assoc, add_comm a]
    simp_rw [h]
    exact Equiv.sum_comp e x
  simp_rw [one]
  change (∑ a : Fin q, ∑ b ∈ range r, f (a.val * r + b)) +
    ∑ b : Fin g, f (q * r + b.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range r, f (a * r + b)),
    Fin.sum_univ_eq_sum_range (fun b => f (q * r + b)), range_blocks,
    ← sum_range_add, eq, all]

private lemma gap_separation [NeZero n] (hq : 3 ≤ q) (eq : q * r + g = n)
    (i : Fin n) (b : Fin g) (u : Fin (q - 2)) (j : Fin n)
    (e : intervalCirculant n r (start r (middle hq u) i) j) :
    gap q r b i ≠ j ∧ ¬ intervalCirculant n r (gap q r b i) j ∧
      ¬ intervalCirculant n r j (gap q r b i) := by
  let d := (j - start r (middle hq u) i).val
  have de : 1 ≤ d ∧ d ≤ r := (interval_iff _ _ _).mp e
  have dj : (d : Fin n) = j - start r (middle hq u) i := by
    rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt (show d < n from Fin.isLt _)]
  let a := (u.val + 1) * r + d
  have lo : r < a := by
    have := Nat.mul_le_mul_right r (show 1 ≤ u.val + 1 by omega)
    unfold a
    omega
  have hi : a + r ≤ q * r := by
    have := Nat.mul_le_mul_right r (show u.val + 1 + 1 + 1 ≤ q by omega)
    rw [Nat.succ_mul, Nat.succ_mul] at this
    unfold a
    omega
  have step : j = i + (a : Fin n) := by
    unfold a
    rw [Nat.cast_add, dj, ← add_assoc]
    change j = start r (middle hq u) i + (j - start r (middle hq u) i)
    rw [add_sub_cancel]
  let c := q * r + b.val + 1
  have near : (gap q r b i - j).val = c - a := by
    rw [step]
    change ((i + (c : Fin n)) - (i + (a : Fin n))).val = _
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub (show a ≤ c by unfold c; omega),
      Fin.val_natCast, Nat.mod_eq_of_lt (by unfold c; omega)]
  have sep : r < (gap q r b i - j).val ∧ (gap q r b i - j).val + r < n := by
    unfold c at near
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, sub_self, Fin.val_zero] at sep
    omega
  · rw [interval_iff, ← neg_sub (gap q r b i) j, ← zero_sub, Fin.val_sub, Fin.val_zero,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [interval_iff]
  omega

/-- Unit-capped nonedge thinning at every order above qr. -/
theorem thinning_interval (hq : 3 ≤ q) (hn : q * r + 1 ≤ n) :
    HasNonedgeThinning q (intervalCirculant n r) := by
  let _ : NeZero n := ⟨by omega⟩
  let g := n - q * r
  have eq : q * r + g = n := by unfold g; omega
  have hr : r < n := by
    have := Nat.mul_le_mul_right r (show 1 ≤ q by omega)
    omega
  exact thinning_of_packing hq (g := g) (by omega) (by rw [Fintype.card_fin]; omega)
    (start r) (gap q r) (middle hq) (consecutive hr eq) (gap_separation hq eq)

/-- The vector nonedge energy holds at every shift on every interval
circulant of order at least qr + 1. -/
theorem vector_intervalCirculant (hq : 3 ≤ q) (hn : q * r + 1 ≤ n)
    (v : Fin n → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j : Fin n, i ≠ j → ¬ intervalCirculant n r i j →
      ¬ intervalCirculant n r j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value q (intervalCirculant n r) (fun i => v i k) (t k) := by
  exact vector_of_thinning (thinning_interval hq hn) v t hne

end
end LeanCH.DirectCapstone.NonedgeEnergy
