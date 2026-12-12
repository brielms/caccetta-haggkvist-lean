import checkpoints.direct_capstone.DirectCH.EnergyBlocks

/-! # Nonedge energy on orientations without undirected triangles

A matrix of coefficients for auxiliary rows need only match a weighted
sum of outgoing rows and fit a quadratic bound on each pair of columns.
When the underlying graph is triangle-free a scaled probability law
from weighted Mantel and minimax gives these coefficients. Each vertex
sends its entire incoming load to an arbitrary successor.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy

open Finset
noncomputable section

variable {V ι : Type*} [Fintype V] [Fintype ι]
  {D : V → V → Prop} [DecidableRel D]

namespace Squares

def entry (D : V → V → Prop) [DecidableRel D] (i j : V) : ℝ :=
  if D i j then 1 else 0

def col (M : V → V → ℝ) (p : V → ℝ) (j : V) : ℝ :=
  ∑ i, p i * M i j

def moment (M : V → V → ℝ) (p : V → ℝ) (j h : V) : ℝ :=
  ∑ i, p i * (M i j * M i h)

/-- The column Gram matrix of the auxiliary rows, minus that of the
outgoing rows with weights 9 + p. -/
def coeff (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (B : V → V → ℝ)
    (j h : V) : ℝ :=
  moment B (fun _ => 1) j h - moment (entry D) (fun i => 9 + p i) j h

private def rows (M : V → V → ℝ) (v : V → ι → ℝ) (i : V) (k : ι) : ℝ :=
  ∑ j, M i j * v j k

omit [Fintype ι] in
private lemma first_moment (M : V → V → ℝ) (v : V → ι → ℝ) (p : V → ℝ) (k : ι) :
    (∑ i, p i * rows M v i k) = ∑ j, col M p j * v j k := by
  simp only [rows, col, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private lemma second_moment (M : V → V → ℝ) (v : V → ι → ℝ) (p : V → ℝ) :
    (∑ k, ∑ i, p i * rows M v i k ^ 2) =
      ∑ j, ∑ h, moment M p j h * Blocks.gram v j h := by
  have term (i : V) : (∑ k, p i * rows M v i k ^ 2) =
      ∑ j, ∑ h, p i * (M i j * M i h) * Blocks.gram v j h := by
    simp only [rows, sq, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [Blocks.gram, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_comm]
  simp_rw [term]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [moment, sum_mul]

private lemma coordinate (p : V → ℝ) (nn : ∀ i, 0 ≤ p i) (cap : ∀ i, p i ≤ 1)
    (total : ∑ i, p i = 4) (y z : V → ℝ) (t : ℝ)
    (balance : (∑ i, z i) = ∑ i, (3 + p i) * y i) :
    18 * (t ^ 2 - ∑ i, (t - y i) ^ 2) ≤
      (∑ i, 1 * z i ^ 2) - ∑ i, (9 + p i) * y i ^ 2 := by
  have term (i : V) :
      (9/2 : ℝ) * (p i * t ^ 2) + 6 * t * (z i - (3 + p i) * y i) ≤
        z i ^ 2 - (9 + p i) * y i ^ 2 + 18 * (t - y i) ^ 2 := by
    linear_combination sq_nonneg (z i - 3 * t) +
      9 * mul_nonneg (sub_nonneg.mpr (cap i)) (sq_nonneg (t - y i)) +
      (1/2) * mul_nonneg (nn i) (sq_nonneg (t - 4 * (t - y i)))
  have h := sum_le_sum (s := univ) fun i _ => term i
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, total, ← mul_sum, sum_sub_distrib,
    balance, sub_self, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  simp only [one_mul]
  linarith only [h]

/-- Sufficient conditions in terms of two column moments. The auxiliary
matrix can have either sign. -/
theorem of_coeff [DecidableEq V] (p : V → ℝ) (B : V → V → ℝ)
    (nn : ∀ i, 0 ≤ p i) (cap : ∀ i, p i ≤ 1) (total : ∑ i, p i = 4)
    (match_col : ∀ j, col B (fun _ => 1) j = col (entry D) (fun i => 3 + p i) j)
    (diag : ∀ j, coeff D p B j j ≤ 0)
    (edges : ∀ j h, D j h → coeff D p B j h = 0)
    (other : ∀ j h, j ≠ h → ¬ D j h → ¬ D h j → coeff D p B j h ≤ 6)
    (v : V → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value 3 D (fun i => v i k) (t k) := by
  have balance (k : ι) : (∑ i, rows B v i k) = ∑ i, (3 + p i) * rows (entry D) v i k := by
    rw [first_moment]
    simpa only [one_mul, match_col] using first_moment B v (fun _ => 1) k
  have h := sum_le_sum (s := univ) fun k _ =>
    coordinate p nn cap total (fun i => rows (entry D) v i k)
      (fun i => rows B v i k) (t k) (balance k)
  have load (i : V) (k : ι) : rows (entry D) v i k = ∑ j ∈ outN D i, v j k := by
    simp [rows, entry, sum_outN_eq]
  rw [← mul_sum, sum_sub_distrib,
    sum_comm (f := fun k i => (t k - rows (entry D) v i k) ^ 2),
    sum_sub_distrib, second_moment B v (fun _ => 1),
    second_moment (entry D) v (fun i => 9 + p i)] at h
  simp_rw [load] at h
  have point (i j : V) :
      moment B (fun _ => 1) i j * Blocks.gram v i j -
        moment (entry D) (fun i => 9 + p i) i j * Blocks.gram v i j ≤
      6 * Blocks.charge D v i j := by
    rw [← sub_mul]
    change coeff D p B i j * _ ≤ _
    have non := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Blocks.charge_nonneg hne i j)
    by_cases eq : i = j
    · subst j
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (diag i)
        (sum_nonneg fun k _ => mul_self_nonneg _)) non
    by_cases e : D i j
    · rw [edges _ _ e, zero_mul]
      exact non
    by_cases f : D j i
    · have symm : coeff D p B i j = coeff D p B j i := by
        simp only [coeff, moment, mul_comm]
      rw [symm, edges _ _ f, zero_mul]
      exact non
    rw [Blocks.charge, ite_eq_left ⟨eq, e, f⟩]
    exact mul_le_mul_of_nonneg_right (other i j eq e f) (hne i j eq e f)
  have fee := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => point i j
  simp only [sum_sub_distrib, ← mul_sum] at fee
  rw [Blocks.decompose]
  unfold Blocks.error
  linarith only [h, fee]

omit [Fintype V] [DecidableRel D] in
private lemma path_clear (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k)
    {i j k : V} (ij : D i j) (jk : D j k) : ¬ (D i k ∨ D k i) :=
  fun h => h.elim (ht i j k ij jk) (isQFree_no_tri le_rfl hf ij jk)

omit [Fintype V] [DecidableRel D] in
private lemma no_common (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k)
    {i j k : V} (ij : D i j ∨ D j i) (ik : D i k ∨ D k i) : ¬ (D j k ∨ D k j) := by
  rintro (jk | kj) <;> rcases ij with ij | ji
  · exact path_clear hf ht ij jk ik
  · exact ik.elim (fun h => ht _ _ _ ji h jk) (fun h => ht _ _ _ jk h ji)
  · exact ik.elim (fun h => ht _ _ _ h kj ij) (fun h => ht _ _ _ h ij kj)
  · exact path_clear hf ht kj ji (Or.symm ik)

omit [Fintype V] in
private lemma undirected (hf : IsQFree D 3) (i j : V) :
    (if D i j ∨ D j i then (1 : ℝ) else 0) = entry D i j + entry D j i := by
  by_cases f : D i j
  · simp [f, isQFree_asym (by decide) hf f, entry]
  simp [f, entry]

/-- Weighted Mantel estimate with arbitrary nonnegative vertex prices. -/
theorem mantel [Nonempty V] (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k) (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) :
    4 * (∑ i, x i * ∑ j, entry D i j * x j) ≤ (∑ i, x i) ^ 2 := by
  let X := ∑ i, x i
  let d (i : V) := ∑ j, if D i j ∨ D j i then x j else 0
  obtain ⟨a, _, maxa⟩ := exists_max_image univ d univ_nonempty
  have bound (i : V) (adj : D a i ∨ D i a) : d a + d i ≤ X := by
    unfold d X
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases e : D a j ∨ D j a
    · rw [ite_eq_left e, ite_eq_right (no_common hf ht adj e), add_zero]
    rw [ite_eq_right e, zero_add]
    split <;> first | exact le_rfl | exact nn j
  have term (i : V) :
      x i * d i ≤ x i * d a + (if D a i ∨ D i a then x i else 0) * (X - 2 * d a) := by
    split
    · next e =>
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith only [bound i e]) (nn i)
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (maxa i (mem_univ i)) (nn i)
  have twice : (∑ i, x i * d i) = 2 * (∑ i, x i * ∑ j, entry D i j * x j) := by
    have undirect (i j : V) :
        (if D i j ∨ D j i then x j else 0) =
          entry D i j * x j + entry D j i * x j := by
      rw [← add_mul, ← undirected hf]
      split <;> simp
    have rev : (∑ i, ∑ j, x i * (entry D j i * x j)) =
        ∑ i, ∑ j, x i * (entry D i j * x j) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [d, undirect, sum_add_distrib, mul_add, mul_sum]
    simp only [rev, two_mul, sum_add_distrib]
  have h := sum_le_sum (s := univ) fun i _ => term i
  rw [twice, sum_add_distrib, ← sum_mul, ← sum_mul] at h
  change _ ≤ X * d a + d a * (X - 2 * d a) at h
  change _ ≤ X ^ 2
  linarith only [h, sq_nonneg (X - 2 * d a)]

theorem capped_law [Nonempty V] (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 4 ∧
      ∀ j, col (entry D) p j ≤ 1 := by
  let M (i j : V) := 1 - 4 * entry D i j
  have ok (x : V → ℝ) (nx : ∀ i, 0 ≤ x i) : ∃ i, 0 ≤ ∑ j, M i j * x j := by
    by_contra! neg
    obtain ⟨a, _, pos⟩ : ∃ i ∈ univ, 0 < x i := by
      by_contra! no
      have zero (i : V) : x i = 0 := le_antisymm (no i (mem_univ _)) (nx i)
      simpa [zero] using neg (Classical.arbitrary V)
    have bad : (∑ i, x i * ∑ j, M i j * x j) < ∑ _i : V, (0 : ℝ) :=
      sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos (nx i) (neg i).le)
        ⟨a, mem_univ _, mul_neg_of_pos_of_neg pos (neg a)⟩
    simp only [M, sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum, mul_sub,
      sum_const_zero] at bad
    rw [← sum_mul, ← sq] at bad
    simp_rw [mul_left_comm (x _) 4] at bad
    rw [← mul_sum] at bad
    linarith only [bad, mantel hf ht x nx]
  obtain ⟨w, nw, total, bound⟩ := (Endpoint.minimax M).mp ok
  refine ⟨fun i => 4 * w i, fun i => mul_nonneg (by norm_num) (nw i), ?_, fun j => ?_⟩
  · rw [← mul_sum, total, mul_one]
  have h := bound j
  simp only [M, mul_sub, mul_one, sum_sub_distrib, total] at h
  refine le_trans ?_ (sub_nonneg.mp h)
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

variable [DecidableEq V]

/-- Add each incoming price to its chosen successor row. -/
def route (D : V → V → Prop) [DecidableRel D] (r : V → ℝ)
    (s : V → V) (i j : V) : ℝ :=
  3 * entry D i j + if s j = i then r j else 0

private lemma route_col (p : V → ℝ) (s : V → V) (j : V) :
    col (route D (col (entry D) p) s) (fun _ => 1) j =
    col (entry D) (fun i => 3 + p i) j := by
  simp [col, route, sum_add_distrib, add_mul]

lemma route_coeff (p r : V → ℝ) (s : V → V) (j h : V) :
    coeff D p (route D r s) j h =
      (if s h = s j then r j * r h else 0) +
      3 * r j * entry D (s j) h + 3 * r h * entry D (s h) j -
      moment (entry D) p j h := by
  have term (i : V) :
      1 * (route D r s i j * route D r s i h) -
        (9 + p i) * (entry D i j * entry D i h) =
      (if s j = i then (if s h = i then r j * r h else 0) + 3 * r j * entry D i h else 0) +
      (if s h = i then 3 * r h * entry D i j else 0) -
        p i * (entry D i j * entry D i h) := by
    unfold route
    split_ifs <;> ring
  rw [coeff, moment, moment, ← sum_sub_distrib]
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib]
  simp [moment]

omit [Fintype V] [DecidableEq V] in
private lemma entry_pos (i j : V) : 0 ≤ entry D i j := by
  unfold entry
  split <;> norm_num

private lemma other_bound (hf : IsQFree D 3) (p r : V → ℝ)
    (nn : ∀ i, 0 ≤ p i) (pos : ∀ j, 0 ≤ r j) (cap : ∀ j, r j ≤ 1)
    (s : V → V) (edge : ∀ i, D i (s i)) (j h : V) :
    coeff D p (route D r s) j h ≤ 6 := by
  rw [route_coeff]
  have good : 0 ≤ moment (entry D) p j h :=
    sum_nonneg fun i _ => mul_nonneg (nn i) (mul_nonneg (entry_pos _ _) (entry_pos _ _))
  refine le_trans (sub_le_self _ good) ?_
  by_cases eq : s h = s j
  · have a : ¬ D (s j) h := by rw [← eq]; exact isQFree_asym (by decide) hf (edge h)
    have b : ¬ D (s h) j := by rw [eq]; exact isQFree_asym (by decide) hf (edge j)
    rw [ite_eq_left eq, entry, ite_eq_right a, entry, ite_eq_right b, mul_zero, mul_zero, add_zero, add_zero]
    exact le_trans (mul_le_mul (cap j) (cap h) (pos h) (by norm_num)) (by norm_num)
  rw [ite_eq_right eq, zero_add]
  have le (i k : V) : 3 * r i * entry D (s i) k ≤ 3 := by
    unfold entry
    split <;> linarith only [cap i]
  linarith only [le j h, le h j]

/-- This choice of auxiliary rows handles every nonedge automatically.
Only the equality on adjacent columns remains. -/
theorem of_route (hf : IsQFree D 3) (s : V → V) (edge : ∀ i, D i (s i))
    (p : V → ℝ) (nn : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 4)
    (cap : ∀ j, col (entry D) p j ≤ 1)
    (balance : ∀ j h, D j h → coeff D p (route D (col (entry D) p) s) j h = 0)
    (v : V → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value 3 D (fun i => v i k) (t k) := by
  let r := col (entry D) p
  have pos (j : V) : 0 ≤ r j :=
    sum_nonneg fun i _ => mul_nonneg (nn i) (entry_pos _ _)
  have pc (i : V) : p i ≤ 1 := by
    have h := single_le_sum (s := univ) (f := fun j => p j * entry D j (s i))
      (fun j _ => mul_nonneg (nn j) (entry_pos _ _)) (mem_univ i)
    apply le_trans _ (cap (s i))
    simpa only [entry, edge i, ↓reduceIte, mul_one, col] using h
  refine of_coeff p (route D r s) nn pc total (route_col p s) ?_ balance ?_ v t hne
  · intro j
    have eq : moment (entry D) p j j = r j := by
      unfold moment r col
      refine sum_congr rfl fun i _ => ?_
      unfold entry
      split <;> simp
    have zero : entry D (s j) j = 0 := ite_eq_right (isQFree_asym (by decide) hf (edge j))
    rw [route_coeff, eq, zero]
    simp only [↓reduceIte, mul_zero, add_zero]
    exact sub_nonpos.mpr (mul_le_of_le_one_right (pos j) (cap j))
  exact fun j h _ _ _ => other_bound hf p r nn pos cap s edge j h

omit [Fintype ι] in
lemma edge_balance (hf : IsQFree D 3) (ht : ∀ i j k, D i j → D j k → ¬ D i k)
    (s : V → V) (edge : ∀ i, D i (s i)) (p r : V → ℝ) (j h : V) (e : D j h) :
    coeff D p (route D r s) j h = 0 := by
  have diff : s h ≠ s j := by
    intro eq
    exact ht _ _ _ e (edge h) (by rw [eq]; exact edge j)
  have left : ¬ D (s j) h := fun a => ht _ _ _ (edge j) a e
  have right := isQFree_no_tri le_rfl hf e (edge h)
  have zero : moment (entry D) p j h = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases ij : D i j
    · simp [entry, ht _ _ _ ij e]
    simp [entry, ij]
  rw [route_coeff, zero]
  simp [diff, entry, left, right]

end Squares

/-- Nonedge energy at q = 3 for every triangle-free underlying graph.
No regularity, connectivity or cardinality hypothesis is needed. -/
theorem vector_triangle_free [DecidableEq V] [Nonempty V] (hf : IsQFree D 3)
    (ht : ∀ i j k, D i j → D j k → ¬ D i k)
    (v : V → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value 3 D (fun i => v i k) (t k) := by
  by_cases exit : ∀ i, ∃ j, D i j
  · choose s edge using exit
    obtain ⟨p, nn, total, cap⟩ := Squares.capped_law hf ht
    exact Squares.of_route hf s edge p nn total cap
      (Squares.edge_balance hf ht s edge p _) v t hne
  push Not at exit
  obtain ⟨s, sink⟩ := exit
  rw [Blocks.decompose]
  have row : Blocks.error D v t s = ∑ k, t k ^ 2 := by
    simp [Blocks.error, sum_outN_eq, sink]
  have h := single_le_sum (s := univ) (f := Blocks.error D v t)
    (fun i _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ s)
  rw [row] at h
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => Blocks.charge_nonneg hne i j)

end
end LeanCH.DirectCapstone.NonedgeEnergy
