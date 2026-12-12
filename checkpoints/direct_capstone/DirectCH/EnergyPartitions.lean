import checkpoints.direct_capstone.DirectCH.EnergyVectors

/-! # Splitting target columns of a triangle-free quotient

All vertices of a class have the same outgoing neighbors outside it.
An incoming class may point to an arbitrary subset of the target class.
The proof keeps a separate vector for each such incidence. Within one
target class its weighted average is controlled by a second moment
since the total incoming weight is at most one.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy

open Finset
noncomputable section

namespace Partitions

variable {I ι : Type*} [Fintype I] [Fintype ι]

def innerSum (x y : ι → ℝ) : ℝ := ∑ k, x k * y k

private lemma inner_left (x : I → ι → ℝ) (y : ι → ℝ) :
    innerSum (fun k => ∑ i, x i k) y = ∑ i, innerSum (x i) y := by
  unfold innerSum
  simp only [sum_mul]
  rw [sum_comm]

private lemma inner_right (x : ι → ℝ) (y : I → ι → ℝ) :
    innerSum x (fun k => ∑ i, y i k) = ∑ i, innerSum x (y i) := by
  unfold innerSum
  simp only [mul_sum]
  rw [sum_comm]

private lemma left_weight (a : I → ℝ) (x : I → ι → ℝ) (y : ι → ℝ) :
    innerSum (fun k => ∑ i, a i * x i k) y = ∑ i, a i * innerSum (x i) y := by
  rw [inner_left (fun i k => a i * x i k)]
  exact sum_congr rfl fun i _ => by simp only [innerSum, mul_sum, mul_assoc]

private lemma right_weight (a : I → ℝ) (x : ι → ℝ) (y : I → ι → ℝ) :
    innerSum x (fun k => ∑ i, a i * y i k) = ∑ i, a i * innerSum x (y i) := by
  rw [inner_right _ (fun i k => a i * y i k)]
  exact sum_congr rfl fun i _ => by
    rw [innerSum, innerSum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private lemma mean_le (a y : I → ℝ) (nn : ∀ i, 0 ≤ a i) (cap : ∑ i, a i ≤ 1)
    (hi : ℝ) (pos : 0 ≤ hi) (hy : ∀ i, y i ≤ hi) : (∑ i, a i * y i) ≤ hi := by
  calc
    _ ≤ ∑ i, a i * hi := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (nn i)
    _ ≤ hi := by rw [← sum_mul]; exact mul_le_of_le_one_left pos cap

private lemma second_moment (a : I → ℝ) (x : I → ι → ℝ)
    (nn : ∀ i, 0 ≤ a i) (cap : ∑ i, a i ≤ 1) :
    innerSum (fun k => ∑ i, a i * x i k) (fun k => ∑ i, a i * x i k) ≤
      ∑ i, a i * innerSum (x i) (x i) := by
  unfold innerSum
  conv => rhs; simp only [mul_sum]
  rw [sum_comm (f := fun i k => a i * (x i k * x i k))]
  refine sum_le_sum fun k _ => ?_
  let u := ∑ i, a i * x i k
  have term (i : I) :
      2 * u * (a i * x i k) - u ^ 2 * a i ≤ a i * (x i k * x i k) := by
    linear_combination mul_nonneg (nn i) (sq_nonneg (u - x i k))
  have h := sum_le_sum (s := univ) fun i _ => term i
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left cap (sq_nonneg u)
  unfold u at *
  linarith only [h, h']

private lemma coordinate (p y z : I → ℝ) (t : ℝ)
    (nn : ∀ i, 0 ≤ p i) (cap : ∀ i, p i ≤ 1) (total : ∑ i, p i = 4)
    (balance : (∑ i, z i) = ∑ i, p i * y i) :
    18 * (t ^ 2 - ∑ i, (t - y i) ^ 2) + (∑ i, p i * (y i * y i)) ≤
      (∑ i, z i * z i) + 6 * ∑ i, z i * y i := by
  have term (i : I) :
      (9/2 : ℝ) * (p i * t ^ 2) + 6 * t * (z i - p i * y i) + p i * (y i * y i) ≤
        z i * z i + 6 * (z i * y i) + 18 * (t - y i) ^ 2 := by
    linear_combination sq_nonneg (z i - 3 * (t - y i)) +
      9 * mul_nonneg (sub_nonneg.mpr (cap i)) (sq_nonneg (t - y i)) +
      (1/2) * mul_nonneg (nn i) (sq_nonneg (t - 4 * (t - y i)))
  have h := sum_le_sum (s := univ) fun i _ => term i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, total, balance] at h
  linarith only [h]

private lemma average (p : I → ℝ) (y z : I → ι → ℝ) (t : ι → ℝ)
    (nn : ∀ i, 0 ≤ p i) (cap : ∀ i, p i ≤ 1) (total : ∑ i, p i = 4)
    (balance : ∀ k, (∑ i, z i k) = ∑ i, p i * y i k) :
    18 * ((∑ k, t k ^ 2) - ∑ i, ∑ k, (t k - y i k) ^ 2) +
        (∑ i, p i * innerSum (y i) (y i)) ≤
      (∑ i, innerSum (z i) (z i)) + 6 * ∑ i, innerSum (z i) (y i) := by
  have h := sum_le_sum (s := univ) fun k _ =>
    coordinate p (fun i => y i k) (fun i => z i k) (t k) nn cap total (balance k)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,
    sum_comm (f := fun k i => (t k - y i k) ^ 2),
    sum_comm (f := fun k i => p i * (y i k * y i k)),
    sum_add_distrib, ← mul_sum,
    sum_comm (f := fun k i => z i k * z i k),
    sum_comm (f := fun k i => z i k * y i k)] at h
  simp_rw [← mul_sum] at h
  exact h

variable {Q : I → I → Prop} [DecidableRel Q]
    {U : I → I → ι → ℝ} {fee : I → I → ℝ}

/-- Total in one row of the quotient. -/
def rowSum (U : I → I → ι → ℝ) (i : I) (k : ι) : ℝ := ∑ j, U i j k

omit [DecidableRel Q] in
private lemma row_lower (ht : ∀ i j h, Q i j → Q j h → ¬ Q i h)
    (zero : ∀ i j, ¬ Q i j → ∀ k, U i j k = 0)
    (low : ∀ j h, j ≠ h → ¬ Q j h → ¬ Q h j → ∀ i a, 0 ≤ innerSum (U i j) (U a h))
    (i : I) :
    (∑ j, innerSum (U i j) (U i j)) ≤ innerSum (rowSum U i) (rowSum U i) := by
  unfold rowSum
  rw [inner_left (U i)]
  refine sum_le_sum fun j _ => ?_
  rw [inner_right _ (U i)]
  refine single_le_sum (f := fun h => innerSum (U i j) (U i h)) ?_ (mem_univ j)
  intro h _
  by_cases eq : j = h
  · subst h
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases a : Q i j
  · by_cases b : Q i h
    · exact low j h eq (fun e => ht i j h a e b) (fun e => ht i h j b e a) i i
    simp [innerSum, zero i h b]
  simp [innerSum, zero i j a]

def averageCol (w : I → I → ℝ) (U : I → I → ι → ℝ) (j : I) (k : ι) : ℝ :=
  ∑ i, w j i * U i j k

private lemma sum_average_le (p : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (w : I → I → ℝ) (pos : ∀ j i, 0 ≤ w j i) (cap : ∀ j, ∑ i, w j i ≤ 1)
    (sub : ∀ j i, w j i ≤ p i)
    (rows : ∀ i, (∑ j, innerSum (U i j) (U i j)) ≤ innerSum (rowSum U i) (rowSum U i)) :
    (∑ j, innerSum (averageCol w U j) (averageCol w U j)) ≤
      ∑ i, p i * innerSum (rowSum U i) (rowSum U i) := by
  have bound (j : I) :
      innerSum (averageCol w U j) (averageCol w U j) ≤
        ∑ i, p i * innerSum (U i j) (U i j) := by
    apply le_trans (second_moment (w j) (fun i => U i j) (pos j) (cap j))
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sub j i)
      (sum_nonneg fun _ _ => mul_self_nonneg _)
  apply le_trans (sum_le_sum fun j _ => bound j)
  rw [sum_comm]
  exact sum_le_sum fun i _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (rows i) (nn i)

variable [DecidableEq I]

def transport (s : I → I) (m : I → ι → ℝ) (i : I) (k : ι) : ℝ :=
  ∑ j, if s j = i then m j k else 0

private lemma transport_sum (s : I → I) (m y : I → ι → ℝ) :
    (∑ i, innerSum (transport s m i) (y i)) = ∑ j, innerSum (m j) (y (s j)) := by
  have step (i : I) : innerSum (transport s m i) (y i) =
      ∑ j, if s j = i then innerSum (m j) (y i) else 0 := by
    unfold transport
    rw [inner_left (fun j k => if s j = i then m j k else 0)]
    exact sum_congr rfl fun j _ => by split <;> simp [*, innerSum]
  simp_rw [step]
  rw [sum_comm]
  simp

omit [DecidableRel Q] in
private lemma transport_bound (s : I → I) (edge : ∀ i, Q i (s i))
    (hf : IsQFree Q 3) (ht : ∀ i j h, Q i j → Q j h → ¬ Q i h)
    (w : I → I → ℝ) (pos : ∀ j i, 0 ≤ w j i) (cap : ∀ j, ∑ i, w j i ≤ 1)
    (zero : ∀ i j, ¬ Q i j → ∀ k, U i j k = 0)
    (cost : ∀ j h, 0 ≤ fee j h)
    (high : ∀ j h, j ≠ h → ¬ Q j h → ¬ Q h j → ∀ i a,
      innerSum (U i j) (U a h) ≤ fee j h) :
    let m := averageCol w U
    let z := transport s m
    (∑ i, innerSum (z i) (z i)) + 6 * (∑ i, innerSum (z i) (rowSum U i)) ≤
      (∑ j, innerSum (m j) (m j)) + 6 * ∑ j, ∑ h, fee j h := by
  intro m z
  have step (j h : I) :
      (if s h = s j then innerSum (m j) (m h) else 0) +
        6 * innerSum (m j) (U (s j) h) ≤
      (if j = h then innerSum (m j) (m h) else 0) + 6 * fee j h := by
    have upper (ne : j ≠ h) (a : ¬ Q j h) (b : ¬ Q h j) (i : I) :
        innerSum (m j) (U i h) ≤ fee j h := by
      unfold m averageCol
      rw [left_weight (w j) (fun x => U x j)]
      exact mean_le _ _ (pos j) (cap j) _ (cost j h) (fun x => high j h ne a b x i)
    by_cases eq : s h = s j
    · have no : ¬ Q (s j) h := by rw [← eq]; exact isQFree_asym (by decide) hf (edge h)
      have van : innerSum (m j) (U (s j) h) = 0 := by simp [innerSum, zero _ _ no]
      rw [ite_eq_left eq, van, mul_zero, add_zero]
      by_cases same : j = h
      · rw [ite_eq_left same]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (cost j h))
      have a : ¬ Q j h := fun e => ht _ _ _ e (edge h) (by rw [eq]; exact edge j)
      have b : ¬ Q h j := fun e => ht _ _ _ e (edge j) (by rw [← eq]; exact edge h)
      have good := mean_le (w h) (fun i => innerSum (m j) (U i h))
        (pos h) (cap h) _ (cost j h) (upper same a b)
      rw [← right_weight (w h) (m j) (fun i => U i h)] at good
      rw [ite_eq_right same, zero_add]
      exact le_trans good (by linarith only [cost j h])
    have ne : j ≠ h := fun e => eq (congrArg s e.symm)
    rw [ite_eq_right eq, ite_eq_right ne, zero_add, zero_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases e : Q (s j) h
    · exact upper ne (ht _ _ _ (edge j) e) (isQFree_no_tri le_rfl hf (edge j) e) _
    simpa [innerSum, zero _ _ e] using cost j h
  have bound (j : I) : innerSum (m j) (z (s j)) + 6 * innerSum (m j) (rowSum U (s j)) ≤
      innerSum (m j) (m j) + 6 * ∑ h, fee j h := by
    have eq : innerSum (m j) (z (s j)) =
        ∑ h, if s h = s j then innerSum (m j) (m h) else 0 := by
      unfold z transport
      rw [inner_right _ (fun h k => if s h = s j then m h k else 0)]
      exact sum_congr rfl fun h _ => by split <;> simp [*, innerSum]
    unfold rowSum
    rw [eq, inner_right _ (U (s j))]
    have h := sum_le_sum (s := univ) fun h _ => step j h
    simpa only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte] using h
  unfold z
  rw [transport_sum, transport_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun j _ => bound j

/-- Allow each quotient arc its own target vector. Only the products
between labels of nonadjacent classes are constrained. -/
theorem exterior [Nonempty I] (hf : IsQFree Q 3)
    (ht : ∀ i j h, Q i j → Q j h → ¬ Q i h)
    (U : I → I → ι → ℝ) (zero : ∀ i j, ¬ Q i j → ∀ k, U i j k = 0)
    (fee : I → I → ℝ) (cost : ∀ j h, 0 ≤ fee j h)
    (bounds : ∀ j h, j ≠ h → ¬ Q j h → ¬ Q h j → ∀ i a,
      0 ≤ innerSum (U i j) (U a h) ∧ innerSum (U i j) (U a h) ≤ fee j h)
    (t : ι → ℝ) :
    0 ≤ 3 * ((∑ i, ∑ k, (t k - rowSum U i k) ^ 2) - ∑ k, t k ^ 2) +
      ∑ j, ∑ h, fee j h := by
  by_cases exit : ∀ i, ∃ j, Q i j
  swap
  · push Not at exit
    obtain ⟨a, ha⟩ := exit
    have h := single_le_sum (s := univ) (f := fun i => ∑ k, (t k - rowSum U i k) ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
    have sink (k : ι) : rowSum U a k = 0 := sum_eq_zero fun j _ => zero a j (ha j) k
    simp only [sink, sub_zero] at h
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
      (sum_nonneg fun j _ => sum_nonneg fun a _ => cost j a)
  choose s edge using exit
  obtain ⟨p, nn, total, cap⟩ := Squares.capped_law hf ht
  let w (j i : I) := if Q i j then p i else 0
  have pos (j i : I) : 0 ≤ w j i := by unfold w; split <;> first | exact nn i | exact le_rfl
  have sub (j i : I) : w j i ≤ p i := by unfold w; split <;> first | exact nn i | exact le_rfl
  have col (j : I) : ∑ i, w j i ≤ 1 := by
    simpa [Squares.col, Squares.entry, w] using cap j
  have rows (i : I) : p i ≤ 1 := by
    have h := single_le_sum (s := univ) (f := w (s i)) (fun j _ => pos _ j) (mem_univ i)
    exact le_trans (by simpa only [w, edge i, ↓reduceIte] using h) (col (s i))
  let m := averageCol w U
  let z := transport s m
  have balance (k : ι) : (∑ i, z i k) = ∑ i, p i * rowSum U i k := by
    unfold z transport
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    unfold m averageCol
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [rowSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : Q i j
    · simp [w, e]
    simp [w, e, zero i j e]
  have energy := average p (rowSum U) z t nn rows total balance
  have lower := sum_average_le p nn w pos col sub
    (row_lower ht zero (fun j h e a b i l => (bounds j h e a b i l).1))
  have upper := transport_bound s edge hf ht w pos col zero cost
    (fun j h e a b i l => (bounds j h e a b i l).2)
  unfold z m at energy
  linarith only [energy, lower, upper]

end Partitions

namespace Partitions

variable {I V ι : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype ι] {D : V → V → Prop} [DecidableRel D]
    {Q : I → I → Prop} [DecidableRel Q] (c : V → I)
    {R : I → V → Prop} [DecidableRel R]

local notation "Fiber" i => {x : V // c x = i}

omit [DecidableEq V] in
private lemma part_sum (f : V → ℝ) : (∑ i, ∑ x : Fiber i, f x) = ∑ x, f x := by
  have h (i : I) : (∑ x : Fiber i, f x) = ∑ x ∈ univ.filter (fun x => c x = i), f x := by
    rw [← sum_subtype (univ.filter (fun x => c x = i)) (fun x => by simp)]
  simp_rw [h, sum_filter]
  rw [sum_comm]
  simp

private def labels (R : I → V → Prop) [DecidableRel R] (v : V → ι → ℝ) (i j : I)
    (k : ι) : ℝ :=
  ∑ x : Fiber j, if R i x then v x k else 0

private def external (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (j h : I) : ℝ :=
  if j = h then 0 else ∑ x : Fiber j, ∑ y : Fiber h, Blocks.charge D v x y

omit [Fintype I] [DecidableRel Q] in
private lemma pair_range (v : V → ι → ℝ)
    (outside : ∀ i l x y, R i x → R l y → c x ≠ c y → D x y →
      Q (c x) (c y) ∨ Q (c y) (c x))
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k)
    (j h : I) (ne : j ≠ h) (a : ¬ Q j h) (b : ¬ Q h j) (i l : I) :
    0 ≤ innerSum (labels c R v i j) (labels c R v l h) ∧
      innerSum (labels c R v i j) (labels c R v l h) ≤ external c D v j h := by
  have step (x : Fiber j) (y : Fiber h) :
      0 ≤ innerSum (fun k => if R i x then v x k else 0)
          (fun k => if R l y then v y k else 0) ∧
      innerSum (fun k => if R i x then v x k else 0)
          (fun k => if R l y then v y k else 0) ≤ Blocks.charge D v x y := by
    have diff : c x ≠ c y := by rw [x.property, y.property]; exact ne
    have distinct : x.val ≠ y.val := fun e => diff (congrArg c e)
    by_cases ex : R i x
    swap
    · simp [ex, innerSum, Blocks.charge_nonneg hne]
    by_cases ey : R l y
    swap
    · simp [ey, innerSum, Blocks.charge_nonneg hne]
    have f : ¬ D x y := by
      intro e
      have r := outside i l x y ex ey diff e
      rw [x.property, y.property] at r
      exact r.elim a b
    have g : ¬ D y x := by
      intro e
      have r := outside l i y x ey ex diff.symm e
      rw [x.property, y.property] at r
      exact r.elim b a
    have nn := hne _ _ distinct f g
    rw [Blocks.charge, ite_eq_left ⟨distinct, f, g⟩]
    simp [innerSum, ex, ey, Blocks.gram, nn]
  unfold labels external
  rw [ite_eq_right ne, inner_left (fun (x : Fiber j) k => if R i x then v x k else 0)]
  simp_rw [inner_right _ (fun (y : Fiber h) k => if R l y then v y k else 0)]
  exact ⟨sum_nonneg fun x _ => sum_nonneg fun y _ => (step x y).1,
    sum_le_sum fun x _ => sum_le_sum fun y _ => (step x y).2⟩

private lemma fee_total (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) :
    (∑ x, ∑ y, Blocks.charge D v x y) =
      (∑ i, ∑ x : Fiber i, ∑ y : Fiber i, Blocks.charge D v x y) +
      ∑ i, ∑ j, external c D v i j := by
  rw [← part_sum c (fun x => ∑ y, Blocks.charge D v x y), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let M (j : I) := ∑ x : Fiber i, ∑ y : Fiber j, Blocks.charge D v x y
  have split : (∑ x : Fiber i, ∑ y, Blocks.charge D v x y) = ∑ j, M j := by
    unfold M
    rw [sum_comm (f := fun j (x : Fiber i) => ∑ y : Fiber j, Blocks.charge D v x y)]
    exact sum_congr rfl fun x _ => (part_sum c (Blocks.charge D v x)).symm
  rw [split]
  have single : M i = ∑ j, if i = j then M j else 0 := by simp
  change _ = M i + _
  rw [single, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold external; split <;> simp [M]

omit [DecidableEq V] in
private lemma shifted (v : V → ι → ℝ) (t : ι → ℝ) (avoid : ∀ i x, c x = i → ¬ R i x)
    (same : ∀ x y, c x ≠ c y → (D x y ↔ R (c x) y)) (i : I) (x : Fiber i) :
    Blocks.error D v t x =
      Blocks.error (fun a b : Fiber i => D a b) (fun a : Fiber i => v a)
        (fun k => t k - rowSum (labels c R v) i k) x := by
  unfold Blocks.error
  refine sum_congr rfl fun k _ => ?_
  have eq : (∑ y ∈ outN D x, v y k) =
      rowSum (labels c R v) i k + ∑ y ∈ outN (fun a b : Fiber i => D a b) x, v y k := by
    have lab : rowSum (labels c R v) i k = ∑ y, if R i y then v y k else 0 :=
      part_sum c (fun y => if R i y then v y k else 0)
    rw [lab, sum_outN_eq, sum_outN_eq,
      ← sum_subtype (univ.filter (fun y => c y = i)) (fun y => by simp)
        (fun y => if D x y then v y k else 0), sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : c y = i
    · simp [e, avoid _ _ e]
    have f := same x y (by rw [x.property]; exact Ne.symm e)
    rw [x.property] at f
    simp [f, e]
  rw [eq, ← sub_sub]

private lemma inner_bound (v : V → ι → ℝ) (t : ι → ℝ)
    (avoid : ∀ i x, c x = i → ¬ R i x)
    (same : ∀ x y, c x ≠ c y → (D x y ↔ R (c x) y)) (i : I)
    (inside : ∀ (s : ι → ℝ), 0 ≤ ∑ k, value 3 (fun a b : Fiber i => D a b)
      (fun a => v a k) (s k)) :
    0 ≤ 3 * ((∑ x : Fiber i, Blocks.error D v t x) -
      ∑ k, (t k - rowSum (labels c R v) i k) ^ 2) +
      ∑ x : Fiber i, ∑ y : Fiber i, Blocks.charge D v x y := by
  have h := inside (fun k => t k - rowSum (labels c R v) i k)
  rw [Blocks.decompose (fun a b : Fiber i => D a b) (fun a : Fiber i => v a)] at h
  simp_rw [shifted c v t avoid same i]
  simpa only [Blocks.charge, ne_eq, Subtype.val_inj, Blocks.gram] using h

end Partitions

open Partitions in
/-- Expand each vertex of a triangle-free quotient into a class with its
own vector bound. The set of targets of each quotient arc is arbitrary.
All sources of that arc point to the same targets. -/
theorem VectorBound.partition {V I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {Q : I → I → Prop} [DecidableRel Q] (c : V → I)
    (hf : IsQFree Q 3) (ht : ∀ i j k, Q i j → Q j k → ¬ Q i k)
    (R : I → V → Prop) [DecidableRel R]
    (cover : ∀ i x, R i x → Q i (c x))
    (same : ∀ x y, c x ≠ c y → (D x y ↔ R (c x) y))
    (child : ∀ i, VectorBound 3 (fun a b : {x : V // c x = i} => D a b)) :
    VectorBound 3 D := by
  have outside (x y : V) (ne : c x ≠ c y) (hit : D x y) : Q (c x) (c y) :=
    cover _ _ ((same _ _ ne).mp hit)
  have avoid (i : I) (x : V) (eq : c x = i) : ¬ R i x := by
    subst i
    exact fun e => isQFree_irrefl (by decide) hf _ (cover _ _ e)
  constructor
  · have asym (x y : V) (a : D x y) (b : D y x) : False := by
      by_cases eq : c x = c y
      · exact isQFree_asym le_rfl (child (c y)).oriented
          (u := ⟨x, eq⟩) (v := ⟨y, rfl⟩) a b
      exact isQFree_asym (by decide) hf (outside _ _ eq a) (outside _ _ (Ne.symm eq) b)
    intro k lo hi i walk
    interval_cases k
    · obtain ⟨j, a, eq⟩ := walk
      change j = i at eq
      subst j
      exact asym i i a a
    obtain ⟨j, a, k, b, eq⟩ := walk
    change k = i at eq
    exact asym i j a (eq ▸ b)
  intro ι _ v t hne
  have zero (i j : I) (no : ¬ Q i j) (k : ι) : labels c R v i j k = 0 := by
    refine sum_eq_zero fun x _ => ite_eq_right fun h => no ?_
    simpa only [x.property] using cover i x h
  have cost (j h : I) : 0 ≤ external c D v j h := by
    unfold external
    split
    · exact le_rfl
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => Blocks.charge_nonneg hne x y
  have outer := exterior hf ht (labels c R v) zero (external c D v) cost
    (pair_range c v (fun _ _ x y _ _ ne e => Or.inl (outside x y ne e)) hne) t
  have local_bound (i : I) := inner_bound c v t avoid same i (fun s =>
    (child i).good ι (fun x => v x) s (fun x y ne f g =>
      hne x y (fun e => ne (Subtype.ext e)) f g))
  have inner := sum_nonneg (s := univ) fun i _ => local_bound i
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, part_sum c (Blocks.error D v t)] at inner
  rw [Blocks.decompose, fee_total c D v]
  linarith only [outer, inner]

open Partitions in
/-- One selected source in each quotient row suffices. Targets outside
the union of those rows are ignored, as are arcs inside target classes.
In particular one can use an internal sink in each class even when
different sources of the same class have different external neighbors. -/
theorem VectorBound.of_representatives {V I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {Q : I → I → Prop} [DecidableRel Q] (c : V → I) (a : I → V) (inj : Function.Injective a)
    (ori : IsQFree D 2) (hf : IsQFree Q 3) (ht : ∀ i j k, Q i j → Q j k → ¬ Q i k)
    (cover : ∀ i x, D (a i) x → Q i (c x))
    (outside : ∀ i l x y, D (a i) x → D (a l) y → c x ≠ c y → D x y →
      Q (c x) (c y) ∨ Q (c y) (c x)) :
    VectorBound 3 D := by
  refine ⟨ori, ?_⟩
  intro ι _ v t hne
  let R := fun i => D (a i)
  have zero (i j : I) (no : ¬ Q i j) (k : ι) : labels c R v i j k = 0 := by
    refine sum_eq_zero fun x _ => ite_eq_right fun h => no ?_
    simpa only [x.property] using cover i x h
  have cost (j h : I) : 0 ≤ external c D v j h := by
    unfold external
    split
    · exact le_rfl
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => Blocks.charge_nonneg hne x y
  have outer := exterior hf ht (labels c R v) zero (external c D v) cost
    (pair_range c v outside hne) t
  have rows (i : I) (k : ι) :
      rowSum (labels c R v) i k = ∑ y ∈ outN D (a i), v y k := by
    rw [sum_outN_eq]
    exact part_sum c (fun y => if D (a i) y then v y k else 0)
  simp_rw [rows] at outer
  have sub : (∑ i, Blocks.error D v t (a i)) ≤ ∑ x, Blocks.error D v t x := by
    rw [← sum_image (f := Blocks.error D v t) (g := a) (fun _ _ _ _ e => inj e)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have paid := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun x : {x : V // c x = i} => fun _ =>
    sum_nonneg (s := univ) fun y : {y : V // c y = i} => fun _ =>
      Blocks.charge_nonneg hne x y
  rw [Blocks.decompose, fee_total c D v]
  unfold Blocks.error at *
  linarith only [outer, sub, paid]

end
end LeanCH.DirectCapstone.NonedgeEnergy
