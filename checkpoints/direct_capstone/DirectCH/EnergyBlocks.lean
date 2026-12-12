import checkpoints.direct_capstone.DirectCH.NonedgeEnergy
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # Nonedge energy on independent blocks

An average of outgoing rows into an independent set has nonnegative
inner products between all its summands. If the probability of hitting
any given target is at most λ, the diagonal and off-diagonal products
give a quantitative bound on the cost of the block. For a bipartite
orientation the two opposing bounds combine by finite minimax.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy

open Finset
noncomputable section

namespace Blocks

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
  {M : I → J → Prop} [DecidableRel M] {u : J → ι → ℝ} {p : I → ℝ} {l : ℝ}

/-- Probability of hitting a given column. -/
def hit (M : I → J → Prop) [DecidableRel M] (p : I → ℝ) (j : J) : ℝ :=
  ∑ i, if M i j then p i else 0

def load (M : I → J → Prop) [DecidableRel M] (u : J → ι → ℝ) (i : I) (k : ι) : ℝ :=
  ∑ j, if M i j then u j k else 0

def gram (u : J → ι → ℝ) (j h : J) : ℝ := ∑ k, u j k * u h k

def fee [DecidableEq J] (u : J → ι → ℝ) : ℝ :=
  ∑ j, ∑ h, if j = h then 0 else gram u j h

/-- Charge only the ordered distinct pairs in the target set. -/
def cost [DecidableEq J] (M : I → J → Prop) [DecidableRel M] (u : J → ι → ℝ)
    (t : ι → ℝ) : ℝ :=
  fee u + 3 * ∑ i, ∑ k, (t k - load M u i k) ^ 2

private lemma gram_sum (u : J → ι → ℝ) (w : J → ℝ) :
    (∑ k, (∑ j, w j * u j k) ^ 2) = ∑ j, ∑ h, w j * w h * gram u j h := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  unfold gram
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
private lemma load_diag (M : I → J → Prop) [DecidableRel M]
    (nn : ∀ j h, 0 ≤ gram u j h) (i : I) :
    (∑ j, if M i j then gram u j j else 0) ≤ ∑ k, load M u i k ^ 2 := by
  let w (j : J) := if M i j then (1 : ℝ) else 0
  have nz (j : J) : 0 ≤ w j := by unfold w; split <;> simp
  have eq (k : ι) : load M u i k = ∑ j, w j * u j k := by
    simp [w, load]
  simp_rw [eq]
  rw [gram_sum]
  refine sum_le_sum fun j _ => ?_
  have h := single_le_sum (s := univ) (f := fun z => w j * w z * gram u j z)
    (fun z _ => mul_nonneg (mul_nonneg (nz j) (nz z)) (nn j z)) (mem_univ j)
  by_cases hM : M i j
  · simpa only [w, hM, ↓reduceIte, one_mul] using h
  · simp [w, hM]

omit [Fintype ι] in
private lemma load_mean (M : I → J → Prop) [DecidableRel M]
    (u : J → ι → ℝ) (p : I → ℝ) (k : ι) :
    (∑ i, p i * load M u i k) = ∑ j, hit M p j * u j k := by
  simp only [load, hit, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]

omit [Fintype J] in
private lemma hit_nonneg (M : I → J → Prop) [DecidableRel M]
    (np : ∀ i, 0 ≤ p i) (j : J) : 0 ≤ hit M p j :=
  sum_nonneg fun i _ => by split <;> first | exact np i | exact le_rfl

private lemma mean_bound [DecidableEq J] (nn : ∀ j h, 0 ≤ gram u j h)
    (hl : 0 < l) (np : ∀ i, 0 ≤ p i) (cap : ∀ j, hit M p j ≤ l) :
    (∑ k, (∑ i, p i * load M u i k) ^ 2) ≤
      l ^ 2 * fee u + l * ∑ i, p i * ∑ k, load M u i k ^ 2 := by
  have diag : (∑ j, hit M p j * gram u j j) ≤ ∑ i, p i * ∑ k, load M u i k ^ 2 := by
    have h := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (load_diag M nn i) (np i)
    apply le_trans (le_of_eq ?_) h
    simp only [hit, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left diag hl.le))
  simp_rw [load_mean M u p]
  rw [gram_sum, fee, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have diagj : l * (hit M p j * gram u j j) =
      ∑ h, if j = h then l * (hit M p j * gram u j h) else 0 := by simp
  rw [mul_sum, diagj, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  by_cases eq : j = h
  · subst h
    simp only [↓reduceIte, mul_zero, zero_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cap j) (hit_nonneg M np j)) (nn j j)
  simp only [eq, ↓reduceIte, add_zero]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (cap j) (cap h) (hit_nonneg M np h) hl.le)
    (nn j h)

private lemma coordinate (np : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hl : 0 < l) (cap : ∀ i, p i ≤ l) (y : I → ℝ) (t : ℝ) :
    3 * l * (1 - l) * t ^ 2 ≤
      (1 + 2 * l) * ((∑ i, p i * y i) ^ 2 - l * (∑ i, p i * y i ^ 2) +
        3 * l ^ 2 * ∑ i, (t - y i) ^ 2) := by
  let Y := ∑ i, p i * y i
  have variance : Y ^ 2 ≤ ∑ i, p i * y i ^ 2 := by
    have e (i : I) :
        p i * (y i - Y) ^ 2 = p i * y i ^ 2 - 2 * Y * (p i * y i) + Y ^ 2 * p i := by ring
    have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (np i) (sq_nonneg (y i - Y))
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, total] at h
    unfold Y at *
    linarith only [h]
  have residual : t ^ 2 - 2 * t * Y + (∑ i, p i * y i ^ 2) ≤
      l * ∑ i, (t - y i) ^ 2 := by
    have e (i : I) :
        p i * (t - y i) ^ 2 = t ^ 2 * p i - 2 * t * (p i * y i) + p i * y i ^ 2 := by ring
    have h := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_right (cap i) (sq_nonneg (t - y i))
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, total, mul_one] at h
    exact h
  have pos : 0 < 1 + 2 * l := by positivity
  change _ ≤ (1 + 2 * l) * (Y ^ 2 - _ + _)
  linear_combination (2 * l * (1 + 2 * l)) * variance +
    (3 * l * (1 + 2 * l)) * residual + sq_nonneg ((1 + 2 * l) * Y - 3 * l * t)

/-- Quantitative bound for a law on the rows. All target pairs have
nonnegative Gram products. Both the row probabilities and the probability
of hitting any particular target are bounded by l. -/
theorem weighted_block [DecidableEq J] (nn : ∀ j h, 0 ≤ gram u j h)
    (hl : 0 < l) (np : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (rows : ∀ i, p i ≤ l) (cols : ∀ j, hit M p j ≤ l) (t : ι → ℝ) :
    3 * (1 - l) * (∑ k, t k ^ 2) ≤ l * (1 + 2 * l) * cost M u t := by
  have h := sum_le_sum (s := univ) fun k _ =>
    coordinate np total hl rows (fun i => load M u i k) (t k)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_comm (f := fun k i => p i * load M u i k ^ 2),
    sum_comm (f := fun k i => (t k - load M u i k) ^ 2)] at h
  simp_rw [← mul_sum] at h
  apply le_of_mul_le_mul_left _ hl
  unfold cost
  linear_combination h + (1 + 2 * l) * mean_bound nn hl np cols

/-- The tangent at l = 1/2 is convenient for combining the two sides
of a bipartite orientation. -/
theorem tangent [DecidableEq J] (nn : ∀ j h, 0 ≤ gram u j h)
    (hl : 0 < l) (np : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (rows : ∀ i, p i ≤ l) (cols : ∀ j, hit M p j ≤ l) (t : ι → ℝ) :
    (21 - 30 * l) * (∑ k, t k ^ 2) ≤ 4 * cost M u t := by
  have base := weighted_block nn hl np total rows cols t
  have gain := mul_nonneg (mul_nonneg (sq_nonneg (2 * l - 1))
    (show 0 ≤ 15 * l + 12 by positivity))
    (sum_nonneg (s := univ) fun k _ => sq_nonneg (t k))
  apply le_of_mul_le_mul_left _ (show 0 < l * (1 + 2 * l) by positivity)
  linear_combination 4 * base + gain

private def payoff [DecidableEq J] (M : I → J → Prop) [DecidableRel M]
    (u : J → ι → ℝ) (t : ι → ℝ) (j : J) (i : I) : ℝ :=
  4 * cost M u t - 21 * (∑ k, t k ^ 2) +
    (if M i j then (1 : ℝ) else 0) * (30 * ∑ k, t k ^ 2)

private lemma response [DecidableEq J] [Nonempty J]
    (exit : ∀ i, ∃ j, M i j) (nn : ∀ j h, 0 ≤ gram u j h) (t : ι → ℝ)
    (p : I → ℝ) (np : ∀ i, 0 ≤ p i) :
    ∃ j, 0 ≤ ∑ i, payoff M u t j i * p i := by
  let mass := ∑ i, p i
  rcases (sum_nonneg (s := univ) fun i _ => np i).eq_or_lt with zero | pos
  · have all (i : I) : p i = 0 := le_antisymm
      ((single_le_sum (f := p) (fun j _ => np j) (mem_univ i)).trans zero.ge) (np i)
    exact ⟨Classical.arbitrary J, by simp [all]⟩
  let w (i) := p i / mass
  have nw : ∀ i, 0 ≤ w i := fun i => div_nonneg (np i) pos.le
  have total : ∑ i, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self pos.ne'
  obtain ⟨j, _, maxj⟩ := exists_max_image univ (hit M w) univ_nonempty
  have cap (i : I) : w i ≤ hit M w j := by
    obtain ⟨a, edge⟩ := exit i
    apply le_trans _ (maxj a (mem_univ a))
    have h := single_le_sum (s := univ) (f := fun i => if M i a then w i else 0)
      (fun k _ => by split <;> first | exact nw k | exact le_rfl) (mem_univ i)
    simpa only [hit, edge, ↓reduceIte] using h
  obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, w i) ≠ 0 by rw [total]; norm_num)
  have hp := lt_of_lt_of_le ((nw i).lt_of_ne nz.symm) (cap i)
  have h := tangent nn hp nw total cap (fun i => maxj i (mem_univ _)) t
  refine ⟨j, ?_⟩
  have good : 0 ≤ ∑ i, payoff M u t j i * w i := by
    have term (i : I) : payoff M u t j i * w i =
        (4 * cost M u t - 21 * (∑ k, t k ^ 2)) * w i +
          (if M i j then w i else 0) * (30 * ∑ k, t k ^ 2) := by
      unfold payoff
      split <;> ring
    simp only [term, sum_add_distrib, ← mul_sum, ← sum_mul, total]
    unfold hit at h
    linarith only [h]
  unfold w at good
  simp only [← mul_div_assoc, ← sum_div] at good
  have hp : 0 < mass := pos
  rw [le_div_iff₀ hp, zero_mul] at good
  exact good

/-- Opposite row systems cannot both have a low cost. Orientation is
needed only to exclude a pair of opposite hits. -/
theorem opposite_blocks [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    {N : J → I → Prop} [DecidableRel N] (disj : ∀ i j, M i j → ¬ N j i)
    (exitM : ∀ i, ∃ j, M i j) (exitN : ∀ j, ∃ i, N j i)
    (v : I → ι → ℝ) (u : J → ι → ℝ) (t : ι → ℝ)
    (nv : ∀ i h, 0 ≤ gram v i h) (nu : ∀ j h, 0 ≤ gram u j h) :
    3 * (∑ k, t k ^ 2) ≤ cost M u t + cost N v t := by
  obtain ⟨w, nw, total, bound⟩ :=
    (Endpoint.minimax (payoff M u t)).mp (response exitM nu t)
  obtain ⟨i, hi⟩ := response exitN nv t w nw
  have step (j : J) :
      w j * payoff M u t j i + payoff N v t i j * w j ≤
      w j * (4 * (cost M u t + cost N v t) - 12 * ∑ k, t k ^ 2) := by
    have nn := mul_nonneg (nw j) (sum_nonneg (s := univ) fun k _ => sq_nonneg (t k))
    unfold payoff
    split_ifs with a b b
    · exact (disj _ _ a b).elim
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
    · linarith only [nn]
  have h := sum_le_sum (s := univ) fun j _ => step j
  rw [sum_add_distrib, ← sum_mul, total] at h
  linarith only [h, bound i, hi]

end Blocks

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D] {v : V → ι → ℝ}

namespace Blocks

def charge (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (i j : V) : ℝ :=
  if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then gram v i j else 0

def error (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) (i : V) : ℝ :=
  ∑ k, (t k - ∑ j ∈ outN D i, v j k) ^ 2

lemma decompose (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) :
    (∑ k, value 3 D (fun i => v i k) (t k)) =
      3 * ((∑ i, error D v t i) - ∑ k, t k ^ 2) + ∑ i, ∑ j, charge D v i j := by
  have h : (∑ k, missingMass D (fun i => v i k)) = ∑ i, ∑ j, charge D v i j := by
    unfold missingMass
    rw [sum_comm (f := fun k i => ∑ j,
      if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then v i k * v j k else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (f := fun k j =>
      if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then v i k * v j k else 0)]
    refine sum_congr rfl fun j _ => ?_
    unfold charge
    split <;> simp [gram]
  unfold value error
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h,
    sum_comm (f := fun k i => (t k - ∑ j ∈ outN D i, v j k) ^ 2)]
  norm_num

omit [Fintype V] in
lemma charge_nonneg
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) (i j : V) :
    0 ≤ charge D v i j := by
  unfold charge
  split
  · next h => exact hne i j h.1 h.2.1 h.2.2
  · exact le_rfl

omit [Fintype V] [DecidableRel D] in
lemma independent_gram (S : Finset V) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ D i j)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k)
    (i j : S) : 0 ≤ gram (fun a : S => v a) i j := by
  by_cases eq : i.val = j.val
  · have h : i = j := Subtype.ext eq
    subst j
    exact sum_nonneg fun k _ => mul_self_nonneg _
  exact hne _ _ eq (ind _ i.property _ j.property) (ind _ j.property _ i.property)

/-- Transfer a rectangular cost to the original graph. Only the rows in
R and ordered pairs whose first label is in the independent set S are used. -/
lemma cost_le (R S : Finset V) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ D i j)
    (rows : ∀ i ∈ R, ∀ j, D i j → j ∈ S)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) (t : ι → ℝ) :
    cost (fun (a : R) (b : S) => D a b) (fun b : S => v b) t ≤
      (∑ i ∈ S, ∑ j, charge D v i j) + 3 * ∑ i ∈ R, error D v t i := by
  unfold cost
  refine add_le_add ?_ (le_of_eq (congrArg (fun x : ℝ => 3 * x) ?_))
  · unfold fee
    rw [← sum_coe_sort S (fun i => ∑ j, charge D v i j)]
    refine sum_le_sum fun i _ => ?_
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun j _ _ => charge_nonneg hne i j))
    rw [← sum_coe_sort S (charge D v i)]
    refine sum_le_sum fun j _ => le_of_eq ?_
    simp only [charge, ne_eq, Subtype.val_inj, ind _ i.property _ j.property,
      ind _ j.property _ i.property, not_false_eq_true, and_self, and_true, ite_not]
    rfl
  rw [← sum_coe_sort R (error D v t)]
  refine sum_congr rfl fun i _ => ?_
  unfold error
  refine sum_congr rfl fun k _ => ?_
  have eq : load (fun (a : R) (b : S) => D a b) (fun b : S => v b) i k =
      ∑ j ∈ outN D i, v j k := by
    rw [load, sum_outN_eq, sum_coe_sort S (fun j => if D i j then v j k else 0)]
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact ite_eq_right (fun hit => hj (rows i i.property j hit))
  rw [eq]

end Blocks

/-- Nonedge energy is nonnegative on every bipartite orientation, for
arbitrary vector labels with nonnegative products on nonedges. -/
theorem vector_bipartite [Nonempty V] (hf : IsQFree D 2) (L : Finset V)
    (cross : ∀ i j, D i j → (i ∈ L ↔ j ∉ L))
    (v : V → ι → ℝ) (t : ι → ℝ)
    (hne : ∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k, v i k * v j k) :
    0 ≤ ∑ k, value 3 D (fun i => v i k) (t k) := by
  rw [Blocks.decompose]
  by_cases exit : ∀ i, ∃ j, D i j
  swap
  · push Not at exit
    obtain ⟨s, sink⟩ := exit
    have row : Blocks.error D v t s = ∑ k, t k ^ 2 := by
      simp [Blocks.error, sum_outN_eq, sink]
    have h := single_le_sum (s := univ) (f := Blocks.error D v t)
      (fun i _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ s)
    rw [row] at h
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
      (sum_nonneg fun i _ => sum_nonneg fun j _ => Blocks.charge_nonneg hne i j)
  let R := Lᶜ
  have toR (i : V) (hi : i ∈ L) (j : V) (e : D i j) : j ∈ R :=
    mem_compl.mpr ((cross i j e).mp hi)
  have toL (i : V) (hi : i ∈ R) (j : V) (e : D i j) : j ∈ L :=
    Classical.byContradiction fun hj => mem_compl.mp hi ((cross i j e).mpr hj)
  have indL (i : V) (hi : i ∈ L) (j : V) (hj : j ∈ L) (e : D i j) : False :=
    mem_compl.mp (toR i hi j e) hj
  have indR (i : V) (hi : i ∈ R) (j : V) (hj : j ∈ R) (e : D i j) : False :=
    mem_compl.mp hj (toL i hi j e)
  have left : L.Nonempty := by
    let i := Classical.arbitrary V
    by_cases hi : i ∈ L
    · exact ⟨i, hi⟩
    obtain ⟨j, e⟩ := exit i
    exact ⟨j, toL i (mem_compl.mpr hi) j e⟩
  let _ : Nonempty L := left.to_subtype
  obtain ⟨a, ha⟩ := left
  obtain ⟨b, edge⟩ := exit a
  let _ : Nonempty R := ⟨⟨b, toR a ha b edge⟩⟩
  have h := Blocks.opposite_blocks
    (M := fun (i : L) (j : R) => D i j) (N := fun (j : R) (i : L) => D j i)
    (fun _ _ => isQFree_asym le_rfl hf)
    (fun i => by
      obtain ⟨j, e⟩ := exit i
      exact ⟨⟨j, toR i i.property j e⟩, e⟩)
    (fun j => by
      obtain ⟨i, e⟩ := exit j
      exact ⟨⟨i, toL j j.property i e⟩, e⟩)
    (fun i : L => v i) (fun j : R => v j) t
    (Blocks.independent_gram L indL hne) (Blocks.independent_gram R indR hne)
  have total := h.trans (add_le_add (Blocks.cost_le L R indR toR hne t)
    (Blocks.cost_le R L indL toL hne t))
  rw [← sum_add_sum_compl L (Blocks.error D v t),
    ← sum_add_sum_compl L (fun i => ∑ j, Blocks.charge D v i j)]
  unfold R at total
  linarith only [total]

end
end LeanCH.DirectCapstone.NonedgeEnergy
