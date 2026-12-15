import checkpoints.direct_capstone.DirectCH.SelectorFibers

/-! # Charging external exits to a common class -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace GroupExits
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {c p : V → I} {e : V → Finset V}
    {w : V → ℝ}

def mass (w : V → ℝ) (c : V → I) (a : I) :=
  ∑ j, if c j = a then w j else 0

def inner (D : V → V → Prop) [DecidableRel D] (c : V → I) (w : V → ℝ) (i : V) :=
  w i + 3 * ∑ j ∈ (outN D i).filter (fun j => c j = c i), w j

def excess (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  w i + 3 * (∑ j ∈ outN D i, w j) - ∑ j, w j

def outer (D : V → V → Prop) [DecidableRel D] (c : V → I) (i : V) :=
  (outN D i).filter fun j => c j ≠ c i

def back (D : V → V → Prop) [DecidableRel D] (c : V → I) (i : V) :=
  (inN D i).filter fun j => c j ≠ c i

def tails (D : V → V → Prop) [DecidableRel D] (c p : V → I) (i : V) :=
  (outer D c i).filter fun j => p j = p i

def parents (D : V → V → Prop) [DecidableRel D] (c p : V → I) (i : V) :=
  (back D c i).filter fun j => p j = p i

def spare (D : V → V → Prop) [DecidableRel D] (c : V → I) (e : V → Finset V) (i : V) :=
  univ.filter fun k => c k ≠ c i ∧ ¬ D i k ∧ ¬ D k i ∧ k ∉ e i

/-- The price label p is separate from the class c. Only repetitions across
classes need a restriction on where the repeated rows can send mass. -/
structure Plan (D : V → V → Prop) [DecidableRel D] (c p : V → I)
    (e : V → Finset V) : Prop where
  away : ∀ i k, k ∈ e i → c k ≠ c i ∧ ¬ D i k ∧ ¬ D k i ∧ p k ≠ p i
  step : ∀ i j, j ∈ tails D c p i → ∀ k, D j k → ¬ D i k → c k ≠ c i ∧ k ∉ e i

private theorem partition (hf : IsQFree D 3) (h : Plan D c p e) (i : V) (w : V → ℝ) :
    mass w c (c i) + (∑ j ∈ outer D c i, w j) + (∑ j ∈ back D c i, w j) +
      (∑ j ∈ e i, w j) + (∑ j ∈ spare D c e i, w j) = ∑ j, w j := by
  have eq : (∑ j ∈ e i, w j) = ∑ j, if j ∈ e i then w j else 0 := by
    rw [← sum_filter]; simp
  rw [eq]
  simp only [mass, outer, back, outN, inN, spare, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases g : j ∈ e i
  · obtain ⟨a,b,d,_⟩ := h.away i j g
    simp [g,a,b,d]
  by_cases s : c j = c i
  · simp [g,s]
  by_cases a : D i j
  · simp [g,s,a,isQFree_asym (by decide : 2 ≤ 3) hf a]
  by_cases b : D j i <;> simp [g,s,a,b]

omit [DecidableEq V] in
theorem split (D : V → V → Prop) [DecidableRel D] (c : V → I) (w : V → ℝ) (i : V) :
    w i + 3 * (∑ j ∈ outN D i, w j) =
      inner D c w i + 3 * (∑ j ∈ outer D c i, w j) := by
  unfold inner outer
  rw [add_assoc, ← mul_add, sum_filter_add_sum_filter_not]

private theorem group_bound (h : Plan D c p e) (nw : ∀ i, 0 ≤ w i) (i : V) :
    mass w p (p i) ≤ mass w c (c i) + (∑ j ∈ tails D c p i, w j) +
      (∑ j ∈ parents D c p i, w j) + ∑ j ∈ spare D c e i, w j := by
  simp only [mass, tails, parents, outer, back, outN, inN, spare, sum_filter,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have pos := nw j
  by_cases a : p j = p i
  · have no : j ∉ e i := fun b => (h.away i j b).2.2.2 a
    simp only [a, no, not_false_eq_true, ite_true]
    split_ifs <;> first | tauto | linarith
  simp only [a, ite_false]
  split_ifs <;> linarith

private theorem saving (hf : IsQFree D 3) (h : Plan D c p e) (nw : ∀ i, 0 ≤ w i)
    (i j : V) (hj : j ∈ tails D c p i) :
    3 * (∑ k ∈ tails D c p i, w k) + excess D w j + w i ≤
      excess D w i + 3 * (∑ k ∈ spare D c e i, w k) +
        (w j + 3 * (∑ k ∈ tails D c p i ∩ outN D j, w k)) := by
  let S := tails D c p i
  let L := spare D c e i
  have a := mem_outN.mp (mem_filter.mp (mem_filter.mp hj).1).1
  have sub : outN D j ⊆ (S ∩ outN D j) ∪ (outN D i \ S) ∪ L := by
    intro k hk
    by_cases edge : D i k
    · apply mem_union_left
      by_cases g : k ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨g,hk⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_outN.mpr edge,g⟩)
    have b := mem_outN.mp hk
    obtain ⟨dif,miss⟩ := h.step i j hj k b edge
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,dif,edge,isQFree_no_tri le_rfl hf a b,miss⟩)
  have bound (A B : Finset V) : (∑ k ∈ A ∪ B, w k) ≤ (∑ k ∈ A, w k) + ∑ k ∈ B, w k :=
    (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (f := w) fun k _ => nw k)).trans_eq
      sum_union_inter
  have le := (sum_le_sum_of_subset_of_nonneg sub (f := w) (fun k _ _ => nw k)).trans
    ((bound _ L).trans (add_le_add_left (bound _ _) _))
  have part := sum_sdiff (f := w) (show S ⊆ outN D i from fun _ hk =>
    (mem_filter.mp (mem_filter.mp hk).1).1)
  unfold excess
  linarith only [le,part]

/-- Each term can have either sign. The last payment is the actual mass
of unused nonneighbors outside the source class. -/
def bill (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c p : V → I)
    (e : V → Finset V) (f : V → V) (i : V) :=
  4 * (inner D c w i - mass w c (c i)) +
  2 * (w (f i) + 3 * (∑ j ∈ outN D (f i), w j) -
    3 * (∑ j ∈ e i, w j) - mass w c (p i)) - ∑ j ∈ spare D c e i, w j


/-- An allowance at i pays for other external tails using its price label. -/
def Allowance (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c p : V → I)
    (e : V → Finset V) (a : V → ℝ) : Prop :=
  ∀ i, 2 * (∑ j ∈ tails D c p i, w j) ≤ a i + 4 * (∑ j ∈ spare D c e i, w j)

private theorem row (hf : IsQFree D 3) (h : Plan D c p e) (nw : ∀ i, 0 ≤ w i)
    {a : V → ℝ} (pay : Allowance D w c p e a) (f : V → V) (i : V) :
    mass w c (c i) + mass w p (p i) + (∑ j ∈ tails D c p i, w j) +
        6 * (∑ j ∈ back D c i, w j) + (4 * excess D w i + 2 * excess D w (f i) - a i) ≤
    2 * mass w c (p i) + (∑ j ∈ parents D c p i, w j) +
        6 * (∑ j ∈ outer D c i, w j) + bill D w c p e f i := by
  unfold bill excess
  linarith only [pay i,partition hf h i w,group_bound h nw i,split D c w i]

omit [DecidableEq V] in
private theorem exchange (D : V → V → Prop) [DecidableRel D] (c p : V → I)
    (w : V → ℝ) :
    (∑ i, w i * (∑ j ∈ outer D c i, w j)) = (∑ i, w i * (∑ j ∈ back D c i, w j)) ∧
    (∑ i, w i * (∑ j ∈ tails D c p i, w j)) =
      (∑ i, w i * (∑ j ∈ parents D c p i, w j)) := by
  simp only [tails, parents, outer, back, outN, inN, sum_filter, mul_sum]
  constructor <;> rw [sum_comm] <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  all_goals
    simp only [ne_comm (a := c i) (b := c j), eq_comm (a := p i) (b := p j),
      mul_ite, mul_zero, mul_comm (w j) (w i)]

variable [Fintype I]

omit [DecidableEq V] in
private theorem pair (c p : V → I) (w : V → ℝ) :
    (∑ i, w i * (2 * mass w c (p i))) ≤
      (∑ i, w i * mass w c (c i)) + ∑ i, w i * mass w p (p i) := by
  have push (a : V → I) (b : I → ℝ) :
      (∑ i, w i * b (a i)) = ∑ j, mass w a j * b j := by
    simp only [mass, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (f := fun j i => if a i = j then w i * b j else 0)]
    simp
  rw [push p (fun j => 2 * mass w c j), push c (mass w c), push p (mass w p),
    ← sum_add_distrib]
  exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (mass w c j - mass w p j)]


theorem Plan.sum_bound (h : Plan D c p e) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    {a : V → ℝ} (pay : Allowance D w c p e a) (f : V → V) :
    (∑ i, w i * (4 * excess D w i + 2 * excess D w (f i) - a i)) ≤
      ∑ i, w i * bill D w c p e f i := by
  have le := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row hf h nw pay f i) (nw i)
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) (6 : ℝ), ← mul_sum] at le
  obtain ⟨a1,b⟩ := exchange D c p w
  linarith only [le,a1,b,pair c p w]

/-- Each lower bound m i can be chosen separately using only the
pivot, its comparison row, and the external tails sharing its label. -/
def Floor (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c p : V → I)
    (f : V → V) (m : V → ℝ) : Prop :=
  ∀ i, m i ≤ excess D w i ∧ m i ≤ excess D w (f i) ∧
    ∀ j ∈ tails D c p i, m i ≤ excess D w j

theorem Plan.discount (h : Plan D c p e) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    {f : V → V} {m : V → ℝ} (low : Floor D w c p f m) :
    (∑ i, w i * (8 * excess D w i + 10 * m i)) ≤
      3 * ∑ i, w i * bill D w c p e f i := by
  let a i := (4 / 3 : ℝ) * (excess D w i - m i)
  have pay : Allowance D w c p e a := by
    intro i
    by_cases ne : (tails D c p i).Nonempty
    · obtain ⟨j,hj,sm⟩ := SelectorFiber.light hf ne w nw
      dsimp only [a]
      linarith only [saving hf h nw i j hj, sm, (low i).2.2 j hj,nw j,nw i]
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    have nn : 0 ≤ ∑ k ∈ spare D c e i, w k := sum_nonneg fun k _ => nw k
    dsimp only [a]
    linarith only [nn,(low i).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_bound hf nw pay f) (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (by dsimp only [a]; linarith only [(low i).2.1]) (nw i)

/-- With the sharp internal estimate just on the repeated external
tails, half the original score and half the chosen floor suffice. -/
theorem Plan.half (h : Plan D c p e) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    {f : V → V} {m : V → ℝ} (low : Floor D w c p f m)
    (light : ∀ i, (tails D c p i).Nonempty → ∃ j ∈ tails D c p i,
      w j + 3 * (∑ k ∈ tails D c p i ∩ outN D j, w k) ≤ ∑ k ∈ tails D c p i, w k) :
    3 * (∑ i, w i * (excess D w i + m i)) ≤
      ∑ i, w i * bill D w c p e f i := by
  let a i := excess D w i - m i
  have pay : Allowance D w c p e a := by
    intro i
    have nn : 0 ≤ ∑ k ∈ spare D c e i, w k := sum_nonneg fun k _ => nw k
    dsimp only [a]
    by_cases ne : (tails D c p i).Nonempty
    · obtain ⟨j,hj,sm⟩ := light i ne
      linarith only [saving hf h nw i j hj, sm, (low i).2.2 j hj,nw i,nn]
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    linarith only [nn,(low i).1]
  refine le_trans ?_ (h.sum_bound hf nw pay f)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (by dsimp only [a]; linarith only [(low i).2.1]) (nw i)

theorem Plan.weighted [Nonempty V] (h : Plan D c p e) (hf : IsQFree D 3)
    (nw : ∀ i, 0 ≤ w i) (f : V → V) (ok : (∑ i, w i * bill D w c p e f i) ≤ 0) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_contra! fail
  have bad (i : V) : 0 < excess D w i := sub_pos.mpr (fail i)
  have anypos : ∃ i, 0 < w i := by
    by_contra! np
    have eq : w = 0 := funext fun i => le_antisymm (np i) (nw i)
    obtain ⟨i⟩ := ‹Nonempty V›
    have hi := fail i
    simp [eq] at hi
  obtain ⟨j,hj⟩ := anypos
  obtain ⟨k,_,mn⟩ := exists_min_image (univ : Finset V) (excess D w) univ_nonempty
  have low : Floor D w c p f (fun _ => excess D w k) :=
    fun i => ⟨mn i (mem_univ _),mn _ (mem_univ _),fun u _ => mn u (mem_univ _)⟩
  have pos (i) : 0 < 8 * excess D w i + 10 * excess D w k := by linarith only [bad i,bad k]
  have gt : 0 < ∑ i, w i * (8 * excess D w i + 10 * excess D w k) :=
    sum_pos' (fun i _ => mul_nonneg (nw i) (pos i).le)
      ⟨j,mem_univ _,mul_pos hj (pos j)⟩
  linarith only [gt,h.discount hf nw low,ok]

/-- Separate local sufficient conditions for the two payments. -/
theorem Plan.of_small [Nonempty V] (h : Plan D c p e) (hf : IsQFree D 3)
    (nw : ∀ i, 0 ≤ w i) (f : V → V) (small : ∀ i, inner D c w i ≤ mass w c (c i))
    (sel : ∀ i, c (f i) = p i) (sub : ∀ i, outer D c (f i) ⊆ e i) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  apply h.weighted hf nw f
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (nw i) ?_
  unfold bill
  rw [split D c w (f i), ← sel]
  have le := sum_le_sum_of_subset_of_nonneg (sub i) (f := w) (fun j _ _ => nw j)
  have pos : 0 ≤ ∑ j ∈ spare D c e i, w j := sum_nonneg fun j _ => nw j
  linarith only [small i,small (f i),le,pos]

end GroupExits

end
end LeanCH.DirectCapstone.SquareLift
