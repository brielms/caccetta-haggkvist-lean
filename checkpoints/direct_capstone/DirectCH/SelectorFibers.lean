import checkpoints.direct_capstone.DirectCH.SelectorDual

/-! # Paying for repeated choices of an outgoing neighborhood

A selected row f(i) has all its targets among the nonneighbors of i.
Several vertices may select the same row. The Gram square of each
fiber bounds the cost of these collisions. For arcs within a fiber
one further comparison to an internal row pays for their contribution.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

namespace SelectorFiber
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {f : V → V}

/-- All selected targets must be distinct from the pivot and unrelated
to it in both directions. -/
def Separated (D : V → V → Prop) (f : V → V) : Prop :=
  ∀ i k, D (f i) k → i ≠ k ∧ ¬ D i k ∧ ¬ D k i

def group (f : V → V) (i : V) := univ.filter fun j => f j = f i

def internal (D : V → V → Prop) [DecidableRel D] (f : V → V) (i : V) :=
  (outN D i).filter fun j => f j = f i

def leftOver (D : V → V → Prop) [DecidableRel D] (f : V → V) (i : V) :=
  univ.filter fun j => i ≠ j ∧ ¬ D i j ∧ ¬ D j i ∧ ¬ D (f i) j

private lemma collision_scalar (f : V → V) (x : V → ℝ) :
    2 * (∑ i, x i * x (f i)) ≤
      (∑ i, x i * x i) + ∑ i, ∑ j ∈ group f i, x i * x j := by
  let t (k : V) := ∑ i, if f i = k then x i else 0
  have test (a : V → ℝ) :
      ∑ k, t k * a k = ∑ i, x i * a (f i) := by
    simp only [t, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  have h : 2 * (∑ k, t k * x k) ≤ (∑ k, x k * x k) + ∑ k, t k * t k := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (x k - t k)]
  rw [test x, test t] at h
  simpa only [group, sum_filter, t, mul_sum, mul_ite, mul_zero] using h

theorem collision (f : V → V) {m : ℕ} (v : V → Fin m → ℝ)
    (G : V → V → ℝ) (eq : ∀ i j, G i j = ∑ k, v i k * v j k) :
    2 * (∑ i, G i (f i)) ≤ (∑ i, G i i) + ∑ i, ∑ j ∈ group f i, G i j := by
  simp_rw [eq]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin m))),
    sum_comm (f := fun (i : V) (k : Fin m) => v i k * v i k)]
  have swap (i) : (∑ j ∈ group f i, ∑ k, v i k * v j k) =
      ∑ k, ∑ j ∈ group f i, v i k * v j k := sum_comm
  simp_rw [swap]
  rw [sum_comm (f := fun (i : V) (k : Fin m) => ∑ j ∈ group f i, v i k * v j k),
    mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun k _ => collision_scalar f (fun i => v i k)

private lemma partition (hf : IsQFree D 3) (sep : Separated D f)
    (i : V) (x : V → ℝ) :
    x i + (∑ k ∈ outN D i, x k) + (∑ k ∈ inN D i, x k) +
      (∑ k ∈ outN D (f i), x k) + (∑ k ∈ leftOver D f i, x k) = ∑ k, x k := by
  have d : x i = ∑ k : V, if i = k then x k else 0 := by simp
  rw [d]
  simp only [sum_outN_eq, sum_inN_eq, leftOver, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have irr := isQFree_irrefl (by decide : 1 ≤ 3) hf i
  by_cases eq : i = k
  · subst k
    simp [irr, show ¬ D (f i) i from fun e => (sep i i e).1 rfl]
  by_cases e : D (f i) k
  · obtain ⟨_, no, rev⟩ := sep i k e
    simp [e, no, rev, eq]
  by_cases a : D i k
  · simp [e, a, isQFree_asym (by decide : 2 ≤ 3) hf a, eq]
  by_cases b : D k i <;> simp [e, a, b, eq]

private lemma split_group (sep : Separated D f) (i : V)
    (x : V → ℝ) (nn : ∀ k, 0 ≤ x k) :
    (∑ j ∈ group f i, x j) ≤ x i + (∑ j ∈ internal D f i, x j) +
      (∑ j ∈ (inN D i).filter (fun j => f j = f i), x j) +
      ∑ j ∈ leftOver D f i, x j := by
  have d : x i = ∑ k : V, if i = k then x k else 0 := by simp
  rw [d]
  simp only [group, internal, leftOver, inN, outN, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := nn j
  by_cases e : f j = f i
  · have no : ¬ D (f i) j := fun a => (sep j j (e.symm ▸ a)).1 rfl
    by_cases eq : i = j
    · subst i
      by_cases a : D j j <;> simp [a]
      linarith
    by_cases a : D i j <;> by_cases b : D j i <;>
      simp [e, a, b, no, eq]
    linarith
  simp [e]
  split_ifs <;> linarith

private lemma light (hf : IsQFree D 3) {S : Finset V} (ne : S.Nonempty)
    (x : V → ℝ) (nn : ∀ k, 0 ≤ x k) :
    ∃ i ∈ S, x i + 2 * (∑ j ∈ S ∩ outN D i, x j) ≤ ∑ j ∈ S, x j := by
  have path (i : V) : (∑ j ∈ S ∩ outN D i, x j) =
      ∑ j ∈ S, if D i j then x j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp [mem_outN]
  let a (i j : V) := if D i j then x i * x j else 0
  have pair (i j : V) : (if i = j then x i * x j else 0) + a i j + a j i ≤ x i * x j := by
    have pos := mul_nonneg (nn i) (nn j)
    by_cases e : i = j
    · subst j
      simp [a, isQFree_irrefl (by decide : 1 ≤ 3) hf]
    by_cases g : D i j
    · simp [a, g, e, isQFree_asym (by decide : 2 ≤ 3) hf g]
    by_cases k : D j i <;> simp [a, e, g, k, mul_comm (x j) (x i), pos]
  have le := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => pair i j
  simp only [sum_add_distrib, sum_ite_eq] at le
  have diag : (∑ i ∈ S, if i ∈ S then x i * x i else 0) = ∑ i ∈ S, x i * x i :=
    sum_congr rfl fun i hi => ite_eq_left hi
  rw [diag, sum_comm (f := fun i j => a j i)] at le
  by_cases pos : ∃ i ∈ S, 0 < x i
  · obtain ⟨i, hi, pos⟩ := pos
    by_contra! bad
    have lt : (∑ i ∈ S, x i * (∑ j ∈ S, x j)) <
        ∑ i ∈ S, x i * (x i + 2 * ∑ j ∈ S ∩ outN D i, x j) :=
      sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (bad k hk).le (nn k))
        ⟨i, hi, mul_lt_mul_of_pos_left (bad i hi) pos⟩
    have row (u) : x u * (x u + 2 * ∑ j ∈ S ∩ outN D u, x j) =
        x u * x u + 2 * ∑ j ∈ S, a u j := by
      rw [path, mul_add, mul_left_comm, mul_sum]
      simp only [a, mul_ite, mul_zero]
    simp only [row, sum_add_distrib, ← mul_sum] at lt
    simp only [← mul_sum] at le
    linarith only [le, lt]
  push Not at pos
  obtain ⟨i, hi⟩ := ne
  refine ⟨i, hi, ?_⟩
  have zero (T : Finset V) (sub : T ⊆ S) : (∑ j ∈ T, x j) = 0 :=
    sum_eq_zero fun j hj => le_antisymm (pos j (sub hj)) (nn j)
  rw [zero _ (inter_subset_left), zero _ (Subset.refl _)]
  linarith [pos i hi]

private lemma improve (hf : IsQFree D 3) (sep : Separated D f)
    (i : V) (x : V → ℝ) (nn : ∀ k, 0 ≤ x k) (z : ℝ)
    (self : z ≤ selectorCost 3 D x i)
    (sub : ∀ j ∈ internal D f i, z ≤ selectorCost 3 D x j) :
    2 * z + 3 * (∑ j ∈ internal D f i, x j) ≤
      2 * selectorCost 3 D x i + 6 * ∑ j ∈ leftOver D f i, x j := by
  let S := internal D f i
  let R := leftOver D f i
  by_cases ne : S.Nonempty
  swap
  · rw [show internal D f i = ∅ from not_nonempty_iff_eq_empty.mp ne, sum_empty]
    linarith only [self, show 0 ≤ ∑ j ∈ leftOver D f i, x j from sum_nonneg fun _ _ => nn _]
  obtain ⟨u, hu, small⟩ := light hf ne x nn
  have low := sub u hu
  obtain ⟨iu, fu⟩ := mem_filter.mp hu
  have outs : outN D u ⊆ (S ∩ outN D u) ∪ (outN D i \ S) ∪ R := by
    intro k hk
    by_cases g : D i k
    · apply mem_union_left
      by_cases kS : k ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨kS, hk⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_outN.mpr g, kS⟩)
    have e := mem_outN.mp hk
    have a := mem_outN.mp iu
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun eq => ?_, g,
      isQFree_no_tri le_rfl hf a e, fun h => ?_⟩)
    · exact isQFree_asym (by decide : 2 ≤ 3) hf a (eq.symm ▸ e)
    exact (sep u k (fu.symm ▸ h)).2.1 e
  have bound (U W : Finset V) : (∑ k ∈ U ∪ W, x k) ≤
      (∑ k ∈ U, x k) + ∑ k ∈ W, x k :=
    (le_add_of_nonneg_right (sum_nonneg (s := U ∩ W) (f := x) fun k _ => nn k)).trans_eq
      sum_union_inter
  have le := (sum_le_sum_of_subset_of_nonneg outs (f := x) (fun k _ _ => nn k)).trans
    ((bound _ R).trans (add_le_add_left (bound _ _) _))
  have decomp := sum_sdiff (f := x) (show S ⊆ outN D i from filter_subset _ _)
  simp only [selectorCost, Nat.cast_ofNat] at low ⊢
  change 2 * z + 3 * (∑ j ∈ S, x j) ≤ _ + 6 * ∑ j ∈ R, x j
  linarith only [le, low, small, nn i, nn u, decomp]

/-- For one pivot the unspent nonedges pay for the extra same-fiber
successors. All scalar prices may depend on the pivot. -/
theorem row (hf : IsQFree D 3) (sep : Separated D f) (i : V)
    (x : V → ℝ) (nn : ∀ k, 0 ≤ x k) (z : ℝ)
    (self : z ≤ selectorCost 3 D x i)
    (other : z ≤ selectorCost 3 D x (f i))
    (sub : ∀ j ∈ internal D f i, z ≤ selectorCost 3 D x j) :
    6 * z + x i + (∑ j ∈ group f i, x j) + (∑ j ∈ internal D f i, x j) ≤
      2 * x (f i) + 6 * ((∑ j ∈ outN D i, x j) - ∑ j ∈ inN D i, x j) +
        (∑ j ∈ (inN D i).filter (fun j => f j = f i), x j) := by
  have lo := improve hf sep i x nn z self sub
  have pay := split_group sep i x nn
  have cost := partition hf sep i x
  have spare : 0 ≤ ∑ j ∈ leftOver D f i, x j := sum_nonneg fun _ _ => nn _
  simp only [selectorCost, Nat.cast_ofNat] at lo self other
  linarith only [lo, pay, cost, spare, self, other]

omit [DecidableEq V] in
private lemma transpose (G : V → V → ℝ) (sym : ∀ i j, G i j = G j i)
    (D : V → V → Prop) [DecidableRel D] :
    ∑ i, ∑ j ∈ outN D i, G i j = ∑ i, ∑ j ∈ inN D i, G i j := by
  simp only [sum_outN_eq, sum_inN_eq]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym]

private lemma internal_transpose (G : V → V → ℝ) (sym : ∀ i j, G i j = G j i)
    (D : V → V → Prop) [DecidableRel D] (f : V → V) :
    ∑ i, ∑ j ∈ internal D f i, G i j =
      ∑ i, ∑ j ∈ (inN D i).filter (fun j => f j = f i), G i j := by
  simp only [internal, outN, inN, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [sym j i, eq_comm (a := f i) (b := f j)]

/-- Reusing a row arbitrarily many times is allowed. Each pivot may use
itself, the selected row and successors that chose the same row. -/
theorem test (hf : IsQFree D 3) (sep : Separated D f) :
    SelectorTest 3 D (fun i j => i = j ∨ f i = j ∨ (D i j ∧ f j = f i)) := by
  intro m v nn z low
  let G := fun i j => ∑ t, v i t * v j t
  have sym (i j) : G i j = G j i := sum_congr rfl fun _ _ => mul_comm _ _
  have each (i) := row hf sep i (G i) (nn i) (z i) (low i i (Or.inl rfl))
    (low i (f i) (Or.inr (Or.inl rfl))) (fun j hj => low i j
      (Or.inr (Or.inr ⟨mem_outN.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩)))
  have h := sum_le_sum (s := univ) fun i _ => each i
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h
  rw [transpose G sym D, internal_transpose G sym D f] at h
  linarith only [h, collision f v G (fun _ _ => rfl)]

theorem exists_local (hf : IsQFree D 3) (sep : Separated D f)
    (adj : ∀ i, i = f i ∨ D i (f i)) :
    ∃ B, SelectorBound 3 D B ∧ SelectorLocal D B := by
  obtain ⟨B, bound, sub⟩ := (test hf sep).exists_bound fun _ => Or.inl rfl
  refine ⟨B, bound, fun i j ne => ?_⟩
  rcases sub i j ne with eq | eq | ⟨e, _⟩
  · exact Or.inl eq
  · exact eq ▸ adj i
  exact Or.inr e

end SelectorFiber

/-- Sinks in the induced outgoing neighborhoods give a common local
certificate on all vector tests. Vertices without exits are allowed. -/
theorem selector_of_local_sinks {V : Type*} [Fintype V] {D : V → V → Prop}
    [DecidableRel D] (hf : IsQFree D 3)
    (sinks : ∀ i, (outN D i).Nonempty → ∃ j ∈ outN D i, ∀ k ∈ outN D i, ¬ D j k) :
    ∃ B, SelectorBound 3 D B ∧ SelectorLocal D B := by
  classical
  have choice (i) : ∃ j, (i = j ∨ D i j) ∧ ∀ k, D j k → i ≠ k ∧ ¬ D i k ∧ ¬ D k i := by
    by_cases ne : (outN D i).Nonempty
    · obtain ⟨j, e, sink⟩ := sinks i ne
      have a := mem_outN.mp e
      exact ⟨j, Or.inr a, fun k h => ⟨fun eq =>
        isQFree_asym (by decide : 2 ≤ 3) hf a (eq.symm ▸ h),
        fun g => sink k (mem_outN.mpr g) h, isQFree_no_tri le_rfl hf a h⟩⟩
    exact ⟨i, Or.inl rfl, fun k h => False.elim (ne ⟨k, mem_outN.mpr h⟩)⟩
  choose f adj sep using choice
  exact SelectorFiber.exists_local hf sep adj

end
end LeanCH.DirectCapstone
