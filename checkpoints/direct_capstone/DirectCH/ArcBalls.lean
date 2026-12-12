import checkpoints.direct_capstone.DirectCH.SeymourReach

/-! # Counting the joint successors of both endpoints of an arc

For i → j, start at j and all common successors of i and j. Even after
q − 2 steps, none of the parents of either endpoint can be reached.
Summing over the arcs cancels the common successors against common
parents. Both sums count the transitive triples, with different roots.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.ArcBalls
open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]

def arcSum (f : V → V → ℕ) : ℕ := ∑ i, ∑ j ∈ outN D i, f i j

def size : ℕ := ∑ i, (outN D i).card

def common (i j : V) : Finset V := outN D i ∩ outN D j

def seed (i j : V) : Finset V := insert j (common D i j)

def growth (k : ℕ) (i j : V) : Finset V :=
  (seed D i j).biUnion (outBall D k) \ seed D i j

def expansion (k : ℕ) : ℕ := arcSum D fun i j => (growth D k i j).card

def shortfall (r : ℕ) : ℕ := ∑ i, (r - (inN D i).card)

omit [DecidableEq V] in
lemma arcSum_add (f g : V → V → ℕ) :
    arcSum D (fun i j => f i j + g i j) = arcSum D f + arcSum D g := by
  simp only [arcSum, sum_add_distrib]

omit [DecidableEq V] in
lemma arcSum_const (n : ℕ) : arcSum D (fun _ _ => n) = size D * n := by
  simp only [arcSum, size, sum_const, smul_eq_mul, sum_mul]

omit [DecidableEq V] in
lemma arcSum_mono {f g : V → V → ℕ} (h : ∀ i j, D i j → f i j ≤ g i j) :
    arcSum D f ≤ arcSum D g :=
  sum_le_sum fun i _ => sum_le_sum fun j e => h i j (mem_outN.mp e)

omit [DecidableEq V] in
lemma arcSum_last (f : V → ℕ) :
    arcSum D (fun _ j => f j) = ∑ j, (inN D j).card * f j := by
  unfold arcSum outN
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

omit [DecidableEq V] in
lemma count_in : ∑ j, (inN D j).card = size D := by
  simpa only [arcSum_const, mul_one] using (arcSum_last D fun _ => 1).symm

omit [DecidableEq V] in
lemma size_ge {r : ℕ} (ho : ∀ i, r ≤ (outN D i).card) :
    Fintype.card V * r ≤ size D := by
  simpa only [size, sum_const, smul_eq_mul, card_univ] using
    (sum_le_sum (s := univ) fun i _ => ho i)

/-- A transitive triple is counted once at its bottom arc and once at its top arc. -/
lemma transitive_triples :
    arcSum D (fun i j => (inN D i ∩ inN D j).card) =
      arcSum D (fun i j => (common D i j).card) := by
  have lin (i j : V) : (inN D i ∩ inN D j).card =
      ∑ k ∈ inN D i, if D k j then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg card (by ext k; simp [mem_inN])
  have lout (i j : V) : (common D i j).card =
      ∑ k ∈ outN D j, if D i k then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg card (by ext k; simp [common, mem_outN, and_comm])
  unfold arcSum
  simp_rw [lin, lout]
  calc
    _ = ∑ i, ∑ k ∈ inN D i, ∑ j ∈ outN D i, if D k j then 1 else 0 :=
      sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      unfold inN outN
      simp_rw [sum_filter]
      rw [sum_comm]

private lemma square_bound (b r : ℕ) :
    (2 * r + 1) * b + 2 * (r - b) ≤ b * b + r * (r + 1) := by
  rcases lt_trichotomy r b with h | h | h
  · rw [Nat.sub_eq_zero_of_le h.le]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    nlinarith
  · subst b
    rw [Nat.sub_self]
    nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [show b.succ + d - b = d + 1 by omega]
  nlinarith

omit [DecidableEq V] in
lemma end_count {r : ℕ} (ho : ∀ i, r ≤ (outN D i).card) :
    2 * r * size D + 2 * shortfall D r ≤
      arcSum D (fun i _ => (inN D i).card) + arcSum D (fun _ j => (inN D j).card) := by
  have a : r * size D ≤ arcSum D (fun i _ => (inN D i).card) := by
    unfold arcSum
    conv_lhs => rw [← count_in D, mul_sum]
    simp only [sum_const, smul_eq_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (ho i)
  have b := sum_le_sum (s := univ) fun i _ => square_bound (inN D i).card r
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, count_in, sum_const,
    smul_eq_mul, card_univ] at b
  rw [arcSum_last D (fun j => (inN D j).card)]
  unfold shortfall
  nlinarith only [a, b, Nat.mul_le_mul_right (r + 1) (size_ge D ho)]

variable {D}

lemma disjoint_parents {k : ℕ} (free : IsQFree D (k + 2)) {i j} (ij : D i j) :
    Disjoint (seed D i j ∪ growth D k i j) (inN D i ∪ inN D j) := by
  classical
  apply disjoint_left.mpr
  intro y hy hp
  obtain ⟨x, hx, d, hd, w⟩ : ∃ x ∈ seed D i j, ∃ d ≤ k, hasWalk D d x y := by
    rcases mem_union.mp hy with hs | hg
    · exact ⟨y, hs, 0, Nat.zero_le _, rfl⟩
    obtain ⟨x, hs, hh⟩ := mem_biUnion.mp (mem_sdiff.mp hg).1
    obtain ⟨_, d, _, le, w⟩ := mem_filter.mp (show y ∈ outBall D k x from hh)
    exact ⟨x, hs, d, le, w⟩
  have impossible (a) (ya : D y a) (ax : x = a ∨ D a x) : False := by
    rcases ax with rfl | edge
    · exact free (d + 1) (by omega) (by omega) y ⟨x, ya, w⟩
    exact free (d + 2) (by omega) (by omega) y ⟨a, ya, x, edge, w⟩
  rcases mem_union.mp hp with yi | yj
  · apply impossible i (mem_inN.mp yi)
    rcases mem_insert.mp hx with rfl | h
    · exact .inr ij
    exact .inr (mem_outN.mp (mem_inter.mp h).1)
  apply impossible j (mem_inN.mp yj)
  exact (mem_insert.mp hx).imp_right fun h => mem_outN.mp (mem_inter.mp h).2

lemma count_arc {k : ℕ} (free : IsQFree D (k + 2)) (i j) (ij : D i j) :
    1 + (common D i j).card + (growth D k i j).card +
      ((inN D i).card + (inN D j).card) ≤ Fintype.card V + (inN D i ∩ inN D j).card := by
  have apart : Disjoint (seed D i j) (growth D k i j) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have miss : j ∉ common D i j :=
    fun h => isQFree_irrefl (by omega) free j (mem_outN.mp (mem_inter.mp h).2)
  have h := card_le_univ ((seed D i j ∪ growth D k i j) ∪ (inN D i ∪ inN D j))
  rw [card_union_of_disjoint (disjoint_parents free ij), card_union_of_disjoint apart,
    seed, card_insert_of_notMem miss] at h
  have := card_union_add_card_inter (inN D i) (inN D j)
  omega

/-- The cost of both endpoint degrees survives cancellation of all
transitive triples. Each unit of indegree shortfall costs two more. -/
theorem count {k r : ℕ} (free : IsQFree D (k + 2)) (ho : ∀ i, r ≤ (outN D i).card) :
    (2 * r + 1) * size D + expansion D k + 2 * shortfall D r ≤ Fintype.card V * size D := by
  have h := arcSum_mono D (count_arc free)
  simp only [arcSum_add, arcSum_const, transitive_triples, mul_one] at h
  unfold expansion
  nlinarith only [h, end_count D ho]

end
end LeanCH.DirectCapstone.ArcBalls
