import checkpoints.direct_capstone.DirectCH.SliceNonedgeSPN

/-! # Vector prices with the shift parallel to the total

Completing the square at the shift coefficient gives a useful dichotomy.
A strict failure needs both a large squared norm of the total and a small
residual at every row. In particular no sink is possible. At a source,
changing just the source vector can move the coefficient to the upper
endpoint while preserving all residuals.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
open scoped Classical

noncomputable section

/-- The vector inequality with nonnegative Gram entries required only on
nonedges and with the shift on the indicated interval of the total line. -/
def AlignedVector {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : V → ι → ℝ) (l : ℝ), l ^ 2 + 1 ≤ (q : ℝ) * l →
    (∀ u z : V, u ≠ z → ¬ D u z → ¬ D z u → 0 ≤ ∑ k : ι, v u k * v z k) →
      0 ≤ vectorNormUsqShift q D v (fun k => l * ∑ i, v i k)

namespace AlignedVector

variable {V ι : Type*} [Fintype V] [Fintype ι] {q : ℕ} {l : ℝ}
  {D : V → V → Prop} [DecidableRel D] {v : V → ι → ℝ}

/-- Expand the shift terms and collect the two squared norms separately. -/
theorem expand (q : ℕ) (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (l : ℝ) :
    vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) =
      (∑ i : V, ∑ k : ι, (l * (∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2) -
      l ^ 2 * (∑ k : ι, (∑ i, v i k) ^ 2) + (∑ k : ι, (∑ i, v i k) ^ 2) -
      ∑ i : V, ∑ k : ι, v i k ^ 2 := by
  unfold vectorNormUsqShift normUsqShift
  simp only [sum_sub_distrib, sum_add_distrib, mul_pow]
  rw [← mul_sum, sum_comm, sum_comm (f := fun k i => v i k ^ 2)]

/-- The negative rank-one part is the squared norm of the total multiplied
by the same coefficient as the positive sum of squared vertex norms. -/
theorem identity [DecidableEq V] (hf : IsQFree D 2) (v : V → ι → ℝ) (l : ℝ) :
    vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) =
      (∑ i : V, ∑ k : ι, (l * ((∑ x, v x k) - v i k) -
        (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2) +
      l * (q : ℝ) * (∑ i : V, ∑ j : V,
        if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then ∑ k : ι, v i k * v j k else 0) +
      ((q : ℝ) * l - l ^ 2 - 1) *
        ((∑ i : V, ∑ k : ι, v i k ^ 2) - ∑ k : ι, (∑ i, v i k) ^ 2) := by
  have diff (i : V) (k : ι) :
      (l * (∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 -
      (l * ((∑ x, v x k) - v i k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 =
      ((∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 -
      ((∑ x, v x k) - l * v i k - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 +
      2 * l * (l - 1) * (v i k * ∑ x, v x k) := by ring
  have h := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun k _ => diff i k
  have total : (∑ i : V, ∑ k : ι, v i k * ∑ x, v x k) = ∑ k : ι, (∑ i, v i k) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [← sum_mul, sq]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  rw [total] at h
  have slice := vectorNormUsq_parametric_identity q D hf l v
  unfold vectorNormUsq at slice
  rw [expand]
  linear_combination h + slice

private theorem lpos (h : l ^ 2 + 1 ≤ (q : ℝ) * l) : 0 < l := by
  by_contra! bad
  linarith [sq_nonneg l, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) bad]

/-- The endpoint cases and the large vertex-norm case need only orientation. -/
theorem nonneg_of_product (hf : IsQFree D 2)
    (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (hp : 0 ≤ ((q : ℝ) * l - l ^ 2 - 1) *
        ((∑ i : V, ∑ k : ι, v i k ^ 2) - ∑ k : ι, (∑ i, v i k) ^ 2)) :
    0 ≤ vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) := by
  rw [identity hf]
  refine add_nonneg (add_nonneg ?_ ?_) hp
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine mul_nonneg (mul_nonneg (lpos hl).le (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  split_ifs with h
  · exact hne i j h.1 h.2.1 h.2.2
  exact le_rfl

theorem endpoint (hf : IsQFree D 2) (hl : l ^ 2 + 1 = (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k) :
    0 ≤ vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) := by
  apply nonneg_of_product hf hl.le hne
  rw [show (q : ℝ) * l - l ^ 2 - 1 = 0 by linarith, zero_mul]

theorem trace_lt (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (bad : vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) < 0) :
    (∑ i : V, ∑ k : ι, v i k ^ 2) < ∑ k : ι, (∑ i, v i k) ^ 2 := by
  by_contra! ge
  exact bad.not_ge (nonneg_of_product hf hl hne
    (mul_nonneg (by linarith only [hl]) (sub_nonneg.mpr ge)))

theorem residual_lt (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (bad : vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) < 0) (i : V) :
    (∑ k : ι, (l * (∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2) <
      l ^ 2 * ∑ k : ι, (∑ i, v i k) ^ 2 := by
  have gap := trace_lt hf hl hne bad
  have one := single_le_sum
    (f := fun i => ∑ k : ι, (l * (∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  rw [expand] at bad
  linarith only [gap, one, bad]

theorem of_sink (hf : IsQFree D 2) (s : V) (hs : ∀ j, ¬ D s j) :
    AlignedVector q D := by
  intro ι inst v l hl hne
  by_contra! bad
  have h := residual_lt hf hl hne bad s
  have empty : outN D s = ∅ := by ext; simp [outN, hs]
  simp only [empty, sum_empty, mul_zero, sub_zero, mul_pow, ← mul_sum, lt_self_iff_false] at h

theorem slice [DecidableEq V] (hq : 2 ≤ q) (h : AlignedVector q D) :
    SliceNonedgeSPN q D := by
  intro ι inst v hne
  have test := h ι v 1 (by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith) hne
  simpa only [one_mul, vectorNormUsqShift_at_sum] using test

private theorem upper (hl : l ^ 2 + 1 ≤ (q : ℝ) * l) :
    ∃ L : ℝ, l ≤ L ∧ L ^ 2 + 1 = (q : ℝ) * L := by
  have disc : 0 ≤ (q : ℝ) ^ 2 - 4 := by
    nlinarith only [hl, sq_nonneg ((q : ℝ) - 2 * l)]
  let d := Real.sqrt ((q : ℝ) ^ 2 - 4)
  have hd : d ^ 2 = (q : ℝ) ^ 2 - 4 := Real.sq_sqrt disc
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  refine ⟨((q : ℝ) + d) / 2, ?_, ?_⟩
  · by_contra! bad
    have pos : 0 < 2 * l - (q : ℝ) - d := by linarith
    have pos' : 0 < 2 * l - (q : ℝ) + d := by linarith
    nlinarith only [hl, hd, mul_pos pos pos']
  · linear_combination hd / 4

private def move (s : V) (v : V → ι → ℝ) (e : ℝ) (i : V) (k : ι) :=
  v i k - if i = s then e * ∑ x, v x k else 0

omit [Fintype ι] in
private lemma total_move (s : V) (v : V → ι → ℝ) (e : ℝ) (k : ι) :
    (∑ i, move s v e i k) = (1 - e) * ∑ i, v i k := by
  simp [move, sum_sub_distrib, sub_mul]

private lemma cost_move (s : V) (v : V → ι → ℝ) (e : ℝ) :
    (∑ i : V, ∑ k : ι, (move s v e i k) ^ 2) =
      (∑ i : V, ∑ k : ι, v i k ^ 2) +
      e ^ 2 * (∑ k : ι, (∑ i, v i k) ^ 2) -
      2 * e * ∑ k : ι, (∑ i, v i k) * v s k := by
  have at_i (i : V) (k : ι) : (move s v e i k) ^ 2 =
      v i k ^ 2 + if i = s then e ^ 2 * (∑ x, v x k) ^ 2 -
        2 * e * ((∑ x, v x k) * v s k) else 0 := by
    by_cases eq : i = s
    · subst i
      simp only [move, ↓reduceIte]
      ring
    simp [move, eq]
  rw [sum_comm, sum_comm (f := fun i k => v i k ^ 2)]
  simp only [at_i, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_sub_distrib,
    ← mul_sum]
  ring

private lemma source_change (s : V) (hs : ∀ i, ¬ D i s) (v : V → ι → ℝ) (q : ℕ)
    (L e : ℝ) (he : L * (1 - e) = l) :
    vectorNormUsqShift q D (move s v e) (fun k => L * ∑ i, move s v e i k) =
      vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) -
      2 * e * ((∑ k : ι, (∑ i, v i k) ^ 2) - ∑ k : ι, (∑ i, v i k) * v s k) := by
  have row (i : V) (k : ι) :
      (∑ j ∈ outN D i, move s v e j k) = ∑ j ∈ outN D i, v j k := by
    refine sum_congr rfl fun j hj => ?_
    have ne : j ≠ s := fun eq => hs i (eq ▸ mem_outN.mp hj)
    simp [move, ne]
  rw [expand, expand, cost_move]
  simp only [row, total_move, ← mul_assoc, he, mul_pow, ← mul_sum]
  rw [mul_assoc (L ^ 2) ((1 - e) ^ 2), ← mul_assoc, ← mul_pow, he]
  ring

/-- With the shift taken to the upper endpoint, a source can absorb the
entire change in the total without changing any row residual. Therefore in
a strict failure some nonedge at that source must obstruct this operation. -/
theorem source_barrier (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (bad : vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) < 0)
    (s : V) (hs : ∀ i, ¬ D i s) {L : ℝ} (le : l ≤ L) (he : L ^ 2 + 1 = (q : ℝ) * L) :
    ∃ j : V, s ≠ j ∧ ¬ D s j ∧
      (∑ k : ι, v s k * v j k) < (1 - l / L) * ∑ k : ι, (∑ i, v i k) * v j k := by
  by_contra! block
  have Lpos := (lpos hl).trans_le le
  let e := 1 - l / L
  have pos : 0 ≤ e := sub_nonneg.mpr ((div_le_one Lpos).mpr le)
  have adjust : L * (1 - e) = l := by
    unfold e
    rw [sub_sub_cancel, mul_div_cancel₀ _ Lpos.ne']
  have one (j : V) (ne : s ≠ j) (miss : ¬ D s j) :
      0 ≤ ∑ k : ι, move s v e s k * move s v e j k := by
    simp only [move, ne.symm, ↓reduceIte, sub_zero, sub_mul, sum_sub_distrib,
      mul_assoc, ← mul_sum]
    exact sub_nonneg.mpr (block j ne miss)
  have ok (i j : V) (ne : i ≠ j) (no : ¬ D i j) (rev : ¬ D j i) :
      0 ≤ ∑ k : ι, move s v e i k * move s v e j k := by
    by_cases hi : i = s
    · subst i
      exact one _ ne no
    by_cases hj : j = s
    · subst j
      simp_rw [mul_comm (move s v e i _)]
      exact one _ ne.symm rev
    simpa [move, hi, hj] using hne i j ne no rev
  have h := endpoint hf he ok
  rw [source_change s hs v q L e adjust] at h
  have tr := trace_lt hf hl hne bad
  have less : (∑ k : ι, v s k ^ 2) < ∑ k : ι, (∑ i, v i k) ^ 2 :=
    lt_of_le_of_lt (single_le_sum (f := fun i => ∑ k : ι, v i k ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ s)) tr
  have dot : (∑ k : ι, (∑ i, v i k) * v s k) ≤ ∑ k : ι, (∑ i, v i k) ^ 2 := by
    have bound := sum_le_sum (s := univ) fun (k : ι) _ =>
      show 2 * ((∑ i, v i k) * v s k) ≤ (∑ i, v i k) ^ 2 + v s k ^ 2 from by
        nlinarith only [sq_nonneg ((∑ i, v i k) - v s k)]
    rw [← mul_sum, sum_add_distrib] at bound
    linarith only [less, bound]
  exact bad.not_ge (le_trans h (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr dot))))

/-- This covers arbitrary vector directions at the source. -/
theorem of_universal_source (hf : IsQFree D 2) (s : V)
    (hs : ∀ i, ¬ D i s) (all : ∀ j, s ≠ j → D s j) : AlignedVector q D := by
  intro ι inst v l hl hne
  by_contra! bad
  obtain ⟨L, le, eq⟩ := upper hl
  obtain ⟨j, ne, miss, _⟩ := source_barrier hf hl hne bad s hs le eq
  exact miss (all _ ne)

/-- Every row in a strict failure has a net positive projection onto the
total, even if some of its individual successors project negatively. -/
theorem row_projection_pos (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (bad : vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) < 0) (i : V) :
    0 < ∑ j ∈ outN D i, ∑ k : ι, (∑ x, v x k) * v j k := by
  have h := residual_lt hf hl hne bad i
  have bound (k : ι) :
      l ^ 2 * (∑ x, v x k) ^ 2 -
        (l * (∑ x, v x k) - (q : ℝ) * ∑ j ∈ outN D i, v j k) ^ 2 ≤
      2 * l * (q : ℝ) * ((∑ x, v x k) * ∑ j ∈ outN D i, v j k) := by
    nlinarith only [sq_nonneg ((q : ℝ) * ∑ j ∈ outN D i, v j k)]
  have b := sum_le_sum (s := univ) fun k _ => bound k
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at b
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr h) b)
    (mul_nonneg (mul_nonneg (by norm_num) (lpos hl).le) (Nat.cast_nonneg _))

/-- A source in a strict failure needs a nonneighbor with positive projection
onto the total. -/
theorem source_witness (hf : IsQFree D 2) (hl : l ^ 2 + 1 ≤ (q : ℝ) * l)
    (hne : ∀ i j : V, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ ∑ k : ι, v i k * v j k)
    (bad : vectorNormUsqShift q D v (fun k => l * ∑ i, v i k) < 0)
    (s : V) (hs : ∀ i, ¬ D i s) :
    ∃ j : V, s ≠ j ∧ ¬ D s j ∧ 0 < ∑ k : ι, (∑ i, v i k) * v j k := by
  obtain ⟨L, le, eq⟩ := upper hl
  obtain ⟨j, ne, miss, small⟩ := source_barrier hf hl hne bad s hs le eq
  refine ⟨j, ne, miss, pos_of_mul_pos_right ((hne s j ne miss (hs j)).trans_lt small) ?_⟩
  exact sub_nonneg.mpr ((div_le_one ((lpos hl).trans_le le)).mpr le)

end AlignedVector
end
end LeanCH.DirectCapstone
