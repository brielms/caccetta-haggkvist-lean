import checkpoints.direct_capstone.DirectCH.LoadGroups

/-! # A simultaneous induction for overlapping choices in a terminal class -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {w m : V → ℝ} {S : Finset V}
    {c p : V → I} {e T : V → Finset V}

/-- The source groups use p. The target classes use c. Choices for the
same target class can intersect arbitrarily and depend on the source. -/
structure Layout (D : V → V → Prop) (S : Finset V) (c p : V → I)
    (e T : V → Finset V) : Prop extends Safe D S p e where
  diff : ∀ i ∈ S, p i ≠ c i
  outer : ∀ i ∈ S, ∀ j ∈ e i, c j ≠ c i
  pick : ∀ i ∈ S, (T i).Nonempty
  fit : ∀ i ∈ S, T i ⊆ group S c (p i)
  step : ∀ i ∈ S, ∀ j ∈ T i, D i j
  stop : ∀ i ∈ S, ∀ j ∈ T i, ∀ k ∈ S, D j k → k ∈ T i ∨ k ∈ e i

def price (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (S : Finset V) (c : V → I) (a : I) :=
  min (mass w S c a) (Real.sqrt (Q D w (group S c a)))

theorem gap_pos (wp : ∀ i, 0 < w i) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (i : V) : 0 ≤ gap D w S i := by
  have nn (j) := (wp j).le
  exact add_nonneg (nn i) (mul_nonneg (by norm_num)
    (sum_nonneg fun j _ => by split <;> simp [nn]))

theorem Q_mono (wp : ∀ i, 0 < w i) {U : Finset V} (sub : U ⊆ S) :
    Q D w U ≤ Q D w S := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun i => w i * gap D w S i) (fun i _ _ => mul_nonneg (wp i).le (gap_pos wp D S i)))
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (wp i).le
  unfold gap
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by split <;> simp [(wp j).le])

omit [Fintype I] in
private theorem Layout.local_price (l : Layout D S c p e T) (wp : ∀ i, 0 < w i)
    (rows : Local D w S m) (i : V) (hi : i ∈ S)
    (avg : Average D w (T i)) (sq : Square D w (T i)) :
    m i ≤ price D w S c (p i) + charge w e i := by
  have lo : ∀ j ∈ T i, m i - charge w e i ≤ score D w (T i) j := by
    intro j hj
    have top := rows i hi j (mem_filter.mp (l.fit i hi hj)).1 (Or.inr (l.step i hi j hj))
    have aux : (∑ k ∈ S, if D j k then w k else 0) ≤
        (∑ k ∈ T i, if D j k then w k else 0) + ∑ k ∈ e i, w k := by
      rw [← sum_filter, ← sum_filter]
      have sub : S.filter (D j) ⊆ (T i).filter (D j) ∪ e i := by
        intro k hk
        obtain ⟨hs, a⟩ := mem_filter.mp hk
        exact mem_union.mpr ((l.stop i hi j hj k hs a).imp_left (fun h => mem_filter.mpr ⟨h,a⟩))
      apply (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => (wp k).le)).trans
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun k _ => (wp k).le)
    unfold score at top ⊢
    unfold charge
    linarith only [top, aux]
  rw [← sub_le_iff_le_add]
  apply le_min
  · exact (avg.bound wp (l.pick i hi) lo).trans
      (sum_le_sum_of_subset_of_nonneg (l.fit i hi) (fun j _ _ => (wp j).le))
  rcases le_total (m i - charge w e i) 0 with neg|pos
  · exact neg.trans (Real.sqrt_nonneg _)
  exact Real.le_sqrt_of_sq_le ((sq _ pos lo).trans (Q_mono wp (l.fit i hi)))

private theorem Layout.cap (l : Layout D S c p e T) (wp : ∀ i, 0 < w i) :
    (∑ a, (price D w S c a) ^ 2) ≤ Q D w S - dot w S (charge w e) := by
  have per (a) : (price D w S c a) ^ 2 ≤ Q D w (group S c a) := by
    have nz : 0 ≤ Q D w (group S c a) := sum_nonneg fun i _ =>
      mul_nonneg (wp i).le (gap_pos wp _ _ _)
    have nn : 0 ≤ price D w S c a :=
      le_min (sum_nonneg fun j _ => (wp j).le) (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ nn (min_le_right _ _) 2).trans (Real.sq_sqrt nz).le
  apply (sum_le_sum fun a _ => per a).trans
  change (∑ a, Q D w (group S c a)) ≤ (∑ i ∈ S, w i * gap D w S i) - ∑ i ∈ S, w i * charge w e i
  rw [← group_total S c (fun i => w i * gap D w S i),
    ← group_total S c (fun i => w i * charge w e i), ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  unfold Q dot mass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨si, ci⟩ := mem_filter.mp hi
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (wp i).le
  have es : e i ⊆ S := fun k hk => (l.away i si k hk).1
  have eq : (∑ k ∈ e i, w k) = ∑ k ∈ S, if k ∈ e i then w k else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr es]
  rw [le_sub_iff_add_le, gap, gap, charge, eq, add_assoc, ← mul_add]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold group
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases y : j ∈ e i
  · have diff := l.outer i si j y
    have ne : j ≠ i := fun g => diff (congrArg c g)
    have none := l.avoid i si i si (.inl rfl) rfl j y
    simp [y,ne,none,(l.away i si j y).2.2,(show c j ≠ a by rwa [← ci])]
  simp only [y, ite_false, add_zero]
  split_ifs <;> first | exact le_rfl | exact (wp j).le

omit [Fintype I] in
private theorem Layout.room (l : Layout D S c p e T) (wp : ∀ i, 0 < w i) (a : I) :
    mass w S p a + price D w S c a ≤ ∑ i ∈ S, w i := by
  apply (add_le_add le_rfl (min_le_left _ _)).trans
  unfold mass
  have dis : Disjoint (group S p a) (group S c a) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact l.diff i (mem_filter.mp hi).1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun i _ _ => (wp i).le)

/-- Both estimates regenerate on the whole set. Only the average estimate is
needed for a source group. Both estimates are used on the chosen target sets. -/
theorem Layout.combine (l : Layout D S c p e T) (hf : IsQFree D 3) (wp : ∀ i, 0 < w i)
    (ne : S.Nonempty) (sources : ∀ a, Average D w (group S p a))
    (targets : ∀ i ∈ S, Average D w (T i) ∧ Square D w (T i)) :
    Average D w S ∧ Square D w S := by
  have all (u) (rows : Local D w S u) :=
    l.toSafe.accounts hf (fun i => (wp i).le) rows sources (h := price D w S c) le_rfl
      (fun i hi => l.local_price wp rows i hi (targets i hi).1 (targets i hi).2)
      (l.cap wp)
  refine ⟨fun m rows => (all m rows).average, ?_⟩
  intro t nt lo
  have s := all _ (local_const lo)
  rw [dot_const] at s
  exact s.square nt (sum_pos (fun i _ => wp i) ne) (dot_floor wp lo)
    (fun _ => sum_nonneg fun i _ => (wp i).le)
    (sum_nonneg fun i _ => mul_nonneg (wp i).le
      (mul_nonneg (by norm_num) (sum_nonneg fun j _ => (wp j).le))) (l.room wp)

end
end LeanCH.DirectCapstone.LoadCollision
