import checkpoints.direct_capstone.DirectCH.CrossParity

/-! # Finite first-band checks using seven possible targets per row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate.Twenty
open Finset

private abbrev V := Fin 20

private lemma credit (i k : V) (T : Finset V) (p : Prop) [Decidable p] (off : ¬ edge i k)
    (h : p → ∃ j ∈ T, edge j k) :
    (if p then units k else 0) ≤ if k ∈ reach i T then units k else 0 := by
  split
  · next hp => rw [ite_eq_left (show k ∈ reach i T from mem_filter.mpr ⟨mem_univ _, off, h hp⟩)]
  exact Nat.zero_le _

private lemma bits0 : ∀ a b c d e f : Bool,
    units 0 + 2 * ((if a then units 3 else 0) +
        ((if b then units 5 else 0) +
        ((if c then units 7 else 0) +
        ((if d then units 9 else 0) +
        ((if e then units 16 else 0) +
        ((if f then units 18 else 0))))))) <
      3 * ((if a || b || e || f then units 1 else 0) +
        ((if a then units 6 else 0) +
        ((if a || b then units 8 else 0) +
        ((if a || b || c then units 10 else 0) +
        ((if a || b || c || d || e then units 12 else 0) +
        ((if b || c || d || e || f then units 14 else 0) +
        ((if a || e then units 19 else 0)))))))) ∨ (a || b || c || d || e || f) = false := by
  decide +kernel

private lemma pivot0 (T : Finset V) (ht : T ⊆ outN edge 0) (ne : T.Nonempty) :
    units 0 + 2 * (∑ j ∈ T, units j) < 3 * ∑ k ∈ reach 0 T, units k := by
  have src : T ⊆ ({3, 5, 7, 9, 16, 18} : Finset V) :=
    ht.trans (by decide +kernel : outN edge 0 ⊆ _)
  have test := bits0
    (decide (3 ∈ T))
    (decide (5 ∈ T))
    (decide (7 ∈ T))
    (decide (9 ∈ T))
    (decide (16 ∈ T))
    (decide (18 ∈ T))
  have good := test.resolve_right (by
    obtain ⟨u, hu⟩ := ne
    have m := src hu
    simp only [mem_insert, mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hu])
  conv_lhs => rw [← inter_eq_right.mpr src, ← filter_mem_eq_inter, sum_filter]
  rw [sum_insert (show (3 : V) ∉ {5, 7, 9, 16, 18} by decide),
      sum_insert (show (5 : V) ∉ {7, 9, 16, 18} by decide),
      sum_insert (show (7 : V) ∉ {9, 16, 18} by decide),
      sum_insert (show (9 : V) ∉ {16, 18} by decide),
      sum_insert (show (16 : V) ∉ {18} by decide), sum_singleton]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at good
  apply lt_of_lt_of_le good
  apply Nat.mul_le_mul_left
  let Y : Finset V := {1, 6, 8, 10, 12, 14, 19}
  have bound : (∑ j ∈ Y, if j ∈ reach 0 T then units j else 0) ≤ ∑ k ∈ reach 0 T, units k := by
    rw [← sum_filter, filter_mem_eq_inter]
    exact sum_le_sum_of_subset inter_subset_right
  apply le_trans _ bound
  unfold Y
  rw [sum_insert (show (1 : V) ∉ {6, 8, 10, 12, 14, 19} by decide),
      sum_insert (show (6 : V) ∉ {8, 10, 12, 14, 19} by decide),
      sum_insert (show (8 : V) ∉ {10, 12, 14, 19} by decide),
      sum_insert (show (10 : V) ∉ {12, 14, 19} by decide),
      sum_insert (show (12 : V) ∉ {14, 19} by decide),
      sum_insert (show (14 : V) ∉ {19} by decide), sum_singleton]
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_)))))
  · apply credit 0 1 T _ (by decide)
    intro e
    rcases e with e | e | e | e
    · exact ⟨3, e, by decide⟩
    · exact ⟨5, e, by decide⟩
    · exact ⟨16, e, by decide⟩
    · exact ⟨18, e, by decide⟩
  · apply credit 0 6 T _ (by decide)
    intro e
    · exact ⟨3, e, by decide⟩
  · apply credit 0 8 T _ (by decide)
    intro e
    rcases e with e | e
    · exact ⟨3, e, by decide⟩
    · exact ⟨5, e, by decide⟩
  · apply credit 0 10 T _ (by decide)
    intro e
    rcases e with e | e | e
    · exact ⟨3, e, by decide⟩
    · exact ⟨5, e, by decide⟩
    · exact ⟨7, e, by decide⟩
  · apply credit 0 12 T _ (by decide)
    intro e
    rcases e with e | e | e | e | e
    · exact ⟨3, e, by decide⟩
    · exact ⟨5, e, by decide⟩
    · exact ⟨7, e, by decide⟩
    · exact ⟨9, e, by decide⟩
    · exact ⟨16, e, by decide⟩
  · apply credit 0 14 T _ (by decide)
    intro e
    rcases e with e | e | e | e | e
    · exact ⟨5, e, by decide⟩
    · exact ⟨7, e, by decide⟩
    · exact ⟨9, e, by decide⟩
    · exact ⟨16, e, by decide⟩
    · exact ⟨18, e, by decide⟩
  · apply credit 0 19 T _ (by decide)
    intro e
    rcases e with e | e
    · exact ⟨3, e, by decide⟩
    · exact ⟨16, e, by decide⟩

private lemma bits1 : ∀ a b c d e f : Bool,
    units 1 + 2 * ((if a then units 4 else 0) +
        ((if b then units 6 else 0) +
        ((if c then units 8 else 0) +
        ((if d then units 10 else 0) +
        ((if e then units 17 else 0) +
        ((if f then units 19 else 0))))))) <
      3 * ((if a || b || e || f then units 2 else 0) +
        ((if a then units 7 else 0) +
        ((if a || b then units 9 else 0) +
        ((if a || b || c then units 11 else 0) +
        ((if a || b || c || d || e then units 13 else 0) +
        ((if b || c || d || e || f then units 15 else 0) +
        ((if a || e then units 0 else 0)))))))) ∨ (a || b || c || d || e || f) = false := by
  decide +kernel

private lemma pivot1 (T : Finset V) (ht : T ⊆ outN edge 1) (ne : T.Nonempty) :
    units 1 + 2 * (∑ j ∈ T, units j) < 3 * ∑ k ∈ reach 1 T, units k := by
  have src : T ⊆ ({4, 6, 8, 10, 17, 19} : Finset V) :=
    ht.trans (by decide +kernel : outN edge 1 ⊆ _)
  have test := bits1
    (decide (4 ∈ T))
    (decide (6 ∈ T))
    (decide (8 ∈ T))
    (decide (10 ∈ T))
    (decide (17 ∈ T))
    (decide (19 ∈ T))
  have good := test.resolve_right (by
    obtain ⟨u, hu⟩ := ne
    have m := src hu
    simp only [mem_insert, mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hu])
  conv_lhs => rw [← inter_eq_right.mpr src, ← filter_mem_eq_inter, sum_filter]
  rw [sum_insert (show (4 : V) ∉ {6, 8, 10, 17, 19} by decide),
      sum_insert (show (6 : V) ∉ {8, 10, 17, 19} by decide),
      sum_insert (show (8 : V) ∉ {10, 17, 19} by decide),
      sum_insert (show (10 : V) ∉ {17, 19} by decide),
      sum_insert (show (17 : V) ∉ {19} by decide), sum_singleton]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at good
  apply lt_of_lt_of_le good
  apply Nat.mul_le_mul_left
  let Y : Finset V := {2, 7, 9, 11, 13, 15, 0}
  have bound : (∑ j ∈ Y, if j ∈ reach 1 T then units j else 0) ≤ ∑ k ∈ reach 1 T, units k := by
    rw [← sum_filter, filter_mem_eq_inter]
    exact sum_le_sum_of_subset inter_subset_right
  apply le_trans _ bound
  unfold Y
  rw [sum_insert (show (2 : V) ∉ {7, 9, 11, 13, 15, 0} by decide),
      sum_insert (show (7 : V) ∉ {9, 11, 13, 15, 0} by decide),
      sum_insert (show (9 : V) ∉ {11, 13, 15, 0} by decide),
      sum_insert (show (11 : V) ∉ {13, 15, 0} by decide),
      sum_insert (show (13 : V) ∉ {15, 0} by decide),
      sum_insert (show (15 : V) ∉ {0} by decide), sum_singleton]
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_)))))
  · apply credit 1 2 T _ (by decide)
    intro e
    rcases e with e | e | e | e
    · exact ⟨4, e, by decide⟩
    · exact ⟨6, e, by decide⟩
    · exact ⟨17, e, by decide⟩
    · exact ⟨19, e, by decide⟩
  · apply credit 1 7 T _ (by decide)
    intro e
    · exact ⟨4, e, by decide⟩
  · apply credit 1 9 T _ (by decide)
    intro e
    rcases e with e | e
    · exact ⟨4, e, by decide⟩
    · exact ⟨6, e, by decide⟩
  · apply credit 1 11 T _ (by decide)
    intro e
    rcases e with e | e | e
    · exact ⟨4, e, by decide⟩
    · exact ⟨6, e, by decide⟩
    · exact ⟨8, e, by decide⟩
  · apply credit 1 13 T _ (by decide)
    intro e
    rcases e with e | e | e | e | e
    · exact ⟨4, e, by decide⟩
    · exact ⟨6, e, by decide⟩
    · exact ⟨8, e, by decide⟩
    · exact ⟨10, e, by decide⟩
    · exact ⟨17, e, by decide⟩
  · apply credit 1 15 T _ (by decide)
    intro e
    rcases e with e | e | e | e | e
    · exact ⟨6, e, by decide⟩
    · exact ⟨8, e, by decide⟩
    · exact ⟨10, e, by decide⟩
    · exact ⟨17, e, by decide⟩
    · exact ⟨19, e, by decide⟩
  · apply credit 1 0 T _ (by decide)
    intro e
    rcases e with e | e
    · exact ⟨4, e, by decide⟩
    · exact ⟨17, e, by decide⟩

private lemma base_cuts : ∀ i ∈ ({0, 1} : Finset V), ∀ T ∈ (outN edge i).powerset,
    T.Nonempty → units i + 2 * (∑ j ∈ T, units j) < 3 * ∑ k ∈ reach i T, units k := by
  intro i hi T ht ne
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact pivot0 T (mem_powerset.mp ht) ne
  exact pivot1 T (mem_powerset.mp ht) ne

theorem cuts : ∀ i, ∀ T ∈ (outN edge i).powerset, T.Nonempty →
    units i + 2 * (∑ j ∈ T, units j) < 3 * ∑ k ∈ reach i T, units k := by
  intro i T ht ne
  have sub : T.map (move i).toEmbedding ⊆ outN edge (move i i) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hk
    exact mem_outN.mpr ((arc i _ _).mpr (mem_outN.mp (mem_powerset.mp ht hj)))
  have h := base_cuts _ (rep i) _ (mem_powerset.mpr sub) ne.map
  rw [reach_eq, sum_map, sum_map] at h
  simpa only [Equiv.coe_toEmbedding, same] using h

end LeanCH.DirectCapstone.SquareRate.Twenty
