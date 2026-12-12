import checkpoints.direct_capstone.DirectCH.ContactSaddle

/-! # Labels avoiding a large family of parents

If a family of more than d labels misses every forward window
of J, then J fits in a closed window of length d, with one
exception consisting of two separated labels.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {d : ℕ} {P J : Finset (Label d)} {a b : Label d}

private lemma band_cap (lo : d < offset a b) (hi : offset a b ≤ 2 * d)
    (ok : ∀ i ∈ P, ¬step a i ∧ ¬step b i) : P.card ≤ d + 1 := by
  let f (i : Label d) := if offset a i = 0 then 0 else
    if offset a i ≤ offset a b then offset a i - d else offset a i - 2 * d
  have allowed (i) (h : i ∈ P) : offset a i = 0 ∨
      (d < offset a i ∧ offset a i ≤ offset a b) ∨
      (offset a b + d < offset a i ∧ offset a i ≤ 3 * d) := by
    obtain ⟨ha, hb⟩ := ok i h
    rw [offset_step a, offset_zero.mpr (rfl : a = a)] at ha
    rw [offset_step a] at hb
    have := offset_lt a i
    omega
  rw [← card_range (d + 1)]
  refine card_le_card_of_injOn f (fun i hiP => ?_) ?_
  · have := allowed i hiP
    apply mem_range.mpr
    unfold f
    split_ifs <;> omega
  intro i hiP j hjP eq
  have il := allowed i hiP
  have jl := allowed j hjP
  have same : offset a i = offset a j := by
    unfold f at eq
    split_ifs at eq <;> omega
  exact sub_left_inj.mp (Fin.ext same)

private lemma band_separated (hd : 0 < d) (many : d < P.card)
    (avoid : ∀ j ∈ J, ∀ i ∈ P, ¬step j i) (ha : a ∈ J) (hb : b ∈ J)
    (lo : d < offset a b) (hi : offset a b ≤ 2 * d) :
    J = {a, b} ∧ a ∈ P := by
  have full (i) (ua : ¬step a i) (ub : ¬step b i) : i ∈ P := by
    by_contra miss
    have cap := band_cap (P := insert i P) lo hi (by
      intro j hj
      rcases mem_insert.mp hj with rfl | mem
      · exact ⟨ua, ub⟩
      exact ⟨avoid a ha j mem, avoid b hb j mem⟩)
    rw [card_insert_of_notMem miss] at cap
    omega
  have aa := offset_zero.mpr (rfl : a = a)
  have here : a ∈ P := full a (by rw [offset_step a, aa]; omega)
    (by rw [offset_step a, aa]; omega)
  have there : b ∈ P := full b (by rw [offset_step a, aa]; omega)
    (by rw [offset_step a]; omega)
  refine ⟨?_, here⟩
  ext j
  rw [mem_insert, mem_singleton]
  refine ⟨fun hj => ?_, fun h => h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)⟩
  have left := avoid j hj a here
  have right := avoid j hj b there
  rw [offset_step a, aa] at left
  rw [offset_step a] at right
  by_contra! bad
  have nz : offset a j ≠ 0 := fun e => bad.1 (offset_zero.mp e)
  have diff : offset a j ≠ offset a b := fun e => bad.2 (sub_left_inj.mp (Fin.ext e))
  let i : Label d := a + ⟨offset a j + d, by omega⟩
  have oi : offset a i = offset a j + d := by
    unfold offset i
    rw [add_sub_cancel_left]
    rfl
  have hit := full i (by rw [offset_step a, oi, aa]; omega) (by rw [offset_step a, oi]; omega)
  exact avoid j hj i hit (by rw [offset_step a, oi]; omega)

/-- Avoidance of more than d labels forces a single band or two separated points. -/
theorem band_of_many (hd : 0 < d) (ne : J.Nonempty) (many : d < P.card)
    (avoid : ∀ j ∈ J, ∀ i ∈ P, ¬step j i) :
    (∃ a : Label d, (∀ j ∈ J, offset a j ≤ d) ∧ (∃ j ∈ J, offset a j = d)) ∨
      ∃ a b : Label d, J = {a, b} ∧ d < offset a b ∧ offset a b ≤ 2 * d ∧ a ∈ P := by
  by_cases sep : ∃ a ∈ J, ∃ b ∈ J, d < offset a b ∧ offset a b ≤ 2 * d
  · obtain ⟨a, ha, b, hb, lo, hi⟩ := sep
    obtain ⟨eq, here⟩ := band_separated hd many avoid ha hb lo hi
    exact .inr ⟨a, b, eq, lo, hi, here⟩
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨b, hb, top⟩ := exists_max_image J (offset i) ne
  have lim := avoid b hb i hi
  rw [offset_step i, offset_zero.mpr (rfl : i = i)] at lim
  let a : Label d := b - ⟨d, by omega⟩
  have endpt : offset a b = d := by simp [offset, a]
  refine .inl ⟨a, fun j hj => ?_, b, hb, endpt⟩
  have high := top j hj
  have gap : offset j b ≤ d := by
    by_contra! h
    exact sep ⟨j, hj, b, hb, h, by rw [offset_shift i, ite_eq_left high]; omega⟩
  have bound := offset_lt a j
  rw [offset_shift a, endpt] at gap
  split at gap <;> omega

/-- The first and last labels exclude the next two forward windows. -/
theorem band_parents (avoid : ∀ j ∈ J, ∀ i ∈ P, ¬step j i)
    (last : ∃ j ∈ J, offset a j = d) (first : a ∈ J) :
    ∀ i ∈ P, i = a ∨ step i a := by
  obtain ⟨j, hj, eq⟩ := last
  intro i hi
  have one := avoid a first i hi
  have two := avoid j hj i hi
  have aa := offset_zero.mpr (rfl : a = a)
  rw [offset_step a, aa] at one
  rw [offset_step a, eq] at two
  rw [← offset_zero, offset_step a, aa]
  omega

/-- The next label can replace the first if it is itself excluded. -/
theorem band_parents_short (hd : 0 < d) (avoid : ∀ j ∈ J, ∀ i ∈ P, ¬step j i)
    (last : ∃ j ∈ J, offset a j = d)
    (first : ∀ j, offset a j = 1 → j ∈ J ∧ j ∉ P) :
    ∀ i ∈ P, i = a ∨ step i a := by
  obtain ⟨j, hj, eq⟩ := last
  let b : Label d := a + ⟨1, by omega⟩
  have off : offset a b = 1 := by simp [offset, b]
  intro i hi
  have one := avoid b (first b off).1 i hi
  have two := avoid j hj i hi
  have no : offset a i ≠ 1 := fun e => (first i e).2 hi
  rw [offset_step a, off] at one
  rw [offset_step a, eq] at two
  rw [← offset_zero, offset_step a, offset_zero.mpr (rfl : a = a)]
  omega

end
end LeanCH.DirectCapstone.Contact
