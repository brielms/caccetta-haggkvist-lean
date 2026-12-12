import checkpoints.direct_capstone.DirectCH.ContactClosure

/-! # A shifted certificate for every positive weak law

If a positive weighting gives every vertex at least as much mass
on successors as on nonneighbors, the reverse cut law is a
certificate for the shifted bound. Each descent to a cell subtracts
the same amount from both sides. Equality holds exactly at the active
vertices.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

variable {d : ℕ} {c : V → Label d} {R : Finset V} {m : ℝ} {a : Label d} {x : V}

omit [Fintype V] [DecidableEq V] in
lemma outgoing_part (L : Level D w S c m) (A : Assigned D S c x a) :
    (∑ i ∈ children D S x, w i) =
      (∑ i ∈ children D (cell S c a) x, w i) + d * m := by
  rw [← L.offset_mass a 1 d (by omega)]
  simp only [children, cell, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases eq : c i = a
  · simp [eq, offset_zero.mpr (rfl : a = a)]
  have h := (A i hi eq).1
  rw [offset_step a, offset_zero.mpr (rfl : a = a)] at h
  simp only [eq, ↓reduceIte, zero_add]
  exact if_congr (by rw [h]; omega) rfl rfl

theorem Tree.cap (T : Tree D w S) (C : Coupled D p w) (Z : Zone D w R S) (x : V) (hx : x ∈ R) :
    w x + 3 * (∑ i ∈ children D S x, w i) ≤ ∑ i ∈ S, w i ∧
    (w x + 3 * (∑ i ∈ children D S x, w i) = ∑ i ∈ S, w i ↔ 0 < w x) := by
  induction T generalizing R with
  | one i =>
    have pos := Z.pos i (mem_singleton_self _)
    by_cases eq : x = i
    · subst x
      simp [children, sum_filter, no_self C.free, pos]
    have off : x ∉ ({i} : Finset V) := mt mem_singleton.mp eq
    obtain ⟨j, hj⟩ := Z.singleton rfl hx off
    obtain ⟨h, jx⟩ := mem_parents.mp hj
    rw [mem_singleton.mp h] at jx
    simp [children, sum_filter, asym C.free jx, Z.zero x hx off, pos.le, pos.ne]
  | @node d S c m L next ih =>
    obtain ⟨f, F⟩ := routes C Z L
    by_cases eligible : Eligible D R S x
    · have here : x ∈ part D R S f (f x) := mem_part.mpr ⟨hx, eligible, rfl⟩
      have h := ih (f x) (F.zone C.free Z L (f x)) here
      rw [L.mass] at h
      rw [outgoing_part L (F.law x eligible), L.total]
      push_cast
      refine ⟨by linarith only [h.1], ?_⟩
      rw [← h.2]
      constructor <;> intro e <;> linarith only [e]
    have off : x ∉ S := fun h => eligible (Or.inl h)
    have no : ¬(children D S x).Nonempty := fun h => eligible (Or.inr
      ⟨hx, off, h, (Tree.node L next).parents_nonempty C Z x hx off⟩)
    obtain ⟨i, hi, _⟩ := L.nonempty 0
    have pos : 0 < ∑ i ∈ S, w i := sum_pos L.pos ⟨i, hi⟩
    simp [not_nonempty_iff_eq_empty.mp no, Z.zero x hx off, pos.le, pos.ne]

private lemma restrict_weight (nn : ∀ i, 0 ≤ w i) (U : Finset V) :
    (∑ i ∈ active w ∩ U, w i) = ∑ i ∈ U, w i :=
  sum_subset inter_subset_right fun i hi miss =>
    le_antisymm (le_of_not_gt fun g => miss (mem_inter.mpr ⟨mem_active.mpr g, hi⟩)) (nn i)

theorem coupled_cap (C : Coupled D p w) (x : V) :
    w x + 3 * outgoing D w x ≤ 1 ∧ (w x + 3 * outgoing D w x = 1 ↔ 0 < w x) := by
  have T := tree_of_smaller C (classified _)
  have h := T.cap C (root C) x (mem_univ _)
  have eq : ∑ i ∈ active w, w i = 1 := by
    simpa using (restrict_weight C.nn univ).trans C.unit
  rwa [eq, show children D (active w) x = active w ∩ outN D x by ext; simp [mem_outN],
    restrict_weight C.nn] at h

theorem coupled_reverse [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < w i) (base : Base D w) :
    ∃ p q, Coupled (revAdj D) p q := by
  let M := ∑ i, w i
  have gt : 0 < M := sum_pos (fun i _ => pos i) univ_nonempty
  let z (i : V) := w i / M
  have unit : ∑ i, z i = 1 := by
    simp only [z, ← sum_div]
    exact div_self gt.ne'
  have b (i) : (∑ j ∈ holes (revAdj D) i, z j) ≤ ∑ j ∈ inN (revAdj D) i, z j := by
    rw [show holes (revAdj D) i = holes D i by ext; simp [holes, revAdj, and_comm]]
    simp only [z, ← sum_div]
    exact div_le_div_of_nonneg_right (base i) gt.le
  obtain ⟨q, C⟩ := weak_coupled (isQFree_revAdj hf) (fun i => div_pos (pos i) gt) unit b
  exact ⟨z, q, C⟩

/-- No normalization is required of the input prices. -/
theorem shifted_certificate [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < w i) (base : Base D w) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ i, p i + 3 * incoming D p i ≤ 1 ∧ (p i + 3 * incoming D p i = 1 ↔ 0 < p i) := by
  obtain ⟨_, q, C⟩ := coupled_reverse hf pos base
  exact ⟨q, C.nn, C.unit, coupled_cap C⟩

end
end LeanCH.DirectCapstone.Contact
