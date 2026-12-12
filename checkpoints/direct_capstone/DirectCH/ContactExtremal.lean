import checkpoints.direct_capstone.DirectCH.ContactWeighted

/-! # Equality in the weighted three-step bound

A positive weak law can coexist with a positive shifted equalizer
only on a tree of tight intervals. Every shifted equalizer has
the same proportions, also giving the reverse equalities.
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

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
theorem Tree.scale (T : Tree D w S) {r : ℝ} (hr : 0 < r) :
    Tree D (fun i => r * w i) S := by
  induction T with
  | one i => exact Tree.one _
  | @node d S c m L _ ih =>
    exact Tree.node (m := r * m) (c := c) ⟨L.hd, fun i hi => mul_pos hr (L.pos i hi),
      mul_pos hr L.unit, fun a => by rw [← mul_sum, L.mass], L.join⟩ ih

omit [Fintype V] [DecidableEq V] in
theorem Tree.price (T : Tree D w S) (hf : IsQFree D 3) (i : V) (hi : i ∈ S) :
    w i + 3 * (∑ j ∈ children D S i, w j) = ∑ j ∈ S, w j := by
  induction T with
  | one k =>
    obtain rfl := mem_singleton.mp hi
    simp [children, sum_filter, no_self hf]
  | @node d S c m L _ ih =>
    have inside : i ∈ cell S c (c i) := mem_filter.mpr ⟨hi, rfl⟩
    have a : Assigned D S c i (c i) :=
      fun j hj ne => ⟨L.join i hi j hj ne.symm, L.join j hj i hi ne⟩
    have h := ih (c i) inside
    rw [L.mass] at h
    rw [outgoing_part L a, L.total]
    push_cast
    linarith only [h]

omit [DecidableEq V] in
theorem Tree.loads (T : Tree D w univ) (hf : IsQFree D 3) (i) :
    w i + 3 * outgoing D w i = ∑ j, w j :=
  T.price hf i (mem_univ i)

theorem Tree.weak (T : Tree D w univ) (hf : IsQFree D 3) : Base D w := by
  intro i
  have rev : w i + 3 * incoming D w i = ∑ j, w j :=
    T.reverse.loads (isQFree_revAdj hf) i
  have eq := T.loads hf i
  unfold outgoing at eq
  unfold incoming at rev
  linarith only [mass hf w i, rev, eq]

omit [DecidableEq V] in
private lemma normalized (D : V → V → Prop) [DecidableRel D] {w : V → ℝ}
    (h : ∀ i, w i + 3 * outgoing D w i = ∑ j, w j) (gt : 0 < ∑ i, w i) (i : V) :
    w i / (∑ j, w j) + 3 * outgoing D (fun k => w k / ∑ j, w j) i = 1 := by
  simp only [outgoing, ← sum_div, ← mul_div_assoc, ← add_div]
  exact (div_eq_iff gt.ne').mpr (by rw [one_mul]; exact h i)

theorem proportional [Nonempty V] (T : Tree D w univ) (U : Tree D p univ)
    (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) (pos' : ∀ i, 0 < p i) :
    ∀ i, w i / (∑ j, w j) = p i / (∑ j, p j) :=
  congrFun (Primitive.shift_unique (D := D)
    (normalized D (T.loads hf) (sum_pos (fun i _ => pos i) univ_nonempty))
    (normalized D (U.loads hf) (sum_pos (fun i _ => pos' i) univ_nonempty)))

theorem tree_of_fit [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < p i) (base : Base D p) (wp : ∀ i, 0 < w i)
    (fit : ∀ i, (∑ j, w j) ≤ w i + 3 * outgoing D w i) : Tree D w univ := by
  obtain ⟨_, q, C⟩ := coupled_reverse hf pos base
  obtain ⟨qp, equal⟩ := paired_equality C.nn C.unit (coupled_cap C) wp fit
  have T : Tree D q univ := by
    have full : active q = univ := by ext i; simp [qp i]
    have h := (tree_of_smaller C (classified _)).reverse
    rw [full] at h
    exact h
  have gt : 0 < ∑ i, w i := sum_pos (fun i _ => wp i) univ_nonempty
  have eq : (fun i => w i / ∑ j, w j) = q := Primitive.shift_unique (D := D)
    (normalized D equal gt) (fun i => (T.loads hf i).trans C.unit)
  have h := T.scale gt
  rw [← eq] at h
  simpa only [mul_div_cancel₀ _ gt.ne'] using h

/-- No primeness, saturation or expansion is required in either
direction. The hypotheses on the left are ordinary vertex sums. -/
theorem tree_iff [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) :
    ((∃ p : V → ℝ, (∀ i, 0 < p i) ∧ Base D p) ∧
      (∀ i, (∑ j, w j) ≤ w i + 3 * outgoing D w i)) ↔ Tree D w univ := by
  constructor
  · rintro ⟨⟨_, qp, b⟩, f⟩
    exact tree_of_fit hf qp b pos f
  intro T
  exact ⟨⟨w, pos, T.weak hf⟩, fun i => (T.loads hf i).symm.le⟩

end
end LeanCH.DirectCapstone.Contact
