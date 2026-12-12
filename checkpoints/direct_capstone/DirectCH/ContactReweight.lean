import checkpoints.direct_capstone.DirectCH.ContactClosure

/-! # Reweighting a tight interval tree

A positive weighting with the weak row bounds has equal totals on the
children of every split. At each level a weighted Seymour witness in each
cell compares the two exterior windows. The cyclic inequalities are all
equalities, so the same weak bounds hold inside each cell.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q w : V → ℝ} {S : Finset V}

/-- The incoming version uses the predecessor windows directly. -/
theorem Tree.reweight_parents (T : Tree D q S) (hf : IsQFree D 3)
    (pos : ∀ i ∈ S, 0 < w i)
    (base : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ parents D S i, w j) :
    Tree D w S := by
  induction T with
  | one i => exact .one i
  | @node d S c m L _ ih =>
    let f (a : Label d) := ∑ j ∈ S.filter (fun j => step (c j) a), w j
    have local_bound (a : Label d) (i : V) (hi : i ∈ cell S c a) :
        (∑ j ∈ missing D (cell S c a) i, w j) + f (start a) ≤
          (∑ j ∈ parents D (cell S c a) i, w j) + f a := by
      obtain ⟨si, eq⟩ := mem_filter.mp hi
      have par : (∑ j ∈ parents D S i, w j) =
          (∑ j ∈ parents D (cell S c a) i, w j) + f a := by
        simp only [parents, cell, f, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        by_cases h : c j = a
        · simp [h, no_self (Interval.free d)]
        have e := L.join j hj i si (by rw [eq]; exact h)
        rw [eq] at e
        simp [e, h]
      have miss : (∑ j ∈ missing D S i, w j) =
          (∑ j ∈ missing D (cell S c a) i, w j) + f (start a) := by
        simp only [missing, cell, f, sum_filter, ← sum_add_distrib, before_start L.hd]
        refine sum_congr rfl fun j hj => ?_
        by_cases h : c j = a
        · simp [h, Far]
        have ne : c j ≠ c i := by rw [eq]; exact h
        have g := L.join j hj i si ne
        have k := L.join i si j hj ne.symm
        rw [eq] at g k
        simp [h, show j ≠ i from fun e => ne (congrArg c e), g, k, Far]
      rw [← par, ← miss]
      exact base i si
    have nonempty (a) : (cell S c a).Nonempty := by
      obtain ⟨i, hi, e⟩ := L.nonempty a
      exact ⟨i, mem_filter.mpr ⟨hi, e⟩⟩
    have mono (a : Label d) : f (start a) ≤ f a := by
      obtain ⟨i, hi, le⟩ := ActiveInterval.reverse_witness (p := w) hf _ (nonempty a)
        (fun j hj => pos j (mem_filter.mp hj).1)
      linarith only [le, local_bound a i hi]
    have eq := IntervalOn.window_constant L.hd f mono
    have total (a : Label d) :
        (∑ j ∈ cell S c a, w j) + f a + f (start a) + f (start (start a)) = ∑ j ∈ S, w j := by
      simp only [cell, f, sum_filter, ← sum_add_distrib, before_twice L.hd, before_start L.hd]
      refine sum_congr rfl fun j _ => ?_
      by_cases e : c j = a
      · simp [e, Far, no_self (Interval.free d)]
      by_cases g : step (c j) a
      · simp [e, g, Far, asym (Interval.free d) g]
      by_cases k : step a (c j) <;> simp [e, g, k, Far]
    have mass (a : Label d) : (∑ j ∈ cell S c a, w j) = ∑ j ∈ cell S c 0, w j := by
      linarith only [total a, total 0, eq a 0, eq (start a) (start 0),
        eq (start (start a)) (start (start 0))]
    have level : Level D w S c (∑ j ∈ cell S c 0, w j) :=
      ⟨L.hd, pos, sum_pos (fun j hj => pos j (mem_filter.mp hj).1) (nonempty 0), mass, L.join⟩
    refine .node level fun a => ih a (fun j hj => pos j (mem_filter.mp hj).1) ?_
    intro i hi
    have h := local_bound a i hi
    rw [eq (start a) a] at h
    exact le_of_add_le_add_right h

/-- The orientation and the hierarchy persist for every positive
weighting satisfying the weak outgoing inequalities. -/
theorem Tree.reweight (T : Tree D q S) (hf : IsQFree D 3)
    (pos : ∀ i ∈ S, 0 < w i)
    (base : ∀ i ∈ S, (∑ j ∈ missing D S i, w j) ≤ ∑ j ∈ children D S i, w j) :
    Tree D w S := by
  have h : Tree (revAdj D) w S := by
    refine T.reverse.reweight_parents (isQFree_revAdj hf) pos fun i hi => ?_
    rw [show missing (revAdj D) S i = missing D S i by ext j; simp [revAdj, and_comm]]
    exact base i hi
  exact h.reverse

end
end LeanCH.DirectCapstone.Contact
