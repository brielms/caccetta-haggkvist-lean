import checkpoints.direct_capstone.DirectCH.ContactCycle
import checkpoints.direct_capstone.DirectCH.ContactPrimitive

/-! # A cycle of local sinks forces a tight interval

On an arc i to j with no common exit, the outgoing mass drops
weakly. Along a cycle this gives equality of entire rows. Saturation
forces a second containment in the opposite direction. Equality of
the parent prices then supplies the second row identity.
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

def SinkStep (D : V → V → Prop) (i j : V) : Prop :=
  D i j ∧ ∀ k, D i k → ¬ D j k

lemma SinkStep.subset (hf : IsQFree D 3) {i j} (h : SinkStep D i j) :
    outN D j ⊆ holes D i := by
  intro k hk
  have jk := mem_outN.mp hk
  exact mem_filter.mpr ⟨mem_univ _, fun e => asym hf h.1 (e ▸ jk),
    fun ik => h.2 k ik jk, isQFree_no_tri le_rfl hf h.1 jk⟩

theorem tight_of_sink_cycle (hf : IsQFree D 3)
    (paths : ∀ i j, i ≠ j → ¬D i j → ¬D j i → ∃ k, D i k ∧ D k j)
    (pp : ∀ i, 0 < p i) (wp : ∀ i, 0 < w i)
    (left : ∀ i, (∑ j ∈ inN D i, p j) = ∑ j ∈ holes D i, p j)
    (right : ∀ i, (∑ j ∈ outN D i, w j) = ∑ j ∈ holes D i, w j)
    (ne : S.Nonempty) (sink : ∀ i ∈ S, ∃ j ∈ S, SinkStep D i j) : TightInterval D := by
  classical
  obtain ⟨a, ha⟩ := ne
  let _ : Nonempty V := ⟨a⟩
  have choice (i) : ∃ j ∈ S, i ∈ S → SinkStep D i j := by
    by_cases h : i ∈ S
    · obtain ⟨j, hj, e⟩ := sink i h
      exact ⟨j, hj, fun _ => e⟩
    exact ⟨a, ha, fun e => (h e).elim⟩
  choose f inside step using choice
  have edge (i) (h : Repeats f i) : SinkStep D i (f i) := by
    apply step
    obtain ⟨k, hk, back⟩ := h
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply'] at back
      exact back ▸ inside _
  have first := equal_on_orbit (f := f) (outN D) (holes D) wp right
    (fun i hi => (edge i hi).subset hf)
  have move := fun i hi => (edge i hi).1
  have second := equal_on_orbit (f := f) (holes D) (inN D) pp (fun i => (left i).symm)
    (next_holes_subset hf move first paths)
  exact tight_of_successor hf f move first second

/-- It suffices to find a local sink at each minimum outgoing
mass vertex, since its successor still lies at the minimum. -/
theorem Primitive.minimum_no_sink (P : Primitive D p w) :
    ∃ i, (∀ j, outgoing D w i ≤ outgoing D w j) ∧
      ∀ j, D i j → ∃ k, D i k ∧ D j k := by
  classical
  let S := univ.filter fun i => ∀ j, outgoing D w i ≤ outgoing D w j
  have ne : S.Nonempty := by
    obtain ⟨i, hi, small⟩ := exists_min_image univ (outgoing D w)
      (card_pos.mp (by rw [card_univ]; exact lt_of_lt_of_le (by decide) P.left.many))
    exact ⟨i, mem_filter.mpr ⟨hi, fun j => small j (mem_univ j)⟩⟩
  by_contra! bad
  refine P.bad (tight_of_sink_cycle P.left.free P.left.paths P.left.pos P.right.pos
    (fun i => P.pair.left i (P.right.pos i)) P.pair.right ne ?_)
  intro i hi
  have low := (mem_filter.mp hi).2
  obtain ⟨j, ij, extra⟩ := bad i low
  have step : SinkStep D i j := ⟨ij, extra⟩
  have le : outgoing D w j ≤ outgoing D w i :=
    (sum_le_sum_of_subset_of_nonneg (step.subset P.left.free) fun k _ _ =>
      (P.right.pos k).le).trans_eq (P.pair.right i).symm
  exact ⟨j, mem_filter.mpr ⟨mem_univ _, fun k => le.trans (low k)⟩, step⟩

end
end LeanCH.DirectCapstone.Contact
