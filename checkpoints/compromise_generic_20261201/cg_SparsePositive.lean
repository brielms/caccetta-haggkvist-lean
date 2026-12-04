import checkpoints.compromise_generic_20261201.cg_PairedLocalInterval

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- A zero-return independent family has at most one vertex in every row
whose heads necessarily overlap. -/
theorem one_zero_head (g : RowReplacement.Regular A d) (Z : Finset V)
    (ind : ∀ u∈Z, ∀ v∈Z, ¬A u v) (zero : ∀ u∈Z, mark A u true=∅)
    (y : V) (narrow : (neutral A y).card<d) : (outN A y∩Z).card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  by_contra different
  obtain ⟨ur,uz⟩ := mem_inter.mp hu
  obtain ⟨vr,vz⟩ := mem_inter.mp hv
  have overlap := row_overlap g ur vr
  obtain ⟨p,q⟩ := partition_sizes (fun u e => g.digon u u e e) g.digon y
  rw [g.degree] at p
  rcases comparable_of_shared different (zero u uz) (card_pos.mp (by omega)) with uv|vu
  · exact ind u uz v vz uv
  · exact ind v vz u uz vu

/-- When every outgoing row contains at most one exceptional vertex, a sparse
root can be chosen outside the exceptional set with an explicit bound
in terms of its size. The cutoff and the two populations are free. -/
theorem sparse_after_exceptions {q : ℕ} (M Z : Finset V) (sub : Z⊆M)
    (live : (M\Z).Nonempty) (small : ∃ u∈M\Z, q*(outN A u∩(M\Z)).card<(M\Z).card)
    (one : ∀ u∈M\Z, (outN A u∩Z).card≤1) :
    ∃ y∈M\Z, (∀ u∈M\Z, (outN A y∩M).card≤(outN A u∩M).card) ∧
      (if Z.Nonempty then q*(outN A y∩M).card+Z.card<M.card+q else q*(outN A y∩M).card<M.card) := by
  obtain ⟨y,hy,least⟩ := exists_min_image (M\Z) (fun u => (outN A u∩M).card) live
  obtain ⟨v,hv,low⟩ := small
  refine ⟨y,hy,least,?_⟩
  have bound := Nat.mul_le_mul_left q (least v hv)
  by_cases en : Z.Nonempty
  · rw [ite_eq_left en]
    have split := StarSampling.split_inter (outN A v) M Z sub
    have diff := card_sdiff_add_card_eq_card sub
    have step := Nat.mul_le_mul_left q (one v hv)
    rw [Nat.mul_one] at step
    have scaled := congrArg (fun n => q*n) split
    simp only [Nat.mul_add] at scaled
    omega
  · have empty := not_nonempty_iff_eq_empty.mp en
    simpa [empty] using (bound.trans_lt (by simpa [empty] using low) : q*(outN A y∩M).card<M.card)

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.sparse_after_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.sparse_after_exceptions
