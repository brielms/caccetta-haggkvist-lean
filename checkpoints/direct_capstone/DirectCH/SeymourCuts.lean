import checkpoints.direct_capstone.DirectCH.TiedQuotient

/-! # An expanding law for every cut with a strict forward surplus

For a disjoint pair X,L with no edge from X to L, give an auxiliary
vertex the parents L and successors X. This uses three-freeness to
protect the original rows. If X strictly outweighs its outside exits,
a common large scale on the original vertices prevents any auxiliary
vertex from being a weighted Seymour witness.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SeymourCuts
open Finset UnitLoads.Pressure OAI.SeymourSecondNeighborhood
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    {D : V → V → Prop} [DecidableRel D] {w p : V → ℝ}

def holes (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  univ.filter fun k => k ≠ i ∧ ¬D i k ∧ ¬D k i

def exits (D : V → V → Prop) [DecidableRel D] (X : Finset V) : Finset V :=
  freshParents (revAdj D) X

@[simp] lemma mem_exits {X : Finset V} {i} :
    i ∈ exits D X ↔ i ∉ X ∧ ∃ j ∈ X, D j i := mem_freshParents

structure Cut (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (X L : Finset V) : Prop where
  dis : Disjoint X L
  no : ∀ i ∈ X, ∀ j ∈ L, ¬ D i j
  heavy : (∑ i ∈ exits D X, w i) < ∑ i ∈ X, w i

def Base (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∀ i, (∑ j ∈ holes D i, w j) ≤ ∑ j ∈ outN D i, w j

def Supports (D : V → V → Prop) [DecidableRel D] (w p : V → ℝ) : Prop :=
  ∀ X L, Cut D w X L → (∑ j ∈ L, p j) ≤ ∑ j ∈ freshParents D L, p j

private def aux (D : V → V → Prop) (X L : J → Finset V) : V ⊕ J → V ⊕ J → Prop
  | .inl i, .inl j => D i j
  | .inl i, .inr a => i ∈ L a
  | .inr a, .inl i => i ∈ X a
  | .inr _, .inr _ => False

private def payoff (D : V → V → Prop) [DecidableRel D] (i : V) (S : Finset V) : ℝ :=
  (if i ∈ freshParents D S then 1 else 0) - (if i ∈ S then 1 else 0)

private lemma block_sum [DecidableEq J] (S : Finset (V ⊕ J)) (z : V ⊕ J → ℝ)
    (u : V → ℝ) (v : J → ℝ) (left : ∀ i, z (.inl i) = u i) (right : ∀ i, z (.inr i) = v i) :
    (∑ x ∈ S, z x) = (∑ i ∈ univ.filter (fun i : V => Sum.inl i ∈ S), u i) +
      ∑ a ∈ univ.filter (fun a : J => Sum.inr a ∈ S), v a := by
  have whole : (∑ x ∈ S, z x) = ∑ x, if x ∈ S then z x else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [whole, Fintype.sum_sum_type]
  simp only [left, right, sum_filter]

private lemma scale [Nonempty J] (X L : J → Finset V) (valid : ∀ a, Cut D w (X a) (L a))
    (y : J → ℝ) (pos : ∀ a, 0 < y a) :
    ∃ t : ℝ, 0 < t ∧ ∀ a, (∑ i ∈ exits D (X a), t * w i) + ∑ b, y b <
      ∑ i ∈ X a, t * w i := by
  let gap (a : J) := (∑ i ∈ X a, w i) - ∑ i ∈ exits D (X a), w i
  obtain ⟨b, _, best⟩ := exists_min_image univ gap univ_nonempty
  have g : 0 < gap b := sub_pos.mpr (valid b).heavy
  let h := ∑ b, y b
  have hp : 0 < h := sum_pos (fun k _ => pos k) univ_nonempty
  let t := h / gap b + 1
  have gt : 0 < t := add_pos (div_pos hp g) one_pos
  refine ⟨t, gt, fun a => ?_⟩
  have eq : t * gap b = h + gap b := by
    unfold t
    rw [add_mul, div_mul_cancel₀ _ g.ne', one_mul]
  have less := mul_le_mul_of_nonneg_left (best a (mem_univ _)) gt.le
  rw [eq] at less
  have pay : h < t * gap a := (lt_add_of_pos_right h g).trans_le less
  unfold gap at pay
  rw [mul_sub] at pay
  rw [← mul_sum, ← mul_sum]
  change _ + h < _
  linarith only [pay]

private lemma family [Nonempty V] [Nonempty J] (hf : IsQFree D 3) (positive : ∀ i, 0 < w i)
    (base : Base D w) (X L : J → Finset V) (valid : ∀ a, Cut D w (X a) (L a))
    (y : J → ℝ) (pos : ∀ a, 0 < y a) :
    ∃ i, 0 ≤ ∑ a, payoff D i (L a) * y a := by
  classical
  obtain ⟨t, gt, paid⟩ := scale X L valid y pos
  let R := aux D X L
  have oriented : IsOriented R := by
    constructor
    · rintro (i|a)
      · exact isQFree_irrefl (by decide) hf i
      exact id
    rintro (i|a) (j|b) e f
    · exact isQFree_asym (by decide) hf e f
    · exact disjoint_left.mp (valid b).dis f e
    · exact disjoint_left.mp (valid a).dis e f
    exact e
  let z : V ⊕ J → ℝ := Sum.elim (fun i => t * w i) y
  have nn (i) := mul_pos gt (positive i)
  have good (i : V ⊕ J) : 0 < z i := by cases i <;> first | exact nn _ | exact pos _
  have split (S) := block_sum S z (fun i => t * w i) y (fun _ => rfl) (fun _ => rfl)
  obtain ⟨i|a, win⟩ := BR.TwoSeymour.weighted_good_real R oriented z good
  · let T := secondNeighbors R (.inl i)
    have first : univ.filter (fun u : V => Sum.inl u ∈ firstNeighbors R (.inl i)) = outN D i := by
      ext u
      simp [R, aux, mem_outN]
    have other : univ.filter (fun a : J => Sum.inr a ∈ firstNeighbors R (.inl i)) =
        univ.filter (fun a => i ∈ L a) := by
      ext a
      simp [R, aux]
    have prev : univ.filter (fun u : V => Sum.inl u ∈ T) ⊆ holes D i := by
      intro u hu
      obtain ⟨ne, no, j|b, h, k⟩ := mem_secondNeighbors.mp (mem_filter.mp hu).2
      · exact mem_filter.mpr ⟨mem_univ _, fun e => ne (congrArg Sum.inl e), no,
          isQFree_no_tri le_rfl hf h k⟩
      exact mem_filter.mpr ⟨mem_univ _, fun e => ne (congrArg Sum.inl e), no,
        (valid b).no u k i h⟩
    have new : univ.filter (fun a : J => Sum.inr a ∈ T) ⊆
        univ.filter (fun a => i ∈ freshParents D (L a)) := by
      intro a ha
      obtain ⟨_, no, j|b, h, k⟩ := mem_secondNeighbors.mp (mem_filter.mp ha).2
      · exact mem_filter.mpr ⟨mem_univ _, mem_freshParents.mpr ⟨no, j, k, h⟩⟩
      exact False.elim k
    rw [split, first, other, split] at win
    have le := win.trans (add_le_add (sum_le_sum_of_subset_of_nonneg prev
      (fun j _ _ => (nn j).le)) (sum_le_sum_of_subset_of_nonneg new (fun j _ _ => (pos j).le)))
    have pay := mul_le_mul_of_nonneg_left (base i) gt.le
    rw [mul_sum, mul_sum] at pay
    have b := le_of_add_le_add_left (le_trans le (add_le_add_left pay _))
    refine ⟨i, ?_⟩
    simpa only [payoff, sub_mul, sum_sub_distrib, sub_nonneg, ite_mul, one_mul, zero_mul,
      ← sum_filter] using b
  let T := secondNeighbors R (.inr a)
  have old : X a = univ.filter (fun u : V => Sum.inl u ∈ firstNeighbors R (.inr a)) := by
    ext u
    simp [R, aux]
  have prev : univ.filter (fun u : V => Sum.inl u ∈ T) ⊆ exits D (X a) := by
    intro u hu
    obtain ⟨_, miss, j|b, e, k⟩ := mem_secondNeighbors.mp (mem_filter.mp hu).2
    · exact mem_exits.mpr ⟨miss, j, e, k⟩
    exact False.elim e
  rw [split, ← old, split] at win
  have le := win.trans (add_le_add (sum_le_sum_of_subset_of_nonneg prev (fun j _ _ => (nn j).le))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (pos j).le)))
  exact False.elim ((paid a).not_ge ((le_add_of_nonneg_right
    (sum_nonneg (fun j _ => (pos j).le))).trans le))

/-- The same probability works on every allowable cut, even when
the incoming sets are not contained in any one neighborhood. -/
theorem supporting [Nonempty V] (hf : IsQFree D 3) (positive : ∀ i, 0 < w i)
    (base : Base D w) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Supports D w p := by
  classical
  let A := {a : Finset V × Finset V // Cut D w a.1 a.2}
  have witness : Cut D w univ ∅ := by
    refine ⟨disjoint_empty_right _, fun _ _ _ h => (notMem_empty _ h).elim, ?_⟩
    have em : exits D univ = ∅ := by ext i; simp
    rw [em, sum_empty]
    exact sum_pos (fun i _ => positive i) univ_nonempty
  let _ : Nonempty A := ⟨⟨(univ, ∅), witness⟩⟩
  let M := fun (i : V) (a : A) => payoff D i a.val.2
  have test (z : A → ℝ) (nn : ∀ a, 0 ≤ z a) : ∃ i, 0 ≤ ∑ a, M i a * z a := by
    let S := univ.filter fun a => 0 < z a
    have zero (a) (no : a ∉ S) : z a = 0 := le_antisymm
      (le_of_not_gt fun h => no (mem_filter.mpr ⟨mem_univ _, h⟩)) (nn a)
    by_cases ne : S.Nonempty
    · let _ : Nonempty S := ne.to_subtype
      obtain ⟨i, good⟩ := family hf positive base (fun a : S => a.val.val.1)
        (fun a => a.val.val.2) (fun a => a.val.property) (fun a => z a)
        (fun a => (mem_filter.mp a.property).2)
      refine ⟨i, ?_⟩
      rw [← sum_subset (subset_univ S) (f := fun a => M i a * z a)
        (fun a _ no => by rw [zero a no, mul_zero]), ← sum_coe_sort]
      exact good
    have all (a) := zero a (fun h => ne ⟨a, h⟩)
    exact ⟨Classical.arbitrary _, by simp [all]⟩
  obtain ⟨p, nn, total, pay⟩ := (Endpoint.minimax M).mp test
  refine ⟨p, nn, total, fun X L cut => ?_⟩
  have le := pay ⟨(X,L),cut⟩
  change 0 ≤ ∑ i, p i * payoff D i L at le
  simp only [payoff, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sub_nonneg] at le
  simpa only [sum_ite_mem, univ_inter] using le

/-- On an ordinary incoming neighborhood, the closed outgoing row
at its head supplies the strict forward inequality. -/
theorem Supports.expanding (supp : Supports D w p) (hf : IsQFree D 3)
    (positive : ∀ i, 0 < w i) (base : Base D w) : Expanding D p := by
  intro i L sub
  let X := insert i (outN D i)
  have avoid (j) (hj : j ∈ L) : j ∉ X := by
    have e := mem_inN.mp (sub hj)
    intro g
    rcases mem_insert.mp g with rfl | edge
    · exact isQFree_irrefl (by decide) hf _ e
    exact isQFree_asym (by decide) hf e (mem_outN.mp edge)
  refine supp X L ⟨disjoint_left.mpr (fun j a b => avoid j b a), ?_, ?_⟩
  · intro u hu j hj
    rcases mem_insert.mp hu with rfl | iu
    · exact isQFree_asym (by decide) hf (mem_inN.mp (sub hj))
    exact isQFree_no_tri le_rfl hf (mem_inN.mp (sub hj)) (mem_outN.mp iu)
  have incl : exits D X ⊆ holes D i := by
    intro k hk
    obtain ⟨no, j, hj, e⟩ := mem_exits.mp hk
    refine mem_filter.mpr ⟨mem_univ _, fun h => no (mem_insert.mpr (.inl h)),
      fun h => no (mem_insert.mpr (.inr (mem_outN.mpr h))), ?_⟩
    rcases mem_insert.mp hj with rfl | ij
    · exact isQFree_asym (by decide) hf e
    exact isQFree_no_tri le_rfl hf (mem_outN.mp ij) e
  have le := sum_le_sum_of_subset_of_nonneg incl (f := w) fun k _ _ => (positive k).le
  refine lt_of_le_of_lt (le.trans (base i)) ?_
  rw [show X = insert i (outN D i) by rfl,
    sum_insert (by simp [mem_outN, isQFree_irrefl (by decide : 1 ≤ 3) hf])]
  exact lt_add_of_pos_left _ (positive i)

/-- A strict surplus on one side of a disjoint cut forbids one in
the opposite law on the other side, including all its subsets. -/
theorem Supports.opposite (supp : Supports D w p) (nn : ∀ i, 0 ≤ p i)
    {X L B : Finset V} (cut : Cut D w X L)
    (all : ∀ i, i ∈ X ∨ i ∈ L ∨ i ∈ B) :
    (∑ i ∈ L, p i) ≤ ∑ i ∈ B, p i := by
  apply (supp _ _ cut).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nn i)
  intro i hi
  obtain ⟨miss, j, hj, e⟩ := mem_freshParents.mp hi
  exact ((all i).resolve_left (fun h => cut.no i h j hj e)).resolve_left miss

end
end LeanCH.DirectCapstone.SeymourCuts
