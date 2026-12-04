import checkpoints.triangle_arbitrary_20261202.deletion.RootedTriple

namespace LeanCH.BR.TriangleDeletion
open Finset BRq3

/-- In a cycle of nonempty layers with full arcs to the next layer, a
proper deletion losing at most one head per survivor marks at most one
vertex per layer. Internally supported marks then occupy nonadjacent layers. -/
theorem blocked_layers {I : Type*} [Fintype I] [DecidableEq I]
    {D : CH.Digraph} {W S : Finset ℕ} (colour : ℕ → I) (next : Equiv.Perm I)
    (orbit : ∀ i j, ∃ k : ℕ, (next^[k]) i = j)
    (moves : ∀ i, next i ≠ i) (sub : S ⊆ W) (proper : (W \ S).Nonempty)
    (thick : ∀ i, 2 ≤ (W.filter (fun v => colour v=i)).card)
    (cross : ∀ x ∈ W, ∀ y ∈ W, colour y = next (colour x) → D x y=true)
    (inside : ∀ y ∈ S, ∃ x ∈ W, colour x=colour y ∧ x ≠ y ∧ D x y=true)
    (cap : Removable D W S) :
    (∀ i, (S.filter (fun v => colour v=i)).card ≤ 1) ∧
      2*S.card ≤ Fintype.card I := by
  classical
  let live (i : I) := ∃ x ∈ W \ S, colour x=i
  have nextSmall (i : I) (h : live i) : (S.filter (fun v => colour v=next i)).card ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := h
    apply (card_le_card (t := outN D S x) ?_).trans (cap x hx)
    intro y hy
    obtain ⟨ys,cy⟩ := mem_filter.mp hy
    exact mem_outN.mpr ⟨ys,cross _ (mem_sdiff.mp hx).1 _ (sub ys) cy⟩
  have advance (i : I) (h : live i) : live (next i) := by
    by_contra gone
    have incl : W.filter (fun v => colour v=next i) ⊆ S.filter (fun v => colour v=next i) := by
      intro x hx
      obtain ⟨xw,cx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨by
        by_contra out
        exact gone ⟨x,mem_sdiff.mpr ⟨xw,out⟩,cx⟩,cx⟩
    have h1 := card_le_card incl
    have h2 := nextSmall i h
    have h3 := thick (next i)
    omega
  obtain ⟨x,hx⟩ := proper
  have initial : live (colour x) := ⟨x,hx,rfl⟩
  have allLive (j : I) : live j := by
    obtain ⟨k,rfl⟩ := orbit (colour x) j
    induction k with
    | zero => exact initial
    | succ k ih => simpa [Function.iterate_succ_apply'] using advance _ ih
  have small (i : I) : (S.filter (fun v => colour v=i)).card ≤ 1 := by
    simpa using nextSmall (next.symm i) (allLive _)
  have inject : Set.InjOn colour (S : Set ℕ) := by
    intro a ha b hb eq
    apply (card_le_one.mp (small (colour b))) a (mem_filter.mpr ⟨ha,eq⟩) b (mem_filter.mpr ⟨hb,rfl⟩)
  let M := S.image colour
  have apart : Disjoint M (M.image next) := by
    apply disjoint_left.mpr
    intro j marked succ
    obtain ⟨y,ys,rfl⟩ := mem_image.mp marked
    obtain ⟨i,im,step⟩ := mem_image.mp succ
    obtain ⟨z,zs,rfl⟩ := mem_image.mp im
    obtain ⟨p,pw,same,ne,pz⟩ := inside z zs
    have po : p ∈ W \ S := mem_sdiff.mpr ⟨pw,fun ps => ne (inject ps zs same)⟩
    have yz : y ≠ z := by
      rintro rfl
      exact moves _ step
    have py : D p y=true := cross _ pw _ (sub ys) (by rw [same]; exact step.symm)
    exact yz ((card_le_one.mp (cap p po)) _ (mem_outN.mpr ⟨ys,py⟩) _ (mem_outN.mpr ⟨zs,pz⟩))
  have total := card_le_univ (M ∪ M.image next)
  rw [card_union_of_disjoint apart, card_image_of_injective _ next.injective] at total
  have size : M.card = S.card := card_image_iff.mpr inject
  exact ⟨small,by omega⟩

/-- A proper child at a lower degree, selected directly from a partition
by its external row bounds. The cutoff, number of parts, order and degree
are free; the parts need only have the stated total size. -/
theorem part_descent {I : Type*} [Fintype I] [Nonempty I]
    {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ}
    (parts : I → Finset ℕ) (outside : I → ℕ)
    (live : ∀ i, (parts i).Nonempty) (sub : ∀ i, parts i ⊆ W)
    (smaller : ∀ i, (parts i).card < W.card)
    (mass : ∑ i, (parts i).card = W.card)
    (degrees : ∀ v ∈ W, r ≤ (outN D W v).card)
    (cap : ∀ i, ∀ v ∈ parts i, (outN D (W \ parts i) v).card ≤ outside i)
    (budget : W.card + q*(∑ i, outside i) ≤ Fintype.card I*(q*r)) :
    ∃ i, 0 < r-outside i ∧ (parts i).card ≤ q*(r-outside i) ∧
      (parts i).card < W.card ∧
      ∀ v ∈ parts i, r-outside i ≤ (outN D (parts i) v).card := by
  classical
  have witness : ∃ i, (parts i).card + q*outside i ≤ q*r := by
    by_contra! big
    have sums := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty (fun i _ => big i)
    rw [sum_add_distrib, mass] at sums
    simp only [mul_sum] at budget
    simp only [sum_const, smul_eq_mul, card_univ] at sums
    exact (not_lt_of_ge budget) sums
  obtain ⟨i,win⟩ := witness
  have size := card_pos.mpr (live i)
  have cost : outside i < r := by
    by_contra! ge
    have := Nat.mul_le_mul_left q ge
    omega
  have bound : (parts i).card ≤ q*(r-outside i) := by rw [Nat.mul_sub]; omega
  refine ⟨i,by omega,bound,smaller i,?_⟩
  intro v hv
  have cover : outN D W v ⊆ outN D (parts i) v ∪ outN D (W \ parts i) v := by
    intro u hu
    obtain ⟨uw,vu⟩ := mem_outN.mp hu
    by_cases hi : u ∈ parts i
    · exact mem_union_left _ (mem_outN.mpr ⟨hi,vu⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨uw,hi⟩,vu⟩)
  have total := (card_le_card cover).trans (card_union_le _ _)
  have deg := degrees v (sub i hv)
  have lim := cap i v hv
  omega

/-- In a cyclic partition with more than q layers, a counterexample
restricts to a smaller counterexample in a single layer. Cross arcs may be
missing. Every external head of a layer only needs to lie in its successor. -/
theorem cyclic_child {I : Type*} [Fintype I] [Nonempty I]
    {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ} (next : Equiv.Perm I)
    (parts : I → Finset ℕ) (many : q < Fintype.card I) (order : W.card ≤ q*r)
    (live : ∀ i, (parts i).Nonempty) (sub : ∀ i, parts i ⊆ W)
    (smaller : ∀ i, (parts i).card < W.card) (mass : ∑ i, (parts i).card = W.card)
    (degrees : ∀ v ∈ W, r ≤ (outN D W v).card)
    (confined : ∀ i, ∀ v ∈ parts i, outN D (W \ parts i) v ⊆ parts (next i)) :
    ∃ i, 0 < r-(parts (next i)).card ∧ (parts i).card ≤ q*(r-(parts (next i)).card) ∧
      (parts i).card < W.card ∧ ∀ v ∈ parts i, r-(parts (next i)).card ≤ (outN D (parts i) v).card := by
  apply part_descent parts (fun i => (parts (next i)).card) live sub smaller mass degrees
    (fun i v hv => card_le_card (confined i v hv))
  rw [Equiv.sum_comp next (fun i => (parts i).card), mass]
  calc
    W.card + q*W.card = (q+1)*W.card := by ring
    _ ≤ (Fintype.card I)*(q*r) := Nat.mul_le_mul many order

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.blocked_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.blocked_layers
/-- info: 'LeanCH.BR.TriangleDeletion.part_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.part_descent
/-- info: 'LeanCH.BR.TriangleDeletion.cyclic_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.cyclic_child
