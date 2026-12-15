import checkpoints.direct_capstone.DirectCH.FocusPressure

/-! # Separate growth inside and outside a set of successors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Focus
open Finset Separation Adaptive
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S C G : Finset V} {i j k : V} {u f b θ : ℝ}


theorem Uniform.basic (F : Uniform D w) {U : Finset V} (sub : U ⊆ outN D j) :
    c * mass w U ≤ mass w (reached D j U) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [mass,reached]
  obtain ⟨x,hx,le⟩ := Cost.child_row F.free F.nn beta_pos.le beta_lt beta_cubic U ne
  have eq := (F.reg x).trans (F.reg j).symm
  unfold c mass at *
  linarith only [le,eq,leave_mass F.free F.nn sub hx,mul_nonneg beta_pos.le (F.nn x)]

private lemma region (F : Uniform D w) {U X R : Finset V} (sub : U ⊆ outN D j)
    (part : X ⊆ U) (inside : X ⊆ R)
    (floor : ∀ k ∈ X, f ≤ mass w (outN D k ∩ R))
    (live : X.Nonempty ∨ f ≤ mass w (outN D j ∩ R)) :
    f + c * mass w X ≤ mass w (outN D j ∩ R) + mass w (reached D j U ∩ R) := by
  rcases X.eq_empty_or_nonempty with emp | ne
  · have hi := live.resolve_left (not_nonempty_iff_eq_empty.mpr emp)
    rw [emp,show mass w ∅ = 0 from sum_empty,mul_zero,add_zero]
    exact hi.trans (le_add_of_nonneg_right (sum_nonneg fun k _ => F.nn k))
  obtain ⟨k,hk,lo⟩ := Cost.child_row F.free F.nn beta_pos.le beta_lt beta_cubic X ne
  have dis : Disjoint (outN D j ∩ R) (reached D j U ∩ R) :=
    disjoint_left.mpr fun _ a b => (mem_gaps.mp (reach_mem.mp (mem_inter.mp b).1).1).2.1
      (mem_outN.mp (mem_inter.mp a).1)
  have subset : X ∪ (outN D k ∩ R) ⊆ (outN D j ∩ R) ∪ (reached D j U ∩ R) := by
    intro l hl
    rcases mem_union.mp hl with a | a
    · exact mem_union_left _ (mem_inter.mpr ⟨sub (part a),inside a⟩)
    by_cases jl : D j l
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_outN.mpr jl,(mem_inter.mp a).2⟩)
    have jk := mem_outN.mp (sub (part hk))
    have kl := mem_outN.mp (mem_inter.mp a).1
    refine mem_union_right _ (mem_inter.mpr ⟨reach_mem.mpr ⟨mem_gaps.mpr
      ⟨?_,jl,isQFree_no_tri le_rfl F.free jk kl⟩,k,part hk,kl⟩,(mem_inter.mp a).2⟩)
    intro eq
    subst l
    exact isQFree_asym (by decide) F.free jk kl
  have shared : X ∩ (outN D k ∩ R) = outN D k ∩ X := by
    ext l
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,inside h.2⟩⟩
  have le := sum_le_sum_of_subset_of_nonneg subset (f := w) (fun l _ _ => F.nn l)
  rw [sum_union dis] at le
  have eq := sum_union_inter (f := w) (s₁ := X) (s₂ := outN D k ∩ R)
  rw [shared] at eq
  have bk := floor k hk
  unfold c mass at bk ⊢
  linarith only [bk,le,lo,eq,mul_nonneg beta_pos.le (F.nn k)]

structure Zone (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (S C G : Finset V) (f : ℝ) : Prop where
  dis : Disjoint S C
  ext : ∀ j ∈ S, outN D j \ S ⊆ C
  floor : ∀ j ∈ S, f ≤ mass w (outN D j ∩ S)
  sub : G ⊆ C
  no : ∀ k ∈ G, ∀ j ∈ S, ¬ D k j

private lemma splitMass (w : V → ℝ) (T R : Finset V) :
    mass w (T ∩ R) + mass w (T ∩ Rᶜ) = mass w T := by
  rw [show T ∩ Rᶜ = T \ R by ext; simp]
  exact sum_inter_add_sum_sdiff T R w

/-- Use the small-row inequality twice. The part of U inside S and
the part in G cover disjoint regions of the second neighborhood. -/
theorem Zone.grow (B : Zone D w S C G f) (F : Uniform D w)
    {U : Finset V} (hj : j ∈ S) (sub : U ⊆ outN D j) (hit : (U ∩ G).Nonempty) :
    c * mass w U + (f - c * mass w (C \ G)) ≤ mass w (reached D j U) := by
  have a := region F sub (inter_subset_left (s₂ := S)) inter_subset_right
    (fun x hx => B.floor x (mem_inter.mp hx).2) (.inr (B.floor j hj))
  have out : U ∩ G ⊆ Sᶜ := fun x hx => mem_compl.mpr fun xs =>
    disjoint_left.mp B.dis xs (B.sub (mem_inter.mp hx).2)
  have reg (x) (hx : x ∈ U ∩ G) : 1 ≤ mass w (outN D x ∩ Sᶜ) := by
    have no : outN D x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun ys =>
      B.no x (mem_inter.mp hx).2 y ys (mem_outN.mp hy)
    rw [inter_eq_left.mpr no,F.reg]
  have b := region F sub inter_subset_left out reg (.inl hit)
  have rest : U \ S ⊆ (U ∩ G) ∪ (C \ G) := by
    intro x hx
    obtain ⟨xu,m⟩ := mem_sdiff.mp hx
    by_cases g : x ∈ G
    · exact mem_union_left _ (mem_inter.mpr ⟨xu,g⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨B.ext j hj (mem_sdiff.mpr ⟨sub xu,m⟩),g⟩)
  have le : mass w U ≤ mass w (U ∩ S) + (mass w (U ∩ G) + mass w (C \ G)) := by
    have h := sum_le_sum_of_subset_of_nonneg rest (f := w) (fun x _ _ => F.nn x)
    have dis : Disjoint (U ∩ G) (C \ G) :=
      disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_inter.mp x).2
    rw [sum_union dis] at h
    unfold mass
    linarith only [h,sum_inter_add_sum_sdiff U S w]
  linarith only [a,b,mul_le_mul_of_nonneg_left le c_pos.le,F.reg j,splitMass w (outN D j) S,
    splitMass w (reached D j U) S]

theorem Zone.cuts (B : Zone D w S C G f) (F : Uniform D w) (hk : k ∈ G)
    (upper : θ ≤ f - c * mass w (C \ G)) :
    ArcLayer.Cuts D w (fun i j => c * w j + extra S k θ i j) 0 := by
  intro j U sub
  have eq : (∑ l ∈ U, extra S k θ j l) = if j ∈ S ∧ k ∈ U then θ else 0 := by
    by_cases a : j ∈ S <;> simp [extra,a]
  rw [sum_add_distrib, ← mul_sum, eq, Pi.zero_apply, add_zero]
  split
  · next hit =>
      exact (add_le_add le_rfl upper).trans (B.grow F hit.1 sub ⟨k,mem_inter.mpr ⟨hit.2,hk⟩⟩)
  rw [add_zero]
  exact F.basic sub

end
end LeanCH.DirectCapstone.PathPrune.Focus
