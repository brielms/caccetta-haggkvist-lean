import checkpoints.direct_capstone.DirectCH.PriceRelease

/-! # Internal degree distributions in terminal classes -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace GroupExits
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {c : V → I} {w : V → ℝ}
    {R : I → I → Prop}

def cheaper (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : V → I) (y : V) :=
  univ.filter fun k => c k = c y ∧ inner D c w k < inner D c w y

/-- At a high score, either half the cheaper mass pays its excess
or three times that mass pays the entire score. -/
def Ranked (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : V → I) : Prop :=
  ∀ y, let u := ∑ k ∈ cheaper D w c y, w k
       2 * (inner D c w y - mass w c (c y)) ≤ u ∨ inner D c w y ≤ 3 * u

private theorem pick (h : Layout D c R) (w : V → ℝ) (i : V)
    (existsOut : (outer D c i).Nonempty) :
    ∃ y, D i y ∧ (∀ k, D i k → ¬ R (c y) (c k)) ∧
      cheaper D w c y ⊆ spare D c (fun _ => outer D c y) i := by
  obtain ⟨v,hv,last⟩ := h.last i
  have dif : c v ≠ c i := by
    intro eq
    obtain ⟨j,hj⟩ := existsOut
    obtain ⟨ij,ne⟩ := mem_filter.mp hj
    have a := mem_outN.mp ij
    exact last j a (eq.symm ▸ h.across i j a ne)
  have edge : D i v := hv.resolve_left fun eq => dif (congrArg c eq.symm)
  let S := (outN D i).filter fun k => c k = c v
  have ne : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_outN.mpr edge,rfl⟩⟩
  obtain ⟨y,hy,mn⟩ := exists_min_image S (inner D c w) ne
  obtain ⟨iy,eq⟩ := mem_filter.mp hy
  refine ⟨y,mem_outN.mp iy,fun k a => eq.symm ▸ last k a,?_⟩
  intro k hk
  obtain ⟨same,lt⟩ := (mem_filter.mp hk).2
  have kv := same.trans eq
  have ki : c k ≠ c i := fun eq => dif (kv.symm.trans eq)
  refine mem_filter.mpr ⟨mem_univ _,ki,?_,?_,fun a => (mem_filter.mp a).2 same⟩
  · exact fun a => lt.not_ge (mn k (mem_filter.mpr ⟨mem_outN.mpr a,kv⟩))
  intro a
  exact h.asymm (h.across i v edge dif) (kv ▸ h.across k i a (Ne.symm ki))

variable [Fintype I]

theorem Layout.ranked [Nonempty V] (h : Layout D c R) (hf : IsQFree D 3)
    (nw : ∀ i, 0 ≤ w i)
    (inside : ∀ i, outer D c i = ∅ → inner D c w i ≤ ∑ j, w j)
    (avg : (∑ i, w i * (inner D c w i - mass w c (c i))) ≤ 0)
    (rank : Ranked D w c) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_cases allOut : ∀ i, (outer D c i).Nonempty
  swap
  · push Not at allOut
    obtain ⟨i,emp⟩ := allOut
    refine ⟨i,?_⟩
    rw [split D c w,emp,sum_empty,mul_zero,add_zero]
    exact inside i emp
  choose f hit stop sub using fun i => pick h w i (allOut i)
  let e i := outer D c (f i)
  have plan := h.at_rows hf f (fun i => Or.inr (hit i)) stop
  apply plan.adaptive hf nw f
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 4) avg)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (nw i)
  have le : (∑ k ∈ cheaper D w c (f i), w k) ≤ ∑ k ∈ spare D c e i, w k := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => nw k)
    intro k hk
    have a := (mem_filter.mp (sub i hk)).2
    exact mem_filter.mpr ⟨mem_univ _,a⟩
  change adjusted D w c (c ∘ f) e f i ≤ _
  unfold adjusted bill gain
  rw [split D c w (f i)]
  simp only [Function.comp_apply, show e i = outer D c (f i) from rfl]
  rcases rank (f i) with high | low
  · have nn := le_max_left (0:ℝ)
      (5 * (∑ j ∈ spare D c e i, w j) - 2 * mass w c (c (f i)))
    linarith only [le,high,nn]
  have nn := le_max_right (0:ℝ)
    (5 * (∑ j ∈ spare D c e i, w j) - 2 * mass w c (c (f i)))
  linarith only [le,low,nn]

end GroupExits

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open Finset SquareLift.GroupExits

/-- The distribution test permits arbitrary exceptions to the pointwise
cap provided the average and cheaper-mass inequalities hold. -/
theorem literal_CH3_of_ranked_classes {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (size : n ≤ 3 * r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {I : Type} [Fintype I] [DecidableEq I] {c : Fin n → I} {R : I → I → Prop}
    (layout : Layout (chAdj G n) c R)
    (inside : ∀ i, outer (chAdj G n) c i = ∅ → inner (chAdj G n) c 1 i ≤ n)
    (avg : (∑ i, inner (chAdj G n) c 1 i) ≤ ∑ i, mass 1 c (c i))
    (rank : Ranked (chAdj G n) 1 c) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have bound (i) (emp : outer (chAdj G n) c i = ∅) :
      inner (chAdj G n) c 1 i ≤ ∑ _j : Fin n, (1:ℝ) := by simpa using inside i emp
  obtain ⟨i,le⟩ := layout.ranked (w := 1) hf (fun _ => zero_le_one) bound
    (by simp only [Pi.one_apply, one_mul, sum_sub_distrib]; exact sub_nonpos.mpr avg) rank
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at le
  have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have := rows i
    omega
  exact le.not_gt (by exact_mod_cast h)

theorem literal_CH3_of_adjusted_charge {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {I : Type} [Fintype I] [DecidableEq I] {c p : Fin n → I} {e : Fin n → Finset (Fin n)}
    (plan : Plan (chAdj G n) c p e) (f : Fin n → Fin n)
    (ok : (∑ i, adjusted (chAdj G n) 1 c p e f i) < 6 * n * (1 + 3 * (r : ℝ) - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  obtain ⟨S,mn⟩ := optimal (D := chAdj G n) 1 c p e f
  apply literal_CH3_of_group_charge hn hr loop deg (plan.release S) f
  simpa only [fun i => (mn i).1] using ok

end LeanCH.DirectCapstone
