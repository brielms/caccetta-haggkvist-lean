import checkpoints.direct_capstone.DirectCH.RowBalance

/-! # Collision at a singular support using the self-supporting cut law -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

open SeymourCuts TiedNeighborhoods
variable {t r : ℝ}

def onSupport (D : V → V → Prop) (x : V → ℝ) (i j : active x) := D i.val j.val

instance instDecidableOnSupport : DecidableRel (onSupport D x) :=
  fun i j => inferInstanceAs (Decidable (D i.val j.val))

private lemma active_sum (nn : ∀ i, 0 ≤ x i) (U : Finset V) :
    (∑ j ∈ univ.filter (fun j : active x => j.val ∈ U), x j.val) = ∑ j ∈ U, x j := by
  rw [sum_filter, sum_coe_sort (active x) (fun j => if j ∈ U then x j else 0),
    ← sum_filter, filter_mem_eq_inter]
  exact sum_subset inter_subset_right fun j hj miss =>
    (le_of_not_gt fun h => miss (mem_inter.mpr ⟨mem_active.mpr h, hj⟩)).antisymm (nn j)

private lemma restrict_null (nn : ∀ i, 0 ≤ x i) (ker : game D t *ᵥ x = 0) :
    game (onSupport D x) t *ᵥ (fun j => x j.val) = 0 := by
  ext i
  have eq : (game D t *ᵥ x) i = 0 := congrFun ker i.val
  have o : outN (onSupport D x) i =
      univ.filter (fun j : active x => j.val ∈ outN D i.val) := by
    ext; simp [mem_outN, onSupport]
  have b : inN (onSupport D x) i =
      univ.filter (fun j : active x => j.val ∈ inN D i.val) := by
    ext; simp [mem_inN, onSupport]
  have u : (∑ j : active x, x j.val) = ∑ j, x j := by simpa using active_sum nn univ
  rw [Skew.load, o, b, active_sum nn, active_sum nn, u, Pi.zero_apply]
  rwa [Skew.load] at eq

/-- A vertex with more incoming than outgoing mass at an interior
null law has two large sides with no arc from the first to the second.
The shared cut law on the support rules this out. -/
theorem cut_balance (hf : IsQFree D 3) (hi : t < 1)
    (nn : ∀ i, 0 ≤ x i) (ker : game D t *ᵥ x = 0)
    (support : Supports (onSupport D x) (fun j => x j.val) (fun j => x j.val)) (i : V) :
    (∑ j ∈ inN D i, x j) ≤ ∑ j ∈ outN D i, x j := by
  by_contra! gt
  let U := insert i (outN D i)
  let part (T : Finset V) := univ.filter (fun j : active x => j.val ∈ T)
  let X := part U
  let L := part (inN D i)
  let Z := part (holes D i)
  have xi (j : active x) (h : j ∈ X) : j.val = i ∨ D i j :=
    (mem_insert.mp (mem_filter.mp h).2).imp_right mem_outN.mp
  have jl (j : active x) (h : j ∈ L) : D j i := mem_inN.mp (mem_filter.mp h).2
  have dis : Disjoint X L := by
    refine disjoint_left.mpr fun j hj hl => ?_
    rcases xi j hj with eq | e
    · exact isQFree_irrefl (by decide) hf i (eq ▸ jl j hl)
    exact isQFree_asym (by decide) hf e (jl j hl)
  have no (j) (hj : j ∈ X) (k) (hk : k ∈ L) : ¬ onSupport D x j k := by
    rcases xi j hj with eq | e
    · change ¬D j.val k.val
      rw [eq]
      exact isQFree_asym (by decide) hf (jl k hk)
    exact isQFree_no_tri le_rfl hf (jl k hk) e
  have all (j : active x) : j ∈ X ∨ j ∈ L ∨ j ∈ Z := by
    simp only [X, L, Z, U, part, holes, mem_filter, mem_univ, true_and, mem_insert,
      mem_outN, mem_inN]
    tauto
  have sep : (∑ j ∈ Z, x j.val) < ∑ j ∈ L, x j.val := by
    rw [show (∑ j ∈ Z, x j.val) = _ from active_sum nn (holes D i),
      show (∑ j ∈ L, x j.val) = _ from active_sum nn (inN D i)]
    have eq : (game D t *ᵥ x) i = 0 := congrFun ker i
    rw [Skew.load] at eq
    linarith only [eq, gt, SeymourCuts.mass hf x i,
      mul_pos (sub_pos.mpr hi) (sub_pos.mpr gt)]
  apply sep.not_ge
  apply support.opposite (fun j => nn j.val) (X := X) _ all
  refine ⟨dis, no, ?_⟩
  have sub : exits (onSupport D x) X ⊆ Z := by
    intro k hk
    obtain ⟨off, j, hj, e⟩ := mem_exits.mp hk
    exact ((all k).resolve_left off).resolve_left fun h => no j hj k h e
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => (nn k.val))) ?_
  change (∑ j ∈ part (holes D i), x j.val) < ∑ j ∈ part U, x j.val
  unfold part U
  rw [active_sum nn, active_sum nn, sum_insert (by simp [mem_outN, isQFree_irrefl (by decide) hf i])]
  have eq : (game D t *ᵥ x) i = 0 := congrFun ker i
  rw [Skew.load] at eq
  linarith only [eq, nn i, SeymourCuts.mass hf x i,
    mul_pos (sub_pos.mpr hi) (sub_pos.mpr gt)]

theorem no_child_price (hf : IsQFree D 3) (seed : Live D r)
    (lo : 0 < t) (hi : t < 1) (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (ker : game D t *ᵥ x = 0) : ¬Joint (revAdj (onSupport D x)) := by
  intro price
  obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  let _ : Nonempty (active x) := ⟨⟨i, mem_active.mpr ((nn i).lt_of_ne nz.symm)⟩⟩
  have fg : IsQFree (onSupport D x) 3 := isQFree_subtype hf (fun i => i ∈ active x)
  have mass : (∑ j : active x, x j.val) = 1 := by simpa [one] using active_sum nn univ
  have law := interior_support fg price lo hi (fun j => mem_active.mp j.property)
    mass (restrict_null nn ker)
  have low (j) : (game (revAdj D) r *ᵥ x) j ≤ 0 := by
    have eq : (game D t *ᵥ x) j = 0 := congrFun ker j
    rw [Skew.load] at eq ⊢
    change x j + (3 - r) * (∑ k ∈ inN D j, x k) + r * (∑ k ∈ outN D j, x k) -
      (∑ k, x k) ≤ 0
    linarith only [eq, mul_nonneg (show 0 ≤ 3 - r - t by linarith only [seed.1.2, hi])
      (sub_nonneg.mpr (cut_balance hf hi nn ker law j))]
  obtain ⟨_, z, pz, strict⟩ := seed
  have gt : 0 < x ⬝ᵥ (game D r *ᵥ z) :=
    sum_pos' (fun j _ => mul_nonneg (nn j) (strict j).le)
      ⟨i, mem_univ _, mul_pos ((nn i).lt_of_ne nz.symm) (strict i)⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Skew.reverse] at gt
  exact gt.not_ge (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (low j) (pz j).le)

end
end LeanCH.DirectCapstone.RowChoice
