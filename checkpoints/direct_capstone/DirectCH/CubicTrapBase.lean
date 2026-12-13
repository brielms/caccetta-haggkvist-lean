import checkpoints.direct_capstone.DirectCH.CubicFrame

/-! # Exceptions to a common exterior -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

namespace Trap

theorem reverse_missing (w : V → ℝ) (D : V → V → Prop) [DecidableRel D]
    (S C : Finset V) :
    (∑ k ∈ C, w k * ∑ j ∈ S \ inN D k, w j) =
      ∑ j ∈ S, w j * ∑ k ∈ C \ outN D j, w k := by
  have eq (L B : Finset V) : L \ B = L.filter (· ∉ B) := by ext; simp
  simp_rw [eq, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : D j k <;> simp [mem_inN, mem_outN, h, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem threshold_bound {δ : ℝ} (hp : 0 < δ) (hu : δ ≤ 1 / 1000000)
    (nn : ∀ i, 0 ≤ w i) (S : Finset V) (f : V → ℝ) (pos : ∀ k, 0 ≤ f k)
    (cost : (∑ k ∈ S, w k * f k) ≤ 10 * δ ^ 6) :
    (∑ k ∈ S.filter (fun k => δ ^ 2 < f k), w k) ≤ δ ^ 2 := by
  have s : (∑ k ∈ S.filter (fun k => δ ^ 2 < f k), w k) * δ ^ 2 ≤ 10 * δ ^ 6 := by
    rw [sum_mul]
    refine le_trans (sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (le_of_lt (mem_filter.mp hk).2) (nn k)) ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun k _ _ => mul_nonneg (nn k) (pos k))).trans cost
  have lim : 10 * δ ^ 2 ≤ 1 := by nlinarith only [hp, hu, mul_le_mul_of_nonneg_left hu hp.le]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  nlinarith only [s, mul_le_mul_of_nonneg_right lim (pow_nonneg hp.le 4)]

omit [DecidableEq V] in
lemma tap (F : Frame D w b δ d) : δ ^ 6 ≤ δ ^ 2 :=
  pow_le_pow_of_le_one F.dp.le (by linarith only [F.small]) (by decide)

theorem internal_floor (F : Frame D w b δ d) (sel : Selected F T)
    {i j : V} (hj : j ∈ T i) :
    b * mass w (T i) - δ ^ 6 ≤ mass w (outN D j ∩ T i) := by
  have t := leave_mass F.free F.nn (sel.sub i) hj
  unfold mass at *
  have l := sel.upper i
  have u := F.reg i
  have v := F.reg j
  unfold mass at l u v
  linarith only [t, u, v, l]

theorem ext_no_return (F : Frame D w b δ d) (sel : Selected F T)
    {i k : V} (big : δ ≤ mass w (T i)) (good : mass w (T i \ inN D k) ≤ δ ^ 2)
    (j : V) (hj : j ∈ T i) : ¬ D k j := by
  intro arc
  have sub : outN D j ∩ T i ⊆ T i \ inN D k := by
    intro l hl
    obtain ⟨jl, lt⟩ := mem_inter.mp hl
    exact mem_sdiff.mpr ⟨lt, fun lk =>
      isQFree_no_tri le_rfl F.free arc (mem_outN.mp jl) (mem_inN.mp lk)⟩
  have low := (internal_floor F sel hj).trans
    ((sum_le_sum_of_subset_of_nonneg sub (fun l _ _ => F.nn l)).trans good)
  have b := mul_le_mul F.blo big F.dp.le (by linarith only [F.blo])
  linarith only [low, b, tap F, F.dp, mul_le_mul_of_nonneg_left F.small F.dp.le]

omit [DecidableEq V] in
lemma nm (F : Frame D w b δ d) (S : Finset V) : 0 ≤ mass w S :=
  sum_nonneg fun j _ => F.nn j

omit [DecidableEq V] in
lemma inc (F : Frame D w b δ d) {S U : Finset V} (s : S ⊆ U) :
    mass w S ≤ mass w U :=
  sum_le_sum_of_subset_of_nonneg s (fun j _ _ => F.nn j)

omit [DecidableEq V] in
lemma cap (F : Frame D w b δ d) (S : Finset V) : mass w S ≤ 1 :=
  (inc F (subset_univ S)).trans F.total.le

lemma total_pair (F : Frame D w b δ d) {S U R : Finset V}
    (dis : Disjoint S U) (s : S ⊆ R) (u : U ⊆ R) :
    mass w S + mass w U ≤ mass w R := by
  simpa only [mass, sum_union dis] using inc F (union_subset s u)

lemma split_le (F : Frame D w b δ d) {S U R : Finset V} (h : S ⊆ U ∪ R) :
    mass w S ≤ mass w U + mass w R := by
  have su := inc F h
  have si := nm F (U ∩ R)
  unfold mass at *
  linarith only [su, si, sum_union_inter (s₁ := U) (s₂ := R) (f := w)]

end Trap

end
end LeanCH.DirectCapstone.PathPrune.Separation
