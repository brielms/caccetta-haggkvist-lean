import checkpoints.direct_capstone.DirectCH.CubicFrame
import checkpoints.direct_capstone.DirectCH.CubicPriceForms

/-! # A common optimal set for both perturbations

An optimizer at the larger price t + δ^6 permits increasing the intermediate
price or decreasing the endpoint price by δ^10. For either perturbation it
suffices to pay on the optimizer or its image, with no additive error.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset SeymourCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

namespace Price

lemma ratio0 (F : Frame D w b δ d) {i : V} {S : Finset V} (sub : S ⊆ outN D i) :
    (1 - b) * mass w S ≤ mass w (reached D i S) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp [mass, reached]
  have b0 : 0 ≤ b := by linarith only [F.blo]
  obtain ⟨j, hj, small⟩ := Cost.child_row F.free F.nn b0 (by linarith only [F.bhi])
    F.root.ge S ne
  have a := F.reg i
  have c := F.reg j
  unfold mass at a c ⊢
  linarith only [a, c, leave_mass F.free F.nn sub hj, small, mul_nonneg b0 (F.nn j)]

def Optimal (_F : Frame D w b δ d) (T : V → Finset V) : Prop :=
  ∀ i, ∀ S ⊆ outN D i, (1 - b + δ^6) * mass w S - mass w (reached D i S) ≤
    (1 - b + δ^6) * mass w (T i) - mass w (reached D i (T i))

lemma choose_sets (F : Frame D w b δ d) : ∃ T, Selected F T ∧ Optimal F T := by
  let f (i : V) (S : Finset V) := (1 - b + δ^6) * mass w S - mass w (reached D i S)
  have best (i) : ∃ S ⊆ outN D i, ∀ U ⊆ outN D i, f i U ≤ f i S := by
    obtain ⟨S, hs, hi⟩ := exists_max_image (outN D i).powerset (f i)
      ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    exact ⟨S, mem_powerset.mp hs, fun U h => hi U (mem_powerset.mpr h)⟩
  choose T sub top using best
  refine ⟨T, ⟨sub, fun i => ?_⟩, top⟩
  have c : mass w (T i) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => F.nn j).trans_eq F.total
  have e : 0 ≤ f i (T i) := by simpa [f, mass, reached] using top i ∅ (empty_subset _)
  unfold f at e
  linarith only [e, mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ δ^6)]

private lemma split (F : Frame D w b δ d) (sel : Selected F T) (opt : Optimal F T)
    {i : V} {S : Finset V} (sub : S ⊆ outN D i) :
    (1 - b) * mass w (S ∩ T i) ≤ mass w (reached D i S ∩ reached D i (T i)) ∧
    (1 - b + δ^6) * mass w (S \ T i) ≤ mass w (reached D i S \ reached D i (T i)) := by
  constructor
  · apply (ratio0 F (inter_subset_left.trans sub)).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => F.nn j)
    intro j h
    obtain ⟨gap, k, hk, kj⟩ := reach_mem.mp h
    exact mem_inter.mpr ⟨reach_mem.mpr ⟨gap, k, (mem_inter.mp hk).1, kj⟩,
      reach_mem.mpr ⟨gap, k, (mem_inter.mp hk).2, kj⟩⟩
  have eq : reached D i (S ∪ T i) = reached D i S ∪ reached D i (T i) := by
    ext j
    simp only [reach_mem, mem_union]
    grind
  have c := opt i (S ∪ T i) (union_subset sub (sel.sub i))
  rw [eq] at c
  unfold mass at c ⊢
  linarith only [c, congrArg (fun x => (1-b+δ^6)*x) (sum_union_inter (s₁ := S) (s₂ := T i) (f := w)),
    sum_union_inter (s₁ := reached D i S) (s₂ := reached D i (T i)) (f := w),
    congrArg (fun x => (1-b+δ^6)*x) (sum_inter_add_sum_sdiff S (T i) w),
    sum_inter_add_sum_sdiff (reached D i S) (reached D i (T i)) w]

omit [Fintype V] in
private lemma parts (nn : ∀ i, 0 ≤ w i) (S U Z : Finset V) :
    mass w (S ∩ Z) ≤ mass w (U ∩ Z) + mass w (S \ U) := by
  have c : S ∩ Z ⊆ (U ∩ Z) ∪ (S \ U) := by intro i; simp; tauto
  have a : Disjoint (U ∩ Z) (S \ U) := by
    exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 (mem_inter.mp h).1
  unfold mass
  rw [← sum_union a]
  exact sum_le_sum_of_subset_of_nonneg c (fun i _ _ => nn i)

omit [DecidableEq V] in
lemma step_small (F : Frame D w b δ d) : δ^10 ≤ δ^6 ∧ δ^6 ≤ 1 / 1000000 := by
  have h : δ ≤ 1 := by linarith only [F.small]
  exact ⟨pow_le_pow_of_le_one F.dp.le h (by decide),
    (pow_le_of_le_one F.dp.le h (by decide : 6 ≠ 0)).trans F.small⟩

lemma raise (F : Frame D w b δ d) (sel : Selected F T) (opt : Optimal F T) (Z : Finset V)
    (i : V) (S : Finset V) (sub : S ⊆ outN D i) :
    (∑ j ∈ S, ((1 - b) * w j + δ^10 * part w Z j)) ≤
      (∑ j ∈ reached D i S, w j) + δ^10 * mass w (T i ∩ Z) := by
  obtain ⟨a,h⟩ := split F sel opt sub
  have c : (1 - b + δ^10) * mass w (S \ T i) ≤ mass w (reached D i S \ reached D i (T i)) :=
    (mul_le_mul_of_nonneg_right (add_le_add_right (step_small F).1 _)
      (sum_nonneg fun j _ => F.nn j)).trans h
  have l := mul_le_mul_of_nonneg_left (parts F.nn S (T i) Z) (by positivity : 0 ≤ δ^10)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, part_sum]
  unfold mass at a c l ⊢
  linarith only [a,c,l, congrArg (fun x => (1-b) * x) (sum_inter_add_sum_sdiff S (T i) w),
    sum_inter_add_sum_sdiff (reached D i S) (reached D i (T i)) w]

lemma lower (F : Frame D w b δ d) (sel : Selected F T) (opt : Optimal F T) (Z : Finset V)
    (i : V) (S : Finset V) (sub : S ⊆ outN D i) :
    (∑ j ∈ S, (1 - b) * w j) ≤
      (∑ j ∈ reached D i S, (1 * w j + (-δ^10) * part w Z j)) +
        δ^10 * mass w (reached D i (T i) ∩ Z) := by
  obtain ⟨a,h⟩ := split F sel opt sub
  obtain ⟨le, sm⟩ := step_small F
  have prod : 1 - b ≤ (1 - δ^10) * (1 - b + δ^6) := by
    linarith only [le, mul_le_mul_of_nonneg_left
      (show 1 - b + δ^6 ≤ 1 by linarith only [sm, F.blo]) (by positivity : 0 ≤ δ^10)]
  have c := (mul_le_mul_of_nonneg_right prod
    (show 0 ≤ mass w (S \ T i) from sum_nonneg fun j _ => F.nn j))
  rw [mul_assoc] at c
  have z := c.trans (mul_le_mul_of_nonneg_left h (by linarith only [le, sm]))
  have l := mul_le_mul_of_nonneg_left
    (parts F.nn (reached D i S) (reached D i (T i)) Z) (by positivity : 0 ≤ δ^10)
  simp only [one_mul, sum_add_distrib, ← mul_sum, part_sum]
  unfold mass at a z l ⊢
  linarith only [a,z,l, congrArg (fun x => (1-b) * x) (sum_inter_add_sum_sdiff S (T i) w),
    sum_inter_add_sum_sdiff (reached D i S) (reached D i (T i)) w]

end Price
end
end LeanCH.DirectCapstone.PathPrune.Separation
