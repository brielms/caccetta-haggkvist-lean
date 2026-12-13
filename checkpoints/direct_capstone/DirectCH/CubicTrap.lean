import checkpoints.direct_capstone.DirectCH.CubicTrapRow

/-! # Trapping both selected arcs and their second neighbors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

open Trap

private lemma trap_row (F : Frame D w b δ d) (sel : Selected F T) (area : Area F T)
    {i j : V} (big : δ ≤ mass w (T i)) (hj : j ∈ T i)
    (good : mass w (extSet D T i \ outN D j) ≤ δ ^ 2) :
    mass w (T j) < 121 / 1000 ∧
    ∀ P, mass w (reached D j (T j) ∩ P) ≤ mass w (T i ∩ P) + 3 * δ ^ 2 := by
  have cut := boundary F sel area big hj
  have pieces : mass w (T j ∩ T i) + mass w (T j \ T i) = mass w (T j) :=
    sum_inter_add_sum_sdiff _ _ _
  constructor
  · have out := intern F sel good
    have total := (inc F (sel.sub i)).trans ((F.reg i).le.trans (F.le.trans F.bhi))
    have sub := inc F (inter_subset_inter (sel.sub j) (Subset.refl (T i)))
    have mul := mul_le_mul F.bhi total (nm F _) (by norm_num)
    linarith only [out, sub, mul, cut, pieces, F.small, F.dp,
      mul_le_mul_of_nonneg_left F.small F.dp.le]
  intro P
  let Y := reached D j (T j)
  let M := extSet D T i \ outN D j
  have cov : reached D j (T j ∩ T i) ⊆ (Y \ P) ∪ ((T i ∩ P) ∪ M) := by
    intro k hk
    by_cases kp : k ∈ P
    · apply mem_union_right
      by_cases kt : k ∈ T i
      · exact mem_union_left _ (mem_inter.mpr ⟨kt, kp⟩)
      obtain ⟨g, h, hh, hk⟩ := reach_mem.mp hk
      exact mem_union_right _ (mem_sdiff.mpr ⟨escape F sel (mem_inter.mp hh).2 hk kt,
        fun l => (mem_gaps.mp g).2.1 (mem_outN.mp l)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨reach_sub inter_subset_left hk, kp⟩)
  have lower := rate F (inter_subset_left.trans (sel.sub j) :
      T j ∩ T i ⊆ outN D j)
  have right := split_le F (Subset.refl ((T i ∩ P) ∪ M))
  have cap := split_le F cov
  have whole : mass w (Y ∩ P) + mass w (Y \ P) = mass w Y :=
    sum_inter_add_sum_sdiff _ _ _
  have bound : (1 - b) * mass w (T j \ T i) ≤ δ ^ 2 :=
    (mul_le_of_le_one_left (nm F _) (by linarith only [F.blo] : 1 - b ≤ 1)).trans cut
  dsimp only [Y, M] at right cap whole
  linarith only [lower, sel.upper j, cap, right, whole, good, bound, tap F,
    congrArg (fun x => (1 - b) * x) pieces]

/-- Large children essentially avoid every selected set. The part of
the second neighborhood landing in any test set is also trapped, up
to the same error, by its intersection with the parent selection. -/
theorem traps (F : Frame D w b δ d) (sel : Selected F T) (area : Area F T) :
    Traps F T := by
  let bad (i j : V) := δ ^ 2 < mass w (extSet D T i \ outN D j)
  have count (i : V) : mass w ((T i).filter (bad i)) ≤ δ ^ 2 := by
    exact threshold_bound F.dp F.small F.nn _ _ (fun j => nm F _) (area i)
  have err : 4 * δ ^ 2 ≤ δ := by
    linarith only [F.dp, mul_le_mul_of_nonneg_left F.small F.dp.le]
  constructor
  · intro i
    by_cases big : δ ≤ mass w (T i)
    · have sub : (T i).filter (fun j => 121 / 1000 ≤ mass w (T j)) ⊆
          (T i).filter (bad i) := by
        intro j hj
        obtain ⟨jt, high⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨jt, ?_⟩
        exact lt_of_not_ge fun h => (trap_row F sel area big jt h).1.not_ge high
      exact (inc F sub).trans ((count i).trans (by linarith only [err, F.dp]))
    exact (inc F (filter_subset _ _)).trans (le_of_not_ge big)
  intro i P
  by_cases big : δ ≤ mass w (T i)
  · let H := mass w (T i ∩ P) + 3 * δ ^ 2
    have hn : 0 ≤ H := add_nonneg (nm F _) (by positivity)
    have all (j : V) (hj : j ∈ T i) :
        w j * mass w (reached D j (T j) ∩ P) ≤
          w j * H + if bad i j then w j else 0 := by
      by_cases h : bad i j
      · rw [ite_eq_left h]
        exact (mul_le_of_le_one_right (F.nn j) (cap F _)).trans
          (le_add_of_nonneg_left (mul_nonneg (F.nn j) hn))
      rw [ite_eq_right h, add_zero]
      exact mul_le_mul_of_nonneg_left (trap_row F sel area big hj (le_of_not_gt h) |>.2 P)
        (F.nn j)
    have total := sum_le_sum all
    rw [sum_add_distrib, ← sum_mul, ← sum_filter] at total
    have lim := add_le_add (mul_le_of_le_one_left hn (cap F (T i))) (count i)
    exact total.trans (lim.trans (by dsimp [H]; linarith only [err]))
  apply le_trans _ ((le_of_not_ge big).trans (le_add_of_nonneg_left (nm F _)))
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (F.nn j) (cap F _)

end
end LeanCH.DirectCapstone.PathPrune.Separation
