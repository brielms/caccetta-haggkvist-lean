import checkpoints.direct_capstone.DirectCH.LoadCycles

/-! # Separating all one-way cuts before pricing local loads -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S R : Finset V}

/-- Every nonempty proper part has an exit within the current vertex set. -/
def Across (D : V → V → Prop) (S : Finset V) :=
  ∀ T ⊂ S, T.Nonempty → ∃ i ∈ T, ∃ j ∈ S \ T, D i j

private theorem score_loss (D : V → V → Prop) [DecidableRel D] (wp : ∀ i, 0 < w i)
    (sub : R ⊆ S) (j : V) :
    score D w S j ≤ score D w R j + 3 * ((∑ k ∈ S, w k) - ∑ k ∈ R, w k) := by
  rw [← sum_sdiff_eq_sub sub]
  have eq := sum_sdiff sub (f := fun k => if D j k then w k else 0)
  have le : (∑ k ∈ S \ R, if D j k then w k else 0) ≤ ∑ k ∈ S \ R, w k :=
    sum_le_sum fun k _ => by split <;> simp [(wp k).le]
  unfold score
  linarith only [eq, le]

private theorem score_split (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) (dis : Disjoint R S) (i : V) :
    score D w (R ∪ S) i = score D w R i + 3 * ∑ k ∈ S.filter (D i), w k := by
  unfold score
  rw [sum_union dis,sum_filter]
  ring

/-- In a one-way join, the average inequality for the upstream side and
for all parts of the downstream side is enough. Cross arcs can be omitted. -/
theorem average_join (wp : ∀ i, 0 < w i) (dis : Disjoint R S)
    (stop : ∀ i ∈ S, ∀ j ∈ R, ¬D i j) (left : Average D w R)
    (right : ∀ T ⊆ S, Average D w T) : Average D w (R ∪ S) := by
  intro m rows
  let s := ∑ j ∈ S, w j
  have ns : 0 ≤ s := sum_nonneg fun j _ => (wp j).le
  have fixed (j) (hj : j ∈ S) : score D w (R ∪ S) j = score D w S j := by
    rw [union_comm, score_split D w dis.symm]
    have eq : R.filter (D j) = ∅ :=
      filter_eq_empty_iff.mpr fun k hk => stop j hj k hk
    simp [eq]
  have last : Local D w S m := by
    intro i hi j hj step
    rw [← fixed j hj]
    exact rows i (mem_union_right _ hi) j (mem_union_right _ hj) step
  let u i := m i - 3 * s
  have fst : Local D w R u := by
    intro i hi j hj step
    have le := rows i (mem_union_left _ hi) j (mem_union_left _ hj) step
    rw [score_split D w dis] at le
    have sub : (∑ k ∈ S.filter (D j), w k) ≤ s :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => (wp k).le
    unfold u
    linarith only [le,sub]
  let v i := max 0 (u i)
  have valid : Local D w R v := by
    intro i hi j hj step
    exact max_le (add_nonneg (wp j).le (mul_nonneg (by norm_num)
      (sum_nonneg fun k _ => by split <;> simp [(wp k).le]))) (fst i hi j hj step)
  have cross (i) (hi : i ∈ R) :
      score D w (R ∪ S) i + m i ≤ score D w R i + v i + 4 * s := by
    let H := S.filter (D i)
    have sub : H ⊆ S := filter_subset _ _
    rw [score_split D w dis]
    rcases H.eq_empty_or_nonempty with eq|ne
    · have le : m i - 3 * s ≤ v i := le_max_right ..
      change score D w R i + 3 * (∑ k ∈ H, w k) + m i ≤ _
      rw [eq,sum_empty]
      linarith only [le,ns]
    have lo (k) (hk : k ∈ H) :
        m i - 3 * (s - ∑ j ∈ H, w j) ≤ score D w H k := by
      have le := rows i (mem_union_left _ hi) k (mem_union_right _ (sub hk))
        (.inr (mem_filter.mp hk).2)
      rw [fixed k (sub hk)] at le
      exact sub_le_iff_le_add.mpr (le.trans (score_loss D wp sub k))
    have cap := (right H sub).bound wp ne lo
    have le : (∑ k ∈ H, w k) ≤ s :=
      sum_le_sum_of_subset_of_nonneg sub fun k _ _ => (wp k).le
    change score D w R i + 3 * (∑ k ∈ H, w k) + m i ≤ _
    linarith only [le, cap, show 0 ≤ v i from le_max_left ..]
  have sum : dot w R (score D w (R ∪ S)) + dot w R m ≤
      dot w R (score D w R) + dot w R v + (∑ i ∈ R, w i) * (4 * s) := by
    unfold dot
    rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i hi => by linarith only [mul_le_mul_of_nonneg_left (cross i hi) (wp i).le]
  have eq : dot w S (score D w (R ∪ S)) = dot w S (score D w S) :=
    sum_congr rfl fun i hi => by rw [fixed i hi]
  have a := left v valid
  have b := right S Subset.rfl m last
  unfold dot at a b eq sum ⊢
  unfold s at sum
  rw [sum_union dis, sum_union dis, sum_union dis]
  linarith only [a,b,eq,sum]

theorem average_cut (wp : ∀ i, 0 < w i) (down : ¬Across D S)
    (ih : ∀ U ⊂ S, Average D w U) : Average D w S := by
  unfold Across at down
  push Not at down
  obtain ⟨T,sub,ne,stop⟩ := down
  have small : S \ T ⊂ S := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    obtain ⟨j,hj⟩ := ne
    exact (mem_sdiff.mp (h (sub.1 hj))).2 hj
  have done := average_join wp sdiff_disjoint stop (ih _ small)
    (fun U hu => ih U (Finset.ssubset_of_subset_of_ssubset hu sub))
  rwa [sdiff_union_of_subset sub.1] at done

end
end LeanCH.DirectCapstone.LoadCollision
