import checkpoints.direct_capstone.DirectCH.GapRepair
import checkpoints.direct_capstone.DirectCH.PriceSlices

/-! # Two families of cut inequalities for signed routing costs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


open PathPrune.ArcLayer

omit [Fintype V] [DecidableEq V] in
private lemma integrate {A B C : Finset V} {l m n : V → ℝ}
    (test : ∀ t : ℝ, 0 < t →
      (∑ k ∈ A.filter (fun k => t ≤ l k), w k) ≤
        (∑ k ∈ B.filter (fun k => t ≤ m k), a k) +
        (∑ k ∈ C.filter (fun k => t ≤ n k), v k)) :
    (∑ k ∈ A, w k * max (l k) 0) ≤
      (∑ k ∈ B, a k * max (m k) 0) + ∑ k ∈ C, v k * max (n k) 0 := by
  let vals (U : Finset V) (g : V → ℝ) := U.image fun j => max (g j) 0
  let S := insert 0 (vals A l ∪ vals B m ∪ vals C n)
  obtain ⟨L,e⟩ := scale_of S (by
    simp only [S,vals,mem_insert,mem_union,mem_image]
    rintro _ (rfl | ((⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩)) <;> simp)
  have lay (U : Finset V) (g u : V → ℝ) (s : vals U g ⊆ S) :
      (∑ j ∈ U, u j * max (g j) 0) =
      ∑ t : L.levels, L.value t * ∑ j ∈ U.filter (fun j => t.val ≤ g j), u j := by
    simp only [sum_filter,mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun j hj => ?_
    by_cases pos : 0 ≤ g j
    · have eq := L.at_price (max (g j) 0) (by rw [e]; exact s (mem_image_of_mem _ hj))
      rw [max_eq_left pos] at eq ⊢
      simpa only [mul_sum,mul_ite,ite_mul,mul_zero,zero_mul,mul_comm] using
        (congrArg (fun z => u j * z) eq.symm)
    have none (t : L.levels) : ¬t.val ≤ g j := by
      have h : 0 ≤ t.val := by
        rw [← L.at_price _ t.property]
        exact sum_nonneg fun r _ => by split <;> [exact L.nn _;exact le_rfl]
      exact fun le => pos (h.trans le)
    simp [max_eq_right (le_of_not_ge pos),none]
  rw [lay A l w (fun j hj => by simp [S,hj]),lay B m a (fun j hj => by simp [S,hj]),
    lay C n v (fun j hj => by simp [S,hj]),← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rcases lt_or_ge 0 t.val with ht|ht
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (test _ ht) (L.nn t)
  have z := L.at_price 0 (by rw [e]; exact mem_insert_self ..)
  have h := single_le_sum (f := fun r : L.levels => if r.val ≤ 0 then L.value r else 0)
    (fun r _ => by split <;> [exact L.nn _;exact le_rfl]) (mem_univ t)
  rw [ite_eq_left ht,z] at h
  simp [le_antisymm h (L.nn _)]

/-- At a positive threshold, negative signs ask for lower bounds on receipts
and positive signs ask for upper bounds. A token at k can be spent at
each threshold up to the magnitude of that sign. -/
structure Tariff (D : V → V → Prop) [DecidableRel D] (w a : V → ℝ)
    (i : V) (s b : V → ℝ) : Prop where
  nn : ∀ k ∈ rowSet (gaps D) i, 0 ≤ b k
  lower : ∀ t : ℝ, 0 < t → ∀ T ⊆ outN D i,
    (∑ k ∈ ((rowSet (gaps D) i).filter (fun k => t ≤ -s k)) \ reached D i T, w k) ≤
      (∑ j ∈ outN D i \ T, a j) +
        ∑ k ∈ (rowSet (gaps D) i).filter (fun k => t ≤ -s k), b k
  upper : ∀ t : ℝ, 0 < t → ∀ T ⊆ outN D i,
    (∀ k ∈ reached D i T, t ≤ s k) →
    (∑ j ∈ T, a j) ≤ (∑ k ∈ reached D i T, w k) +
      ∑ k ∈ (rowSet (gaps D) i).filter (fun k => t ≤ s k), b k

variable {i : V} {s b z : V → ℝ}

theorem Tariff.dual (H : Tariff D w a i s b) (pw : ∀ k, 0 < w k)
    (box : ∀ k ∈ rowSet (gaps D) i, min 0 (s k) ≤ y k ∧ y k ≤ max 0 (s k))
    (cmp : ∀ j ∈ outN D i, ∀ k ∈ rowSet (gaps D) i, D j k → z j ≤ y k) :
    (∑ j ∈ outN D i, a j * z j) - (∑ k ∈ rowSet (gaps D) i, w k * y k) ≤
      ∑ k ∈ rowSet (gaps D) i, b k * |s k| := by
  let O := outN D i
  let Z := rowSet (gaps D) i
  have hi (t : ℝ) (ht : 0 < t) :
      (∑ j ∈ O.filter (fun j => t ≤ z j), a j) ≤
        (∑ k ∈ Z.filter (fun k => t ≤ y k), w k) +
        ∑ k ∈ Z.filter (fun k => t ≤ s k), b k := by
    let T := O.filter fun j => t ≤ z j
    have inc : reached D i T ⊆ Z.filter (fun k => t ≤ y k) := by
      intro k hk
      obtain ⟨g,j,hj,e⟩ := reach_mem.mp hk
      obtain ⟨ij,hz⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨row_mem.mpr g,hz.trans (cmp j ij k (row_mem.mpr g) e)⟩
    refine (H.upper t ht T (filter_subset _ _) ?_).trans
      (add_le_add_left (sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => (pw k).le)) _)
    intro k hk
    obtain ⟨g,hy⟩ := mem_filter.mp (inc hk)
    exact (le_max_iff.mp (hy.trans (box k g).2)).resolve_left ht.not_ge
  have lo (t : ℝ) (ht : 0 < t) :
      (∑ k ∈ Z.filter (fun k => t ≤ -y k), w k) ≤
        (∑ j ∈ O.filter (fun j => t ≤ -z j), a j) +
        ∑ k ∈ Z.filter (fun k => t ≤ -s k), b k := by
    let T := O.filter fun j => ¬ t ≤ -z j
    have eq : O.filter (fun j => t ≤ -z j) = O \ T := by ext; simp [T]; tauto
    rw [eq]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (pw k).le))
      (H.lower t ht T (filter_subset _ _))
    intro k hk
    obtain ⟨g,hy⟩ := mem_filter.mp hk
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨g,?_⟩,?_⟩
    · have neg := (box k g).1
      rw [min_le_iff] at neg
      rcases neg with le|le <;> linarith only [ht,hy,le]
    intro r
    obtain ⟨_,j,hj,e⟩ := reach_mem.mp r
    obtain ⟨ij,hz⟩ := mem_filter.mp hj
    exact hz (hy.trans (neg_le_neg (cmp j ij k g e)))
  have pos := integrate hi
  have neg := integrate lo
  have part (U : Finset V) (u f : V → ℝ) :
      (∑ k ∈ U, u k * f k) = (∑ k ∈ U, u k * max (f k) 0) -
        ∑ k ∈ U, u k * max (-f k) 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub,max_zero_sub_max_neg_zero_eq_self]
  have abs (r : ℝ) : |r| = max r 0 + max (-r) 0 := by
    rcases le_total 0 r with h|h
    · simp [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    simp [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  rw [part _ a z,part _ w y]
  simp only [abs,mul_add,sum_add_distrib]
  change (∑ k ∈ O, _) - _ - ((∑ k ∈ Z, _) - _) ≤ _
  linarith only [pos,neg]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
