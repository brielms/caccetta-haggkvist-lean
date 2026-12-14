import checkpoints.direct_capstone.DirectCH.DiagonalPrices

/-! # A self-contained induction with variable discounts on the square diagonals -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

lemma small_of_cost {W Z Q d : ℝ} (tw : 2 * t ^ 2 ≤ 1) (tn : 0 ≤ t)
    (wp : 0 < W) (zn : 0 ≤ Z) (qn : 0 ≤ Q) (dn : 0 ≤ d)
    (a : (2 + 2 * t) * W * d + Q ≤ W ^ 2 + 2 * (W - d) * Z) :
    d ≤ (1 - t) * W + Z := by
  by_contra! no
  have gt := mul_lt_mul_of_pos_left no (show 0 < (2 + 2 * t) * W by positivity)
  linarith only [a, qn, gt, mul_nonneg dn zn, mul_nonneg (mul_nonneg tn wp.le) zn,
    mul_le_mul_of_nonneg_right tw (sq_nonneg W)]

omit [DecidableRel D] [Fintype V] [DecidableEq V] in
theorem Prices.restrict (p : Prices D w z t) (S : Finset V) :
    Prices (fun a b : S => D a b) (fun a => w a) (fun a => z a) t := by
  have lift (x y : S) (e : hasWalk (fun a b : S => D a b) 2 x y) : hasWalk D 2 x.val y.val := by
    obtain ⟨u,h,b,l,f⟩ := e
    change b = y at f
    subst b
    exact ⟨u.val,h,y.val,l,rfl⟩
  exact ⟨fun i => p.nn i,fun i => p.cap i,fun i j a b => p.link i j (lift i j a) (lift j i b)⟩

/-- This holds without regularity, at every order and for weights with zeros. -/
theorem priced_degree (p : Prices D w z t) (hf : IsQFree D 3)
    (nn : ∀ i, 0 ≤ w i) (tp : 0 ≤ t) (tw : 2 * t ^ 2 ≤ 1)
    (deg : ∀ i, r ≤ ∑ j ∈ outN D i, w j) :
    (2 + 2 * t) * (∑ i, w i) * r + (∑ i, w i ^ 2) ≤
      (∑ i, w i) ^ 2 + 2 * ((∑ i, w i) - r) * ∑ i, z i := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (U : Type) [Fintype U] [DecidableEq U], Fintype.card U = n →
      ∀ (E : U → U → Prop) [DecidableRel E] (u v : U → ℝ) (d : ℝ),
        Prices E u v t → IsQFree E 3 → (∀ i, 0 ≤ u i) → (∀ i, d ≤ ∑ j ∈ outN E i, u j) →
        (2 + 2 * t) * (∑ i, u i) * d + (∑ i, u i ^ 2) ≤
          (∑ i, u i) ^ 2 + 2 * ((∑ i, u i) - d) * ∑ i, v i from
    aux _ V rfl D w z r p hf nn deg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ card E _ u v d price free un low
    apply weighted_cost price free un tp low
    intro i S sub
    rcases S.eq_empty_or_nonempty with h | ne
    · subst S
      rw [sum_empty]
      exact add_nonneg (sum_nonneg fun j _ => un j) (sub_nonneg.mpr (low i))
    have smaller : Fintype.card S < n := by
      rw [Fintype.card_coe,← card]
      exact card_lt_univ_of_notMem (x := i) (fun h => isQFree_irrefl (by decide) free i (mem_outN.mp (sub h)))
    let R := fun a b : S => E a b
    have row (a : S) : (∑ j ∈ outN R a, u j.val) = ∑ j ∈ outN E a.val ∩ S, u j := by
      refine sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · exact fun j hj => mem_inter.mpr ⟨mem_outN.mpr (show R a j from mem_outN.mp hj),j.property⟩
      intro j hj
      obtain ⟨e,m⟩ := mem_inter.mp hj
      exact ⟨⟨j,m⟩,mem_outN.mpr (show E a j from mem_outN.mp e),rfl⟩
    obtain ⟨x,hx,minimal⟩ := exists_min_image S (fun x => ∑ j ∈ outN E x ∩ S, u j) ne
    let a := ∑ j ∈ outN E x ∩ S, u j
    have loc := ih _ smaller S rfl R (fun j => u j.val) (fun j => v j.val) a
      (price.restrict S) (isQFree_subtype free (· ∈ S)) (fun j => un j) (by
        intro j
        rw [row]
        exact minimal j j.property)
    rw [sum_coe_sort S u, sum_coe_sort S v] at loc
    have an : 0 ≤ a := sum_nonneg fun j _ => un j
    have vn : 0 ≤ ∑ j ∈ S, v j := sum_nonneg fun j _ => price.nn j
    have sn : 0 ≤ ∑ j ∈ S, u j := sum_nonneg fun j _ => un j
    have small : a ≤ (1 - t) * (∑ j ∈ S, u j) + ∑ j ∈ S, v j := by
      rcases sn.eq_or_lt with zero | pos
      · have bound : a ≤ ∑ j ∈ S, u j :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => un j)
        rw [← zero,mul_zero]
        linarith
      exact small_of_cost tw tp pos vn (sum_nonneg fun _ _ => sq_nonneg _) an loc
    simp only [middle,sum_sub_distrib,← mul_sum]
    unfold a at small
    linarith only [small,leave_mass free un sub hx,low x]

end
end LeanCH.DirectCapstone.DiagonalRepair
