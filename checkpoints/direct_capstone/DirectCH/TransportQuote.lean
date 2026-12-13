import checkpoints.direct_capstone.DirectCH.TransportFlow

/-! # Exact reweighting of an optimal reciprocal price pair -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α : Type*} {X : Finset α} {R : α → α → Prop}
    {a b h g : α → ℝ}

/-- A feasible pair paying the minimum cost. -/
structure Quote (R : α → α → Prop) (X : Finset α) (a b h g : α → ℝ) : Prop where
  hn : ∀ i, 0 ≤ h i
  gn : ∀ j, 0 ≤ g j
  link : ∀ i ∈ X, ∀ j ∈ X, R i j → 1 ≤ h i * g j
  best : Pays R X X a b ((∑ i ∈ X, a i * h i) + ∑ j ∈ X, b j * g j)

theorem quote_exists [DecidableEq α] (R : α → α → Prop) (X : Finset α)
    (pa : ∀ i, 0 < a i) (pb : ∀ j, 0 < b j) : ∃ h g, Quote R X a b h g := by
  obtain ⟨_, S⟩ := score_exists R X X pa pb
  have start : Covers R X X a b ((0 : ℝ) ^ 2) := by
    intro _ _ T _ _
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact sum_nonneg fun i _ => (pb i).le
  obtain ⟨h, g, hn, gn, _, link, eq⟩ := S.attained pa pb start
  exact ⟨h, g, hn, gn, link, eq.symm ▸ S.pays pa pb⟩

theorem Quote.swap (Q : Quote R X a b h g) : Quote (flip R) X b a g h := by
  refine ⟨Q.gn, Q.hn, fun i si j sj edge => ?_, ?_⟩
  · rw [mul_comm]; exact Q.link j sj i si edge
  intro f k fn kn link
  rw [add_comm, add_comm (∑ i ∈ X, b i * f i)]
  exact Q.best k f kn fn fun i si j sj edge => by rw [mul_comm]; exact link j sj i si edge

private lemma mix {h g u v t : ℝ} (x : ℝ) (gn : 0 ≤ g)
    (un : 0 ≤ u) (tn : 0 ≤ t) (hg : 1 ≤ h * g) (uv : 1 ≤ u * v) :
    1 ≤ ((1 - t * x) ^ 2 * h + t * x ^ 2 * u) * (g + t * v) := by
  have mid : 2 * ((1 - t * x) * x) ≤ (1 - t * x) ^ 2 * (h * v) + x ^ 2 * (u * g) := by
    have hp := pos_of_mul_pos_left (zero_lt_one.trans_le hg) gn
    have vp := pos_of_mul_pos_right (zero_lt_one.trans_le uv) un
    have p := one_le_mul_of_one_le_of_one_le hg uv
    apply le_of_mul_le_mul_left _ (mul_pos hp vp)
    linarith only [sq_nonneg ((1 - t * x) * (h * v) - x), mul_le_mul_of_nonneg_left p (sq_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (1 - t * x)),
    mul_le_mul_of_nonneg_left uv (sq_nonneg (t * x)), mul_le_mul_of_nonneg_left mid tn]

/-- For any signed multiplier on the left, the old optimum certifies
a lower bound for the new requests. No flow reconstruction is needed. -/
theorem Quote.reweight (Q : Quote R X a b h g) (x : α → ℝ) :
    Pays R X X (fun i => a i * x i ^ 2) b (2 * ∑ i ∈ X, a i * h i * x i) := by
  intro u v un vn link
  let L := 2 * ∑ i ∈ X, a i * h i * x i
  let B := (∑ i ∈ X, a i * x i ^ 2 * u i) + ∑ j ∈ X, b j * v j
  let C := ∑ i ∈ X, a i * h i * x i ^ 2
  have bound (t : ℝ) (pt : 0 < t) : L ≤ B + t * C := by
    have hyp := Q.best (fun i => (1 - t * x i) ^ 2 * h i + t * x i ^ 2 * u i) (fun j => g j + t * v j)
      (fun i => add_nonneg (mul_nonneg (sq_nonneg _) (Q.hn i))
        (mul_nonneg (mul_nonneg pt.le (sq_nonneg _)) (un i)))
      (fun j => add_nonneg (Q.gn j) (mul_nonneg pt.le (vn j)))
      (fun i si j sj ij => mix _ (Q.gn j) (un i) pt.le
        (Q.link i si j sj ij) (link i si j sj ij))
    have e (i) : a i * ((1 - t * x i) ^ 2 * h i + t * x i ^ 2 * u i) =
        a i * h i - 2 * t * (a i * h i * x i) + t ^ 2 * (a i * h i * x i ^ 2) + t * (a i * x i ^ 2 * u i) := by ring
    have f (j) : b j * (g j + t * v j) = b j * g j + t * (b j * v j) := by ring
    simp_rw [e, f, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hyp
    apply le_of_mul_le_mul_left _ pt
    unfold L B C
    linarith only [hyp]
  change L ≤ B
  by_contra! bad
  have pos : 0 < C := by linarith only [bad, bound 1 one_pos]
  have tp : 0 < (L - B) / (2 * C) := div_pos (sub_pos.mpr bad) (by positivity)
  linarith only [bad, bound _ tp, div_mul_cancel₀ (L - B) (show 2 * C ≠ 0 by positivity)]

theorem Quote.equal_cost (Q : Quote R X a b h g) :
    (∑ i ∈ X, a i * h i) = ∑ i ∈ X, b i * g i := by
  have l := Q.reweight (fun _ => 1) h g Q.hn Q.gn Q.link
  have r := Q.swap.reweight (fun _ => 1) g h Q.gn Q.hn Q.swap.link
  simp only [one_pow, mul_one] at l r
  linarith only [l, r]

/-- Two optima on the same positive requests agree at every active
index. The test changes a single multiplier. -/
theorem Quote.unique_left (Q : Quote R X a b h g) {u v : α → ℝ}
    (U : Quote R X a b u v) (pa : ∀ i, 0 < a i) {k : α} (hk : k ∈ X) :
    h k ≤ u k := by
  classical
  by_contra! lt
  let t := (h k - u k) / (u k + 1)
  have up := U.hn k
  have tp : 0 < t := div_pos (sub_pos.mpr lt) (by positivity)
  have eq : t * (u k + 1) = h k - u k := div_mul_cancel₀ _ (by positivity)
  let x (i : α) : ℝ := if i = k then 1 + t else 1
  have bound := Q.reweight x u v U.hn U.gn U.link
  have first (i) : a i * h i * x i = a i * h i + if i = k then t * (a i * h i) else 0 := by
    unfold x
    split <;> ring
  have other (i) : a i * x i ^ 2 * u i =
      a i * u i + if i = k then (2 * t + t ^ 2) * (a i * u i) else 0 := by
    unfold x
    split <;> ring
  simp_rw [first, other, sum_add_distrib] at bound
  rw [sum_ite_eq' _ _ _, sum_ite_eq' _ _ _, ite_eq_left hk, ite_eq_left hk] at bound
  have rev := U.best h g Q.hn Q.gn Q.link
  have z : 0 < a k * t ^ 2 * (u k + 2) := by have := pa k; positivity
  linarith only [bound, rev, Q.equal_cost, z, congrArg (fun y => 2 * a k * t * y) eq]

/-- Increasing left requests and decreasing right requests can only
lower the optimal left prices. -/
theorem Quote.antitone_left (Q : Quote R X a b h g) {u v c d : α → ℝ}
    (U : Quote R X c d u v) (pa : ∀ i, 0 < a i) (ac : ∀ i, a i ≤ c i)
    (db : ∀ i, d i ≤ b i) {k : α} (hk : k ∈ X) : u k ≤ h k := by
  let m (i) := max (h i) (u i)
  let n (i) := min (g i) (v i)
  have mn (i) : 0 ≤ m i := (Q.hn i).trans (le_max_left _ _)
  have nn (i) : 0 ≤ n i := le_min (Q.gn i) (U.gn i)
  have link (i) (hi : i ∈ X) (j) (hj : j ∈ X) (ij : R i j) : 1 ≤ m i * n j := by
    unfold n
    rcases le_total (g j) (v j) with e | e
    · rw [min_eq_left e]
      exact (Q.link i hi j hj ij).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Q.gn j))
    rw [min_eq_right e]
    exact (U.link i hi j hj ij).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (U.gn j))
  have z := U.best (fun i => min (h i) (u i)) (fun j => max (g j) (v j))
    (fun i => le_min (Q.hn i) (U.hn i)) (fun j => (Q.gn j).trans (le_max_left _ _))
    (fun i hi j hj ij => by
      rcases le_total (h i) (u i) with e | e
      · rw [min_eq_left e]
        exact (Q.link i hi j hj ij).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Q.hn i))
      rw [min_eq_right e]
      exact (U.link i hi j hj ij).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (U.hn i)))
  have l (i) (_ : i ∈ X) : a i * m i + c i * min (h i) (u i) ≤ a i * h i + c i * u i := by
    unfold m
    rcases le_total (h i) (u i) with e | e
    · rw [max_eq_right e, min_eq_left e]
      linarith only [mul_nonneg (sub_nonneg.mpr (ac i)) (sub_nonneg.mpr e)]
    rw [max_eq_left e, min_eq_right e]
  have r (i) (_ : i ∈ X) : b i * n i + d i * max (g i) (v i) ≤ b i * g i + d i * v i := by
    unfold n
    rcases le_total (g i) (v i) with e | e
    · rw [max_eq_right e, min_eq_left e]
    rw [max_eq_left e, min_eq_right e]
    linarith only [mul_nonneg (sub_nonneg.mpr (db i)) (sub_nonneg.mpr e)]
  have ls := sum_le_sum l
  have rs := sum_le_sum r
  simp only [sum_add_distrib] at ls rs
  have opt : Quote R X a b m n := by
    refine ⟨mn, nn, link, ?_⟩
    intro f k fn kn ok
    linarith only [ls, rs, z, Q.best f k fn kn ok]
  exact (le_max_right _ _).trans (opt.unique_left Q pa hk)

end
end LeanCH.DirectCapstone.SquareRate
