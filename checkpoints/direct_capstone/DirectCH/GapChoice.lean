import checkpoints.direct_capstone.DirectCH.GapThreshold
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # Mixing destinations using the signed interval test -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {I : Type} [Fintype I] [Nonempty I] {Z : Finset V} {s : V → ℝ}

omit [DecidableEq V] in
theorem mix_interval (R : I → V → ℝ) (pay : I → ℝ)
    (pick : ∀ y : V → ℝ, (∀ k ∈ Z, min 0 (s k) ≤ y k ∧ y k ≤ max 0 (s k)) →
      ∃ r, ∑ k ∈ Z, R r k * y k ≤ pay r) :
    ∃ p : I → ℝ, (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      ∑ k ∈ Z, max 0 ((∑ r, p r * R r k) * s k) ≤ ∑ r, p r * pay r := by
  let e (t : Finset V) (k : V) := if k ∈ t then s k else 0
  let M (r : I) (t : Finset V) := pay r - ∑ k ∈ Z, R r k * e t k
  have fair (x : Finset V → ℝ) (nn : ∀ t, 0 ≤ x t) (one : ∑ t, x t = 1) :
      ∃ r, 0 ≤ ∑ t, M r t * x t := by
    let y k := ∑ t, e t k * x t
    have box (k) (_ : k ∈ Z) : min 0 (s k) ≤ y k ∧ y k ≤ max 0 (s k) := by
      have low := sum_le_sum (s := univ) (f := fun t => min 0 (s k) * x t)
        (g := fun t => e t k * x t) (fun t _ => mul_le_mul_of_nonneg_right
          (by unfold e; split <;> simp) (nn t))
      have up := sum_le_sum (s := univ) (g := fun t => max 0 (s k) * x t)
        (f := fun t => e t k * x t) (fun t _ => mul_le_mul_of_nonneg_right
          (by unfold e; split <;> simp) (nn t))
      rw [← mul_sum,one,mul_one] at low
      rw [← mul_sum,one,mul_one] at up
      exact ⟨low,up⟩
    obtain ⟨r,ok⟩ := pick y box
    refine ⟨r,?_⟩
    simp only [M,sub_mul,sum_sub_distrib,← mul_sum,one,mul_one,sum_mul,mul_assoc]
    rw [sum_comm]
    simpa only [y,mul_sum] using sub_nonneg.mpr ok
  have test (x : Finset V → ℝ) (nn : ∀ t, 0 ≤ x t) :
      ∃ r, 0 ≤ ∑ t, M r t * x t := by
    rcases (sum_nonneg (s := univ) (fun t _ => nn t)).eq_or_lt with zero | pos
    · have z := (sum_eq_zero_iff_of_nonneg (fun t _ => nn t)).mp zero.symm
      exact ⟨Classical.arbitrary I,by simp [fun t => z t (mem_univ _)]⟩
    obtain ⟨r,h⟩ := fair (fun t => x t / ∑ u, x u) (fun t => div_nonneg (nn t) pos.le)
      (by rw [← sum_div, div_self pos.ne'])
    rw [show (∑ t, M r t * (x t / ∑ u, x u)) = (∑ t, M r t * x t) / ∑ u, x u by
      simp only [← mul_div_assoc,← sum_div],le_div_iff₀ pos,zero_mul] at h
    exact ⟨r,h⟩
  obtain ⟨p,np,one,ok⟩ := (Endpoint.minimax M).mp test
  let t := Z.filter fun k => 0 ≤ (∑ r, p r * R r k) * s k
  have le := ok t
  simp only [M,mul_sub,sum_sub_distrib,mul_sum,← mul_assoc] at le
  rw [sum_comm] at le
  refine ⟨p,np,one,le_trans (le_of_eq ?_) (sub_nonneg.mp le)⟩
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul]
  by_cases h : 0 ≤ (∑ r, p r * R r k) * s k
  · rw [max_eq_right h,show e t k = s k from ite_eq_left (mem_filter.mpr ⟨hk,h⟩)]
  rw [max_eq_left (le_of_not_ge h),show e t k = 0 from ite_eq_right
    (fun (hk' : k ∈ t) => h (mem_filter.mp hk').2),mul_zero]

variable {i : V} {b : V → ℝ}

lemma live_gap (L : Law D w w h) (i j : V) (ij : j ∈ outN D i) :
    ((rowSet (gaps D) i).filter (fun k => D j k)).Nonempty := by
  have t := (canonical L).cover i {j} (singleton_subset_iff.mpr ij)
  have eq : reached D i {j} = (rowSet (gaps D) i).filter (fun k => D j k) := by
    ext; simp [reach_mem,row_mem]
  rw [eq,sum_singleton] at t
  by_contra! bad
  rw [bad,sum_empty] at t
  exact (L.pw j).not_ge t

/-- The row test gives a single family of receipts paying all cut demands
with the prescribed bound on the signed loss. -/
theorem Tariff.row (H : Tariff D w a i s b) (L : Law D w w h) (na : ∀ j, 0 ≤ a j) :
    ∃ r : V → ℝ, (∀ k ∈ rowSet (gaps D) i, 0 ≤ r k) ∧
      (∑ k ∈ rowSet (gaps D) i, r k) = (∑ j ∈ outN D i, a j) ∧
      (∀ T ⊆ outN D i, (∑ j ∈ T, a j) ≤ ∑ k ∈ reached D i T, r k) ∧
      (∑ k ∈ rowSet (gaps D) i, max 0 ((r k - w k) * s k)) ≤
        ∑ k ∈ rowSet (gaps D) i, b k * |s k| := by
  let Z := rowSet (gaps D) i
  let O := outN D i
  let K j := Z.filter fun k => D j k
  let M := {f : V → V // ∀ j ∈ O, f j ∈ K j}
  have best (y : V → ℝ) : ∃ f : M, ∀ j ∈ O, ∀ k ∈ K j, y (f.val j) ≤ y k := by
    have localBest (j) : ∃ k, j ∈ O → k ∈ K j ∧ ∀ l ∈ K j, y k ≤ y l := by
      by_cases hj : j ∈ O
      · obtain ⟨k,hk,mn⟩ := exists_min_image (K j) y (live_gap L i j hj)
        exact ⟨k,fun _ => ⟨hk,mn⟩⟩
      exact ⟨i,fun h => (hj h).elim⟩
    choose f hf using localBest
    exact ⟨⟨f,fun j hj => (hf j hj).1⟩,fun j hj => (hf j hj).2⟩
  let _ : Nonempty M := ⟨(best 0).choose⟩
  let R (f : M) k := ∑ j ∈ O, if f.val j = k then a j else 0
  have test (f : M) (U : Finset V) (y : V → ℝ) :
      (∑ k ∈ U, R f k * y k) = ∑ j ∈ O, if f.val j ∈ U then a j * y (f.val j) else 0 := by
    simp only [R,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have mass (f : M) (U : Finset V) :
      (∑ k ∈ U, R f k) = ∑ j ∈ O, if f.val j ∈ U then a j else 0 := by
    simpa using test f U (fun _ => 1)
  have inside (f : M) (j) (hj : j ∈ O) : f.val j ∈ Z := (mem_filter.mp (f.property j hj)).1
  have pick (y : V → ℝ) (box : ∀ k ∈ Z, min 0 (s k) ≤ y k ∧ y k ≤ max 0 (s k)) :
      ∃ f : M, (∑ k ∈ Z, (R f k - w k) * y k) ≤ ∑ k ∈ Z, b k * |s k| := by
    obtain ⟨f,hf⟩ := best y
    refine ⟨f,?_⟩
    simp only [sub_mul,sum_sub_distrib,test]
    rw [sum_congr (s₂ := O) rfl (fun j hj => ite_eq_left (inside f j hj))]
    exact H.dual L.pw box (z := fun j => y (f.val j)) (fun j hj k hk e =>
      hf j hj k (mem_filter.mpr ⟨hk,e⟩))
  obtain ⟨p,np,one,ok⟩ := mix_interval (fun f k => R f k - w k)
    (fun _ => ∑ k ∈ Z, b k * |s k|) pick
  rw [← sum_mul,one,one_mul] at ok
  let r k := ∑ f, p f * R f k
  have calcSum (U : Finset V) :
      (∑ k ∈ U, r k) = ∑ f : M, p f * ∑ j ∈ O, if f.val j ∈ U then a j else 0 := by
    simp only [r,← mass,mul_sum]
    rw [sum_comm]
  refine ⟨r,fun k _ => sum_nonneg fun f _ => mul_nonneg (np f)
    (sum_nonneg fun j _ => by split <;> [exact na j; exact le_rfl]),?_,?_,?_⟩
  · rw [calcSum]
    calc
      _ = ∑ f, p f * ∑ j ∈ O, a j := sum_congr rfl fun f _ => congrArg (p f * ·)
        (sum_congr rfl fun j hj => ite_eq_left (inside f j hj))
      _ = _ := by rw [← sum_mul,one,one_mul]
  · intro T sub
    rw [calcSum]
    calc
      _ = ∑ f, p f * ∑ j ∈ T, a j := by rw [← sum_mul,one,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (np f)
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => na j)
        intro j hj
        have g := mem_filter.mp (f.property j (sub hj))
        exact mem_filter.mpr ⟨sub hj,reach_mem.mpr ⟨row_mem.mp g.1,j,hj,g.2⟩⟩
  · simpa only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul,r,Z] using ok

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
