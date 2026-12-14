import checkpoints.direct_capstone.DirectCH.SquareComparison
import checkpoints.direct_capstone.DirectCH.PriceCore

/-! # Seymour scores aggregated over an arbitrary partition -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
  {D : Fin m → Fin m → Prop} [DecidableRel D] {w : Fin m → ℝ}
  {c : Fin m → I} {K : I → I → ℝ}

def entry (D : Fin m → Fin m → Prop) [DecidableRel D] (v u : Fin m) : ℝ :=
  2 * (if D v u then 1 else 0) + (if D u v then 1 else 0) + (if u = v then 1 else 0) - 1

def part (c : Fin m → I) (w : Fin m → ℝ) (i : I) (v : Fin m) : ℝ :=
  if c v = i then w v else 0

def mass (c : Fin m → I) (w : Fin m → ℝ) (i : I) : ℝ := ∑ v, part c w i v

def score (D : Fin m → Fin m → Prop) [DecidableRel D]
    (c : Fin m → I) (w : Fin m → ℝ) (v : Fin m) (j : I) : ℝ :=
  ∑ u, entry D v u * part c w j u

def total (D : Fin m → Fin m → Prop) [DecidableRel D]
    (c : Fin m → I) (w : Fin m → ℝ) (i j : I) : ℝ :=
  ∑ v, part c w i v * score D c w v j

/-- One lower bound per ordered block pair. -/
def Lower (D : Fin m → Fin m → Prop) [DecidableRel D] (c : Fin m → I)
    (w : Fin m → ℝ) (K : I → I → ℝ) : Prop :=
  ∀ v j, K (c v) j ≤ mass c w (c v) * score D c w v j

lemma load_eq (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ) (v : Fin m) :
    (∑ u, entry D v u * w u) =
      2 * outLoad D w v + PriceCore.inLoad D w v + w v - ∑ u, w u := by
  simp [entry, outLoad, outN, PriceCore.inLoad, sum_filter, sub_mul, add_mul,
    ite_mul, sum_sub_distrib, sum_add_distrib, mul_sum, mul_ite]

lemma sum_score (D : Fin m → Fin m → Prop) [DecidableRel D] (c : Fin m → I)
    (w : Fin m → ℝ) (v : Fin m) (z : I → ℝ) :
    (∑ j, score D c w v j * z j) = ∑ u, entry D v u * (w u * z (c u)) := by
  simp only [score,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by simp [part,mul_ite,ite_mul,mul_assoc]

theorem Lower.dual [Nonempty I] (lo : Lower D c w K)
    (hm : 1 ≤ m) (free : IsQFree D 3) (nn : ∀ v, 0 ≤ w v) :
    ∃ a, Dual K a := by
  apply dual_exists
  intro z hz
  obtain ⟨v,h⟩ := PriceCore.weighted_snc_threeFree hm free
    (fun u => w u * z (c u)) (fun u => mul_nonneg (nn u) (hz _))
  have nnm : 0 ≤ mass c w (c v) := sum_nonneg fun u _ => by
    unfold part
    split <;> simp [nn]
  refine ⟨c v, le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (lo v j) (hz j)) ?_⟩
  simp only [mul_assoc, ← mul_sum, sum_score, load_eq]
  exact mul_nonpos_of_nonneg_of_nonpos nnm (sub_nonpos.mpr h)

lemma drift_entry (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ) (v : Fin m) :
    (∑ u, (2 * entry D v u - entry D u v) * w u) =
      3 * outLoad D w v + w v - ∑ u, w u := by
  have h (u) : 2 * entry D v u - entry D u v =
      3 * (if D v u then (1 : ℝ) else 0) + (if u = v then 1 else 0) - 1 := by
    unfold entry
    simp only [eq_comm (a := v) (b := u)]
    ring
  simp [h, outLoad, outN, sum_filter, sub_mul, add_mul,
    ite_mul, sum_sub_distrib, sum_add_distrib, mul_sum, mul_ite]

theorem drift_total (D : Fin m → Fin m → Prop) [DecidableRel D] (c : Fin m → I)
    (w : Fin m → ℝ) (i : I) :
    drift (total D c w) i =
      ∑ v, part c w i v * (3 * outLoad D w v + w v - ∑ u, w u) := by
  have row : (∑ j, total D c w i j) =
      ∑ v, part c w i v * ∑ u, entry D v u * w u := by
    unfold total
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    exact congrArg (part c w i v * ·) (by simpa using sum_score D c w v (fun _ => 1))
  have col : (∑ j, total D c w j i) =
      ∑ v, part c w i v * ∑ u, entry D u v * w u := by
    unfold total
    rw [sum_comm]
    simp only [← sum_mul, show ∀ u, (∑ j, part c w j u) = w u by intro u; simp [part]]
    simp only [score,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  simp only [drift, sum_sub_distrib, ← mul_sum, row, col, ← drift_entry]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

end
end LeanCH.DirectCapstone.SquareLift
