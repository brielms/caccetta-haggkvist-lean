import checkpoints.direct_capstone.DirectCH.TransportOrbit

/-! # Multiplying all coordinates by the same round's prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
variable {I : Type*} [Fintype I] {P : (I → ℝ) → Prop} {x : ℕ → I → ℝ}

/-- Closure up to domination by the coordinatewise geometric mean. -/
def Closed (P : (I → ℝ) → Prop) : Prop :=
  ∀ p r, P p → P r → ∃ u, P u ∧ ∀ i, u i ^ 2 ≤ p i * r i

/-- At each step choose a feasible price vector minimizing the weighted
total and multiply all weights by those prices. -/
structure Run (P : (I → ℝ) → Prop) (x : ℕ → I → ℝ) : Prop where
  pos : ∀ n i, 0 < x n i
  next : ∀ n, ∃ p, P p ∧ ∀ i, x (n + 1) i = x n i * p i
  best : ∀ n p, P p → (∑ i, x (n + 1) i) ≤ ∑ i, x n i * p i

def total (x : ℕ → I → ℝ) (n : ℕ) := ∑ i, x n i
def ratio (x : ℕ → I → ℝ) (n : ℕ) := total x (n + 1) / total x n

omit [Fintype I] in
/-- A weighted Cauchy inequality that does not require denominators. -/
lemma sum_square {J : Type*} (S : Finset J) (u v z : J → ℝ)
    (un : ∀ i ∈ S, 0 ≤ u i) (vn : ∀ i ∈ S, 0 ≤ v i)
    (sq : ∀ i ∈ S, z i ^ 2 ≤ u i * v i) (zn : ∀ i ∈ S, 0 ≤ z i) :
    (∑ i ∈ S, z i) ^ 2 ≤ (∑ i ∈ S, u i) * ∑ i ∈ S, v i := by
  have le (i) (hi : i ∈ S) : z i ≤ √(u i) * √(v i) := by
    rw [← Real.sqrt_mul (un i hi), ← Real.sqrt_sq (zn i hi)]
    exact Real.sqrt_le_sqrt (sq i hi)
  have h := (pow_le_pow_left₀ (sum_nonneg zn) (sum_le_sum le) 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun i => √(u i)) (fun i => √(v i)))
  rwa [sum_congr rfl (fun i hi => Real.sq_sqrt (un i hi)),
    sum_congr rfl (fun i hi => Real.sq_sqrt (vn i hi))] at h

namespace Run
variable [Nonempty I] (U : Run P x)
include U

theorem positive (n : ℕ) : 0 < total x n :=
  sum_pos (fun i _ => U.pos n i) univ_nonempty

theorem ratio_pos (n : ℕ) : 0 < ratio x n := div_pos (U.positive _) (U.positive _)

theorem upper (n : ℕ) {p : I → ℝ} (pp : P p) {c : ℝ} (cap : ∀ i, p i ≤ c) :
    ratio x n ≤ c := by
  rw [ratio, div_le_iff₀ (U.positive _), mul_comm, total, total, sum_mul]
  exact (U.best n p pp).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (cap i) (U.pos n i).le)

theorem log_convex (cl : Closed P) (n : ℕ) :
    total x (n + 1) ^ 2 ≤ total x n * total x (n + 2) := by
  obtain ⟨p, pp, a⟩ := U.next n
  obtain ⟨r, pr, b⟩ := U.next (n + 1)
  obtain ⟨u, pu, low⟩ := cl p r pp pr
  have le : total x (n + 1) ≤ ∑ i, x n i * |u i| :=
    (U.best n u pu).trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_abs_self _) (U.pos _ _).le)
  apply (pow_le_pow_left₀ (U.positive _).le le 2).trans
  refine sum_square univ (x n) (x (n + 2)) _ (fun i _ => (U.pos _ _).le)
    (fun i _ => (U.pos _ _).le) (fun i _ => ?_)
    (fun i _ => mul_nonneg (U.pos _ _).le (abs_nonneg _))
  rw [mul_pow, sq_abs, show x (n + 2) i = _ from b i, a i]
  linarith only [mul_le_mul_of_nonneg_left (low i) (sq_nonneg (x n i))]

theorem monotone (cl : Closed P) : Monotone (ratio x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ratio, ratio, div_le_div_iff₀ (U.positive _) (U.positive _), ← sq, mul_comm (total x (n + 2))]
  exact U.log_convex cl n

omit [Nonempty I] in
/-- Compress a block of consecutive updates into one feasible price. -/
theorem compress (cl : Closed P) (k m : ℕ) :
    ∃ p, P p ∧ ∀ i, |p i| ^ (2 ^ k : ℕ) * x m i ≤ x (m + 2 ^ k) i := by
  induction k generalizing m with
  | zero =>
    obtain ⟨p, pp, a⟩ := U.next m
    refine ⟨p, pp, fun i => ?_⟩
    have pos := pos_of_mul_pos_right (show 0 < x m i * p i by rw [← a]; exact U.pos _ _) (U.pos _ _).le
    rw [pow_zero, pow_one, abs_of_pos pos, mul_comm, a]
  | succ k ih =>
    obtain ⟨p, pp, a⟩ := ih m
    obtain ⟨r, pr, b⟩ := ih (m + 2 ^ k)
    obtain ⟨u, pu, low⟩ := cl p r pp pr
    refine ⟨u, pu, fun i => ?_⟩
    have le : |u i| ^ 2 ≤ |r i| * |p i| := by
      rw [sq_abs, mul_comm, ← abs_mul]
      exact (low i).trans (le_abs_self _)
    rw [pow_succ', pow_mul, show m + 2 * 2 ^ k = m + 2 ^ k + 2 ^ k by omega]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) le _) (U.pos _ _).le)
    rw [mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (a i) (by positivity)).trans (b i)

end Run
end Joint

end
end LeanCH.DirectCapstone.SquareRate
