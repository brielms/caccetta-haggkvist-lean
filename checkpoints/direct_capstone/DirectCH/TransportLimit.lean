import checkpoints.direct_capstone.DirectCH.TransportJoint

/-! # The limiting ratio equals the least common bound on feasible prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
open Filter Topology
variable {I : Type*} [Fintype I] {P : (I → ℝ) → Prop} {x : ℕ → I → ℝ}

def ceilings (P : (I → ℝ) → Prop) : Set ℝ :=
  {c | ∃ p, P p ∧ ∀ i, p i ≤ c}

def radius (P : (I → ℝ) → Prop) : ℝ := sInf (ceilings P)

namespace Run
variable [Nonempty I] (U : Run P x)
include U

theorem has_ceiling : (ceilings P).Nonempty := by
  obtain ⟨p, pp, _⟩ := U.next 0
  obtain ⟨i, _, cap⟩ := exists_max_image univ p univ_nonempty
  exact ⟨p i, p, pp, fun j => cap j (mem_univ _)⟩

theorem ratio_le (n : ℕ) : ratio x n ≤ radius P := by
  refine le_csInf U.has_ceiling ?_
  rintro c ⟨p, pp, bound⟩
  exact U.upper n pp bound

theorem total_le {n : ℕ} {c : ℝ}
    (h : ∀ i < n, ratio x i ≤ c) : total x n ≤ c ^ n * total x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le := h n (by omega)
    have pos := (U.ratio_pos n).le.trans le
    rw [ratio, div_le_iff₀ (U.positive _)] at le
    rw [pow_succ', mul_assoc]
    exact le.trans (mul_le_mul_of_nonneg_left (ih (fun i l => h i (by omega))) pos)

/-- At a finite horizon N = 2^k, any multiplier whose Nth power
covers the initial weight imbalance gives an explicit upper bound. -/
theorem bracket (cl : Closed P) (k : ℕ) {r : ℝ} (rp : 0 < r)
    (large : ∀ i, total x 0 ≤ r ^ (2 ^ k : ℕ) * x 0 i) :
    r * ratio x (2 ^ k - 1) ∈ ceilings P := by
  let n := (2 ^ k : ℕ)
  have np : 0 < n := by unfold n; positivity
  let c := ratio x (n - 1)
  have cp : 0 < c := U.ratio_pos _
  obtain ⟨p, pp, low⟩ := U.compress cl k 0
  refine ⟨p, pp, fun i => ?_⟩
  have t : total x n ≤ c ^ n * total x 0 :=
    U.total_le (fun j hj => U.monotone cl (show j ≤ n - 1 by omega))
  have one : x n i ≤ total x n := single_le_sum (f := x n)
    (fun j _ => (U.pos _ j).le) (mem_univ i)
  have cmp : |p i| ^ n * x 0 i ≤ x n i := by simpa [n] using low i
  have high : |p i| ^ n ≤ (r * c) ^ n := by
    apply le_of_mul_le_mul_right _ (U.pos 0 i)
    rw [mul_comm r c, mul_pow, mul_assoc]
    exact ((cmp.trans one).trans t).trans (mul_le_mul_of_nonneg_left (large i) (by positivity))
  change p i ≤ r * c
  by_contra! no
  exact high.not_gt (pow_lt_pow_left₀ (no.trans_le (le_abs_self _)) (by positivity) np.ne')

theorem radius_le_of_bound (cl : Closed P) {c : ℝ} (h : ∀ n, ratio x n ≤ c) :
    radius P ≤ c := by
  by_contra! lt
  have cp := (U.ratio_pos 0).trans_le (h 0)
  let r := (radius P + c) / (2 * c)
  have rc : r * c = (radius P + c) / 2 := by unfold r; field_simp
  have large : 1 < r := by apply lt_of_mul_lt_mul_right _ cp.le; rw [rc]; linarith
  have rp := zero_lt_one.trans large
  obtain ⟨j, _, small⟩ := exists_min_image univ (x 0) univ_nonempty
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (total x 0 / x 0 j) large
  rw [div_lt_iff₀ (U.pos 0 j)] at hk
  have bound (i) : total x 0 ≤ r ^ (2 ^ k : ℕ) * x 0 i := by
    have le : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    exact hk.le.trans (mul_le_mul (pow_le_pow_right₀ large.le le)
      (small i (mem_univ i)) (U.pos 0 j).le (by positivity))
  have bdd : BddBelow (ceilings P) := by
    refine ⟨ratio x 0, ?_⟩
    rintro a ⟨u, pu, ucap⟩
    exact U.upper 0 pu ucap
  have b : radius P ≤ r * c :=
    (csInf_le bdd (U.bracket cl k rp bound)).trans (mul_le_mul_of_nonneg_left (h _) rp.le)
  linarith only [b, rc, lt]

theorem limit (cl : Closed P) :
    Tendsto (ratio x) atTop (𝓝 (radius P)) := by
  have bdd : BddAbove (Set.range (ratio x)) := by
    refine ⟨radius P, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact U.ratio_le n
  have eq : (⨆ n, ratio x n) = radius P :=
    le_antisymm (ciSup_le U.ratio_le) (U.radius_le_of_bound cl (fun n => le_ciSup bdd n))
  rw [← eq]
  exact tendsto_atTop_ciSup (U.monotone cl) bdd

end Run
end Joint

end
end LeanCH.DirectCapstone.SquareRate
