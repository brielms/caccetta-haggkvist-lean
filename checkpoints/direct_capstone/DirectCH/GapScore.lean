import checkpoints.direct_capstone.DirectCH.GapAdapt

/-! # One best head for each system of gap and arc charges -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {t : V × V → ℝ} {z p : V → V → ℝ}

def below (D : V → V → Prop) [DecidableRel D] (t : V × V → ℝ) (z : V → V → ℝ) :=
  ∀ i, ∀ j ∈ outN D i, ∀ k ∈ rowSet (gaps D) i, D j k → z i j ≤ t (i,k)

def value (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (z : V → V → ℝ) (j : V) :=
  inLoad D w j - nonEdgeLoad D w j - ∑ i ∈ inN D j, w i * z i j

def base (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : V × V → ℝ) :=
  ∑ e ∈ gaps D, w e.1 * w e.2 * t e

/-- Given the prices, choose just one head. All the inequalities
are linear in the prices, including the comparisons on two-step paths. -/
def Responds (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) :=
  ∀ t, interval D h t → ∀ z, below D t z →
    ∃ j, gain D w w ≤ base D w t + (∑ k, w k) * value D w z j

theorem charge_add_base (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (p : V → V → ℝ) (t : V × V → ℝ) :
    charge D w p t + base D w t =
      pairing D w w (fun i k => p i k * t (i,k)) := by
  unfold charge base pairing
  rw [← sum_add_distrib,gapSum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by dsimp; ring

theorem value_sum (D : V → V → Prop) [DecidableRel D] (w a : V → ℝ)
    (z : V → V → ℝ) :
    (∑ j, a j * value D w z j) =
      gain D w a - ∑ i, w i * ∑ j ∈ outN D i, a j * z i j := by
  have eq := Concessions.linear_sum D w w a
  change gain D w a = _ at eq
  rw [eq]
  unfold value
  simp_rw [mul_sub (a _) (_ - _) (∑ _ ∈ _, _),sum_sub_distrib]
  congr 1
  simp only [inN,outN,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_left_comm]

theorem Route.value_le (P : Route D w a p) (pw : ∀ j, 0 < w j) (cmp : below D t z) :
    gain D w a - charge D w p t ≤ base D w t + ∑ j, a j * value D w z j := by
  have row (i : V) :
      (∑ j ∈ outN D i, a j * z i j) ≤
        ∑ k ∈ rowSet (gaps D) i, w k * (p i k * t (i,k)) := by
    have test := P.test pw i (fun k => -t (i,k)) (fun j => -z i j)
      (fun j ij k g jk => neg_le_neg (cmp i j ij k g jk))
    simpa only [mul_neg,sum_neg_distrib,neg_le_neg_iff] using test
  have pay : (∑ i, w i * ∑ j ∈ outN D i, a j * z i j) ≤
      pairing D w w (fun i k => p i k * t (i,k)) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (pw i).le
  rw [← charge_add_base] at pay
  rw [value_sum]
  linarith only [pay]

theorem responds_of_route [Nonempty V] (L : Law D w w h)
    (P : Route D w a p) (mass : (∑ j, a j) = ∑ j, w j)
    (win : gain D w w + penalty D w h p ≤ gain D w a) : Responds D w h := by
  intro t Y z cmp
  obtain ⟨j,_,mx⟩ := exists_max_image univ (value D w z) univ_nonempty
  refine ⟨j,?_⟩
  have high := sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (mx k (mem_univ _)) (P.nonneg k)
  rw [← sum_mul,mass] at high
  linarith only [P.value_le L.pw cmp,win,charge_bound L Y p,high]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
