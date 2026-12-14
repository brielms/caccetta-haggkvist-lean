import checkpoints.direct_capstone.DirectCH.PotentialFlow

/-! # Consecutive links with unrestricted endpoint distributions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {k : ℕ}

/-- Number the links by remaining length. Link t goes from p (t+1) to p t.
The only requirement on p k is positive mass. -/
structure Links (D : V → V → Prop) (k : ℕ) where
  p : ℕ → V → ℝ
  f : ℕ → V → V → ℝ
  pos : 0 < ∑ u, p k u
  nn : ∀ t < k, ∀ u v, 0 ≤ f t u v
  along : ∀ t < k, ∀ u v, ¬D u v → f t u v = 0
  source : ∀ t < k, ∀ u, ∑ v, f t u v = p (t + 1) u
  target : ∀ t < k, ∀ v, ∑ u, f t u v = p t v

def Links.arc (L : Links D k) (u v : V) := ∑ t ∈ range k, L.f t u v

def OpenDual (D : V → V → Prop) [DecidableRel D] (k : ℕ) : Prop :=
  ∃ L : Links D k, Pays D L.arc

/-- Bellman lower bounds obstruct every family of compatible couplings.
The separation only uses the original graph and its four-state arc scores. -/
theorem no_open_dual (hf : IsQFree D 3) (hk : 0 < k)
    (w : V → ℤ) (h : ℕ → V → ℤ) (nn : ∀ i, 0 ≤ w i)
    (zero : ∀ i, h 0 i = 0) (last : ∀ i, 1 ≤ h k i)
    (step : ∀ t < k, ∀ i j, D i j → h (t + 1) i ≤ bill D w i j + h t j) :
    ¬ OpenDual D k := by
  rintro ⟨L,paid⟩
  let W (i : V) : ℝ := w i
  let H (t : ℕ) (i : V) : ℝ := h t i
  let B (t : ℕ) := ∑ i, L.p t i * H t i
  let C (t : ℕ) := ∑ i, ∑ j, L.f t i j * psi2Weight D W i j
  have bound (t : ℕ) (ht : t < k) : B (t + 1) - B t ≤ C t := by
    have out : B (t + 1) = ∑ i, ∑ j, L.f t i j * H (t + 1) i := by
      simp only [B, ← sum_mul,L.source t ht]
    have inn : B t = ∑ i, ∑ j, L.f t i j * H t j := by
      rw [sum_comm]
      simp only [B, ← sum_mul,L.target t ht]
    rw [out,inn,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases ij : D i j
    · rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (L.nn t ht i j)
      unfold H W
      rw [← bill_real]
      exact_mod_cast (sub_le_iff_le_add.mpr (step t ht i j ij))
    simp [L.along t ht i j ij]
  have telescope := sum_le_sum (s := range k) (fun t ht => bound t (mem_range.mp ht))
  rw [sum_range_sub B, show B 0 = 0 by simp [B,H,zero],sub_zero] at telescope
  have eq : (∑ t ∈ range k, C t) = ∑ i, ∑ j, L.arc i j * psi2Weight D W i j := by
    unfold C
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [Links.arc,sum_mul]
  have good : 0 < B k := by
    apply L.pos.trans_le
    refine sum_le_sum fun i _ => le_mul_of_one_le_right ?_ ?_
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [← L.source t (by omega)]
      exact sum_nonneg fun j _ => L.nn t (by omega) i j
    unfold H
    exact_mod_cast last i
  exact good.not_ge (telescope.trans (eq.le.trans
    (paid.test hf W fun i => by unfold W; exact_mod_cast nn i)))

theorem OpenDual.forget (hk : 0 < k) (ok : OpenDual D k) : Psi2AutomatonDual D := by
  intro _
  obtain ⟨L,h⟩ := ok
  refine ⟨L.arc,fun i j => sum_nonneg fun t ht => L.nn t (mem_range.mp ht) i j,
    fun i j off => sum_eq_zero fun t ht => L.along t (mem_range.mp ht) i j off,?_,h⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine L.pos.trans_le (sum_le_sum fun i _ => ?_)
  rw [← L.source t (by omega)]
  exact sum_le_sum fun j _ => single_le_sum (f := fun s => L.f s i j)
    (fun s hs => L.nn s (mem_range.mp hs) i j) (mem_range.mpr (by omega))

end
end LeanCH.DirectCapstone.SquareLift
