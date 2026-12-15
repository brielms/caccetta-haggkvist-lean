import checkpoints.ch3_through_47.IntegralRows

/-! # Unrestricted cycle bounds from the integral row test -/

set_option autoImplicit false
namespace LeanCH.CH3Through47
open Finset
open scoped Classical
noncomputable section

namespace RowRatio

/-- Orders covered by the integral row test using only `n` and the minimum
required degree `r ≥ ⌈n / 3⌉`. The last two clauses reflect rounding up `n / 3`. -/
def Covered (n : ℕ) : Prop :=
  n ≤ 47 ∨ (n % 3 = 2 ∧ n ≤ 83) ∨ (n % 3 = 1 ∧ n ≤ 121)

theorem small_order {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (small : Covered (Fintype.card V)) :
    3 * r < Fintype.card V := by
  rcases small with h | ⟨h, s⟩ | ⟨h, s⟩
  · exact through_forty_seven hf deg h
  · have le := through_twenty_eight hf (r := min r 28)
      (fun i => (min_le_left _ _).trans (deg i)) (min_le_right _ _)
    omega
  have le := through_forty_one hf (r := min r 41)
    (fun i => (min_le_left _ _).trans (deg i)) (min_le_right _ _)
  omega

end RowRatio

end
end LeanCH.CH3Through47

namespace LeanCH.CH3Through47
open RowRatio

/-- A variable rational test. Its local premise is purely arithmetic. -/
theorem literal_CH3_of_integer_ratio {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) {t : ℝ} (tp : 0 ≤ t)
    (child : ∀ m d : ℕ, 0 < m → m ≤ r →
      500000 * d + 171351 ≤ 171351 * m → t * m + d ≤ (m : ℝ))
    (gap : (1 + t ^ 2) * ((n : ℝ) - 1 - 2 * r) < 2 * t * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree loop bad k hk (h.trans hq)
  have no := order_bound free (ch_minOutdeg_to_finset_card deg) tp (rounded child)
  rw [Fintype.card_fin] at no
  exact gap.not_ge no

/-- Elementary certificate-free `CH(3)` for all `n ≤ 47`, plus `n ≤ 83` when
`n ≡ 2 (mod 3)` and `n ≤ 121` when `n ≡ 1 (mod 3)`. No hypothesis on indegrees
or regularity is required. -/
theorem literal_CH3_of_rounded_orders {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r) (h : Covered n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk t => ch_noCycle_to_isQFree loop bad k hk (t.trans hq)
  have no := small_order free (ch_minOutdeg_to_finset_card deg) (by simpa using h)
  rw [Fintype.card_fin] at no
  exact no.not_ge size

/-- Elementary certificate-free `CH(3)` through order `n ≤ 47`. -/
theorem literal_CH3_through_47 {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r) (small : n ≤ 47) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_rounded_orders hn hr loop deg size (.inl small)

end LeanCH.CH3Through47
