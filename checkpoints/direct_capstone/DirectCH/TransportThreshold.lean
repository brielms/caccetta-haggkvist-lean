import checkpoints.direct_capstone.DirectCH.TransportCompare

/-! # Testing the limiting value by a single endpoint distribution -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
open UnitLoads
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} {w : V → ℝ}

omit [DecidableEq V] in
theorem Pair.ones (D : V → V → Prop) [DecidableRel D] (q : ℕ) :
    Pair D q (fun _ _ => 1) (fun _ _ => 1) :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ _ => zero_le_one, fun _ _ _ _ _ _ _ => by simp⟩

variable [Nonempty V]

theorem ceiling_exists (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) :
    (ceilings (feasible D q w)).Nonempty := by
  let p := loads D q w (fun _ _ => 1) (fun _ _ => 1)
  obtain ⟨i, _, le⟩ := exists_max_image univ p univ_nonempty
  exact ⟨p i, p, ⟨_, _, Pair.ones D q, rfl⟩, fun j => le j (mem_univ j)⟩

/-- Check a lower bound without iterating. At each separation it
suffices to certify a score against the same pair of budgets. -/
theorem lower {a b : V → ℝ} {d : ℕ → ℝ} (sp : ∀ i, 0 < allowance D q w i)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (some : ∃ i, 0 < a i + b i)
    (pay : ∀ t ∈ positions q, EndpointPays D q t a w w b (d t)) :
    (∑ t ∈ positions q, d t) / (charge (allowance D q w) a + charge (allowance D q w) b) ≤
      radius (feasible D q w) := by
  let s := allowance D q w
  let x : V ⊕ V → ℝ := Sum.elim (fun i => a i * s i) (fun i => b i * s i)
  have nn (i) : 0 ≤ x i := by
    cases i with
    | inl j => exact mul_nonneg (an j) (sp j).le
    | inr j => exact mul_nonneg (bn j) (sp j).le
  have tot : (∑ i, x i) = charge s a + charge s b := by rw [Fintype.sum_sum_type]; rfl
  have pos : 0 < charge s a + charge s b := by
    obtain ⟨j, jp⟩ := some
    rw [charge, charge, ← sum_add_distrib]
    simp_rw [← add_mul]
    exact sum_pos' (fun i _ => mul_nonneg (add_nonneg (an i) (bn i)) (sp i).le)
      ⟨j, mem_univ _, mul_pos jp (sp _)⟩
  have A : left D q w x = a := funext fun i => mul_div_cancel_right₀ _ (sp i).ne'
  have B : right D q w x = b := funext fun i => mul_div_cancel_right₀ _ (sp i).ne'
  apply le_csInf (ceiling_exists D q w)
  rintro c ⟨_, ⟨h, g, pair, rfl⟩, cap⟩
  have le := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (cap i) (nn i)
  rw [loads_cost, A, B, ← sum_mul, tot, mul_comm _ c] at le
  apply (div_le_iff₀ pos).mpr
  exact (sum_le_sum (s := positions q) fun t ht => pay t ht _ _
    (pair.hn t ht) (pair.gn t ht) (pair.link t ht)).trans le

theorem strict (P : ShiftFirst D q) (sat : ShortReturnComplete D q) :
    radius (feasible D q (weights D q)) < 1 := by
  obtain ⟨i, _, le⟩ := exists_max_image univ (allowance D q (weights D q)) univ_nonempty
  have bound := ceiling_of_first P sat (M := max 1 (allowance D q (weights D q) i))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (fun j => (le j (mem_univ _)).trans (le_max_right _ _))
  exact bound.trans_lt (sub_lt_self _ (one_div_pos.mpr
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))

end Joint

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate UnitLoads TiedNeighborhoods

/-- A static threshold on one completed stable first failure suffices.
The lower bound at one is open. -/
theorem literal_CH_of_joint_radius
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      1 ≤ Joint.radius (Joint.feasible D q (weights D q))) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, D, _, P, sat, best⟩ := stable_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (Joint.strict P sat).not_ge (test q m hm D P sat best P.prime P.split_heads P.reverse.split_heads)

end LeanCH.DirectCapstone
