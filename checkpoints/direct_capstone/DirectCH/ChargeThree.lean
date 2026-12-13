import checkpoints.direct_capstone.DirectCH.ChargeDual

/-! # A direct weighted transport target for the three-cycle bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Charge
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {X : V → V → ℝ} {K : ℝ}

open PathPrune TiedNeighborhoods

/-- A positive diagonal must be accompanied by strictly positive gain,
for every signed offset. No quantitative rate is needed. -/
def Escape (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ X : V → V → ℝ, Admissible X → (∀ i, 0 < score D X i i) →
    ∀ z : V → ℝ, ∃ j, 0 < gain D X z j

theorem Test.escape (test : Test D K) (nk : 0 ≤ K) : Escape D := by
  intro X pos diag z
  obtain ⟨i, j, h⟩ := test X pos z
  exact ⟨j, pos_of_mul_pos_right ((diag i).trans_le h) nk⟩

theorem Balance.escape [Nonempty V] (h : Balance D K) : Escape D := by
  apply h.test.escape
  obtain ⟨_, d, _, _, _, nd, total, _⟩ := h
  exact (sum_nonneg fun i _ => nd i).trans total.le

/-- Test the diagonal bound at the rank-one Gram matrix of the
strict equalizer. The column price wipes out every possible gain. -/
theorem Escape.excludes [Nonempty V] (test : Escape D) (first : ShiftFirst D 3) : False := by
  let w := forward D
  let X (i j : V) := w i * w j
  have pos (i) : 0 < w i := (forward_exact first i).1
  have eq (i j) : score D X i j = w j := by
    have e : selectorCost 3 D w i = 1 := by
      simpa [selectorCost, w] using (forward_exact first i).2
    change selectorCost 3 D (fun k => w j * w k) i = _
    rw [selectorCost_smul, e, mul_one]
  obtain ⟨j, h⟩ := test X (rank_one fun i => (pos i).le)
    (fun i => (pos i).trans_eq (eq i i).symm) w
  simp [gain, eq] at h

def Closed (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → (∃ i, 0 < w i) → ¬Base D w

def Through (n : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    IsQFree G 3 → ShortReturnComplete G 3 → StronglyConnected G → Prime G →
    Closed G → Closed (revAdj G) → Escape G ∨ Escape (revAdj G)

theorem Through.paid {n : ℕ} (test : Through n) : TestThrough n := by
  intro m hm le G _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases test m hm le G first.free sat first.strongly_connected first.prime
    (fun _ => first.no_nonzero_base_three)
    (fun _ => first.reverse.no_nonzero_base_three) with a | b
  · exact (a.excludes first).elim
  exact (b.excludes first.reverse).elim

end
end LeanCH.DirectCapstone.Charge

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_charge {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Charge.Through n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_path_payment hn hr hloop hmin hnr test.paid

end LeanCH.DirectCapstone
