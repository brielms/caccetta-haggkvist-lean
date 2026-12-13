import checkpoints.direct_capstone.DirectCH.PoolDual
import checkpoints.direct_capstone.DirectCH.PoolDeletion

/-! # Contractions against the terminal price bound at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Pool
open UnitLoads CrossCut
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {h g : V → V → ℝ} {S T R : Finset V} {i : V}

/-- A terminal part of the cheap set consumes space in every rectangle
that includes it. Keep the rest of the rectangle as well. -/
theorem terminal_reserve [Nonempty V] (P : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (H : CutPrices D (weights D 3) h g)
    (ne : T.Nonempty) (sub : T ⊆ rowSet (cheap (arrows D) h) i)
    (sink : ∀ x ∈ T, ∀ y ∈ rowSet (cheap (arrows D) h) i, D x y → y ∈ T)
    (many : 2 ≤ S.card) (inc : T ⊆ R) (rect : ∀ x ∈ S, ∀ y ∈ R, D x y) :
    let w := weights D 3
    1 ≤ 2 * (R.card : ℝ) * ((∑ j, w j) - (∑ j ∈ S, w j) -
      3 * (∑ j ∈ R \ T, w j) - 3 * w i - 9 * lost (arrows D) w h i - 2) := by
  intro w
  have lo := (H.terminal P sat ne sub sink).1
  have hi := quantitative P many (ne.mono inc) rect
  change 1 ≤ ((3 : ℕ) - (1 : ℝ)) * (R.card : ℝ) *
    ((∑ j, w j) - (∑ j ∈ S, w j) - (3 : ℕ) * (∑ j ∈ R, w j) - ((3 : ℕ) - (1 : ℝ))) at hi
  norm_num at hi
  rw [sum_sdiff_eq_sub inc]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [lo]

/-- Two alternative ways to exclude a price pair. The second allows
any nonnegative mixture of columns, in either orientation. -/
def Repair (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) : Prop :=
  let w := weights D 3
  (∃ (i : V) (S T R : Finset V), T.Nonempty ∧ T ⊆ rowSet (cheap (arrows D) h) i ∧
    (∀ x ∈ T, ∀ y ∈ rowSet (cheap (arrows D) h) i, D x y → y ∈ T) ∧
    2 ≤ S.card ∧ T ⊆ R ∧ (∀ x ∈ S, ∀ y ∈ R, D x y) ∧
    2 * (R.card : ℝ) * ((∑ j, w j) - (∑ j ∈ S, w j) -
      3 * (∑ j ∈ R \ T, w j) - 3 * w i - 9 * lost (arrows D) w h i - 2) < 1) ∨
  ∃ k, k < Fintype.card V ∧ ∃ f : V → Fin k, Function.Surjective f ∧
    ∃ E : V → V → Prop, (E = D ∨ E = revAdj D) ∧
      ∃ z : V → ℝ, (∀ i, (∑ j, z j) ≤ z i + 3 * ∑ j ∈ outN E i, z j) ∧
        ∀ a : Large f, deficit E 3 f a z < 0

theorem Repair.excludes [Nonempty V] (test : Repair D h) (P : ShiftFirst D 3)
    (sat : ShortReturnComplete D 3) (H : CutPrices D (weights D 3) h g) : False := by
  rcases test with ⟨i, S, T, R, ne, sub, sink, many, inc, rect, bad⟩ |
    ⟨k, sm, f, onto, E, side, z, weak, win⟩
  · exact (terminal_reserve P sat H ne sub sink many inc rect).not_gt bad
  have low : Fintype.card (Fin k) < Fintype.card V := by simpa using sm
  have step (B : V → V → Prop) [DecidableRel B] (F : ShiftFirst B 3) (eq : E = B) : False := by
    apply weak_exclude F onto low z
    · intro i
      rw [shiftMat_load]
      have same : outN B i = outN E i := by ext; simp [mem_outN, eq]
      rw [same]
      exact sub_nonneg.mpr (by simpa using weak i)
    · exact eq ▸ win
  exact side.elim (step D P) (step (revAdj D) P.reverse)

/-- Open construction problem on the actual common-pivot instances. -/
def RepairThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 →
    let w := weights G 3
    FirstBand G w → ∀ h g, CutPrices G w h g → UnderBudget G w h g →
      LinearLink G w h g → ProductLink G h g →
      (∃ i, 0 < lost (arrows G) w h i ∧ 0 < lost (flipSet (arrows G)) w g i) → Repair G h

theorem RepairThrough.restrict {n : ℕ} (test : RepairThrough n) : NoPairThrough n := by
  intro m hm le G _ P sat w band h g cut under lin prod shared
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (test m hm le G P sat band h g cut under lin prod shared).excludes P sat cut

end Pool
end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_pool {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : SquareRate.Pool.RepairThrough n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_cut_prices hn hr hloop hmin hnr test.restrict

end LeanCH.DirectCapstone
