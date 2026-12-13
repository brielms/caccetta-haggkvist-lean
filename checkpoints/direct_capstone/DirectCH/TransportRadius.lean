import checkpoints.direct_capstone.DirectCH.TransportLoads

/-! # The exact limiting constant on a completed first failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
open UnitLoads Filter Topology
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {w : V → ℝ} {h g : ℕ → V × V → ℝ}

omit [DecidableEq V] in
private lemma pair_of_quote {a b : V → ℝ} (Q : Priced D q true w a b h g) :
    Pair D q h g := by
  have z (t) (ht : t ∈ positions q) : Quote (partners D q t) (arrows D)
      (request a w) (request w b) (h t) (g t) := Q t ht
  exact ⟨fun t ht => (z t ht).hn, fun t ht => (z t ht).gn, fun t ht => (z t ht).link⟩

theorem optimal {x : V ⊕ V → ℝ}
    (Q : Priced D q true w (left D q w x) (right D q w x) h g) {p}
    (pp : feasible D q w p) :
    (∑ i, x i * loads D q w h g i) ≤ ∑ i, x i * p i := by
  obtain ⟨u, v, good, rfl⟩ := pp
  rw [loads_cost, loads_cost]
  refine sum_le_sum fun t ht => ?_
  have z := Q t ht
  simp only [↓reduceIte] at z
  exact z.best _ _ (good.hn t ht) (good.gn t ht) (good.link t ht)

variable [Nonempty V]

omit [Nonempty V] in
theorem start_of_live (wp : ∀ i, 0 < w i) (sp : ∀ i, 0 < allowance D q w i)
    (live : ∀ a b h g, Priced D q true w a b h g → ∀ i, 0 < loads D q w h g i)
    (m : V ⊕ V → ℝ) (mp : ∀ i, 0 < m i) :
    ∃ x, Run (feasible D q w) x ∧ x 0 = m := by
  let X := {a : V ⊕ V → ℝ // ∀ i, 0 < a i}
  have step (x : X) : ∃ y : X, (∃ p, feasible D q w p ∧ ∀ i, y.val i = x.val i * p i) ∧
      ∀ p, feasible D q w p → (∑ i, y.val i) ≤ ∑ i, x.val i * p i := by
    have ap (i) : 0 < left D q w x i := div_pos (x.property _) (sp i)
    have bp (i) : 0 < right D q w x i := div_pos (x.property _) (sp i)
    obtain ⟨u, v, Q⟩ := priced_exists D q wp ap bp
    let r := loads D q w u v
    have rp := live _ _ _ _ Q
    exact ⟨⟨fun i => x.val i * r i, fun i => mul_pos (x.property i) (rp i)⟩,
      ⟨r, ⟨u, v, pair_of_quote Q, rfl⟩, fun _ => rfl⟩, fun _ pp => optimal Q pp⟩
  choose f good using step
  let state : ℕ → X := Nat.rec (motive := fun _ => X) ⟨m, mp⟩ (fun _ y => f y)
  exact ⟨fun n => (state n).val, ⟨fun n => (state n).property,
    fun n => (good (state n)).1, fun n => (good (state n)).2⟩, rfl⟩

theorem start (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (m : V ⊕ V → ℝ) (mp : ∀ i, 0 < m i) :
    ∃ x, Run (feasible D q (weights D q)) x ∧ x 0 = m := by
  let w := weights D q
  have wp : ∀ i, 0 < w i := weights_positive P
  have eq (i) : w i + q * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := P.row_sum i
  have sp := allowance_pos P.free P.hq wp (fun i => by linarith only [eq i])
  apply start_of_live wp sp _ m mp
  intro a b u v Q i
  cases i with
  | inl j => exact div_pos (Q.positive P sat j) (sp j)
  | inr j => exact div_pos (Q.swap.positive P sat j) (sp j)

theorem ceiling_of_first (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {M : ℝ} (mp : 0 < M) (cap : ∀ i, allowance D q (weights D q) i ≤ M) :
    radius (feasible D q (weights D q)) ≤ 1 - 1 / M := by
  let w := weights D q
  let s := allowance D q w
  have wp : ∀ i, 0 < w i := weights_positive P
  have eq (i) : w i + q * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := P.row_sum i
  have sp : ∀ i, 0 < s i := allowance_pos P.free P.hq wp (fun i => by linarith only [eq i])
  obtain ⟨x, U, _⟩ := start P sat (fun _ => 1) (fun _ => one_pos)
  apply U.radius_le_of_bound (closed D q wp)
  intro n
  let a := left D q w (x n)
  let b := right D q w (x n)
  have ap (i) : 0 < a i := div_pos (U.pos n _) (sp i)
  have bp (i) : 0 < b i := div_pos (U.pos n _) (sp i)
  obtain ⟨h, g, Q⟩ := priced_exists D q wp ap bp
  have bound := U.best n _ (show feasible D q w (loads D q w h g)
    from ⟨_, _, pair_of_quote Q, rfl⟩)
  let d (t : ℕ) := (∑ e ∈ arrows D, request a w e * h t e) +
    ∑ e ∈ arrows D, request w b e * g t e
  have pay (t) (ht : t ∈ positions q) : EndpointPays D q t a w w b (d t) := by
    have z := Q t ht
    simp only [↓reduceIte] at z
    exact z.best
  have le := endpoint_slack P.free P.hq (fun i => (ap i).le) wp (fun i => (bp i).le) pay
  simp only [eq, mul_one] at le
  rw [loads_cost] at bound
  have sum : total x n = ∑ i, (a i + b i) * s i := by
    rw [total, Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change x n (.inl i) + x n (.inr i) =
      (x n (.inl i) / s i + x n (.inr i) / s i) * s i
    rw [add_mul, div_mul_cancel₀ _ (sp i).ne', div_mul_cancel₀ _ (sp i).ne']
  have small : (1 / M) * total x n ≤ ∑ i, (a i + b i) := by
    rw [sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [one_div, inv_mul_le_iff₀ mp, mul_comm M]
    exact mul_le_mul_of_nonneg_left (cap i) (add_pos (ap i) (bp i)).le
  change total x (n + 1) ≤ ∑ t ∈ positions q, d t at bound
  rw [ratio, div_le_iff₀ (U.positive n)]
  change _ ≤ ∑ i, (a i + b i) * s i at le
  linarith only [le, bound, sum, small]

end Joint

end
end LeanCH.DirectCapstone.SquareRate
