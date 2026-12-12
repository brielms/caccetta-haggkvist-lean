import checkpoints.direct_capstone.DirectCH.TransportOptimum

/-! # A certified obstruction from an independent set of arcs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α : Type*} [DecidableEq α] {X Y U W : Finset α}
    {a b : α → ℝ} {R : α → α → Prop} {r s d : ℝ}

/-- A low price on a set and twice unit price on all of its partners. -/
theorem Pays.loss_cut (pay : Pays R X X a a d) (ux : U ⊆ X) (wx : W ⊆ X)
    (dis : Disjoint U W)
    (sym : ∀ i ∈ X, ∀ j ∈ X, R i j → R j i)
    (close : ClosedCut R X U W) :
    (∑ i ∈ U, a i) - 2 * (∑ i ∈ W, a i) ≤ 2 * (∑ i ∈ X, a i) - d := by
  let h (i : α) : ℝ := 1 - (if i ∈ U then 1 / 2 else 0) + (if i ∈ W then 1 else 0)
  have nn (i) : 0 ≤ h i := by unfold h; split_ifs <;> norm_num
  have pair (i) (ix : i ∈ X) (j) (jx : j ∈ X) (e : R i j) : 1 ≤ h i * h j := by
    by_cases iu : i ∈ U
    · have jw := close i iu j jx e
      norm_num [h, iu, jw, disjoint_left.mp dis iu, disjoint_left.mp dis.symm jw]
    by_cases ju : j ∈ U
    · have iw := close j ju i ix (sym i ix j jx e)
      norm_num [h, iw, ju, iu, disjoint_left.mp dis ju]
    have ge (k) (out : k ∉ U) : 1 ≤ h k := by
      unfold h
      rw [ite_eq_right out]
      split <;> norm_num
    exact one_le_mul_of_one_le_of_one_le (ge i iu) (ge j ju)
  have eq : (∑ i ∈ X, a i * h i) =
      (∑ i ∈ X, a i) - (∑ i ∈ U, a i) / 2 + ∑ i ∈ W, a i := by
    have us : X.filter (· ∈ U) = U := by ext; simp; grind
    have ws : X.filter (· ∈ W) = W := by ext; simp; grind
    have term (i) : a i * h i =
        a i - (if i ∈ U then a i / 2 else 0) + (if i ∈ W then a i else 0) := by
      unfold h
      split_ifs <;> ring
    simp_rw [term, sum_add_distrib, sum_sub_distrib, ← sum_filter, us, ws, ← sum_div]
  linarith only [pay h h nn nn pair, eq]

omit [DecidableEq α] in
theorem Pays.cap (pay : Pays R X X a a d) : d ≤ 2 * ∑ i ∈ X, a i := by
  have p := pay (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (fun _ _ _ _ _ => by norm_num)
  simpa only [mul_one, two_mul] using p

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

omit [DecidableEq V] in
theorem Earns.square_cut {d : ℝ} {S T : Finset (V × V)}
    (pay : Earns D 3 1 u v d) (ss : S ⊆ arrows D) (ts : T ⊆ arrows D)
    (dis : Disjoint S T)
    (close : ∀ e ∈ S, ∀ z ∈ arrows D, D e.2 z.1 → D z.2 e.1 → z ∈ T) :
    crossMass u v S - 2 * crossMass u v T ≤ 2 * crossMass u v (arrows D) - d := by
  classical
  refine Pays.loss_cut pay ss ts dis (fun _ _ _ _ p => p.symm) ?_
  intro e es z za rel
  obtain ⟨⟨k, jk, hk⟩, ⟨i, li, hi⟩⟩ := rel
  change k = z.1 at hk
  change i = e.1 at hi
  exact close e es z za (hk ▸ jk) (hi ▸ li)

end
end LeanCH.DirectCapstone.SquareRate
