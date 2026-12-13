import checkpoints.direct_capstone.DirectCH.WheelCover
import checkpoints.direct_capstone.DirectCH.WheelBall

/-! # Bounding the union of all deficient sets at one scale -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

variable {k L d : ℕ}

theorem region (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (sp : SparseRows D d)
    (no : ¬ Packed D k) (pos : 0 < L) :
    ∃ U : Finset V, (U.card : ℝ) ≤ k * (60 * (L : ℝ) + 2 * d) + Fintype.card V * (d : ℝ) / L ∧
      ∀ T, Shortfall D r T → T.card ≤ L → T ⊆ U := by
  classical
  obtain ⟨F, few, good, hit⟩ := cover hf deg no L
  let B := univ.filter (fun i => (inN D i).card + L < r)
  let R (S : Finset V) := univ.filter fun y => y ∉ B ∧
    ∃ T, Shortfall D r T ∧ T.card ≤ L ∧ y ∈ T ∧ ∃ x ∈ S, x ∈ T
  have bound (S) (hs : S ∈ F) : (R S).card ≤ 60 * L + 2 * d := by
    have high (i) (hi : i ∈ R S) : r ≤ (inN D i).card + 3 * L := by
      have h := (mem_filter.mp hi).2.1
      simp only [B, mem_filter, mem_univ, true_and, not_lt] at h
      omega
    have close (i) (hi : i ∈ R S) (j) (hj : j ∈ R S) :
        (outN D i \ outN D j).card ≤ 3 * L := by
      obtain ⟨T, a, t, it, x, xs, xt⟩ := (mem_filter.mp hi).2.2
      obtain ⟨U, b, u, ju, y, ys, yu⟩ := (mem_filter.mp hj).2.2
      have ix := (a.near hf deg i it x xt).trans t
      have xy := ((good S hs).1.near hf deg x xs y ys).trans (good S hs).2
      have yj := (b.near hf deg y yu j ju).trans u
      have e := chain (outN D i) (outN D x) (outN D j)
      have f := chain (outN D x) (outN D y) (outN D j)
      omega
    have e := cluster_bound hf deg size sp (R S) close high
    omega
  refine ⟨F.biUnion R ∪ B, ?_, ?_⟩
  · have u : (F.biUnion R).card ≤ k * (60 * L + 2 * d) := by
      have m := sum_le_sum (s := F) bound
      rw [sum_const, smul_eq_mul] at m
      exact card_biUnion_le.trans (m.trans (Nat.mul_le_mul_right _ few))
    have low : (B.card : ℝ) ≤ Fintype.card V * (d : ℝ) / L := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast low_count (L := L) deg (fun i => (row_bounds hf deg size sp i).2)
    apply le_trans _ (add_le_add (by exact_mod_cast u :
      ((F.biUnion R).card : ℝ) ≤ (k : ℝ) * (60 * (L : ℝ) + 2 * d)) low)
    exact_mod_cast card_union_le (F.biUnion R) B
  intro T bad le y hy
  by_cases h : y ∈ B
  · exact mem_union_right _ h
  obtain ⟨S, hs, x, hx, tx⟩ := hit T bad le
  exact mem_union_left _ (mem_biUnion.mpr ⟨S, hs, mem_filter.mpr
    ⟨mem_univ _, h, T, bad, le, hy, x, hx, tx⟩⟩)

end
end LeanCH.DirectCapstone.Wheel
