import checkpoints.direct_capstone.DirectCH.PathClose

/-! # Testing the path inequality only on least shifted failures

At cutoff three choose a saturated graph of minimum order. The two
price vectors are the row and column sums of its shifted inverse.
It suffices to cover the row cost in either orientation.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

open UnitLoads

private theorem prior_three {m : ℕ} (least : ∀ l < m, ¬ShiftFailure 3 l) : Prior 3 m := by
  intro k l order bad
  rcases order with lt | ⟨rfl, lt⟩
  · have hk := bad.1
    have fail : ∃ t, Failure k t := ⟨l, bad⟩
    classical
    let t := Nat.find fail
    have prev : Prior k t := by
      intro j b ord h
      have hj := h.1
      rcases ord with less | ⟨rfl, small⟩
      · omega
      exact Nat.find_min fail small h
    obtain ⟨_, ht, G, _, free, p, pos, fits⟩ := (show Failure k t from Nat.find_spec fail)
    let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    have first : First G k p := ⟨hk, free, by simpa using prev, pos, fits⟩
    exact lt.not_ge first.cutoff
  exact least _ lt bad.shift

theorem first_three {n : ℕ} (bad : ShiftFailure 3 n) :
    ∃ m, 0 < m ∧ m ≤ n ∧ ∃ (G : Fin m → Fin m → Prop) (_ : DecidableRel G),
      ShiftFirst G 3 ∧ ShortReturnComplete G 3 := by
  classical
  have some : ∃ m, ShiftFailure 3 m := ⟨n, bad⟩
  let m := Nat.find some
  have least (l) (h : l < m) := Nat.find_min some h
  obtain ⟨hm, D, _, hf, z, pos, rows⟩ := (show ShiftFailure 3 m from Nat.find_spec some)
  obtain ⟨G, sub, fg, sat⟩ := exists_shortReturnComplete D hf
  refine ⟨m, hm, Nat.find_min' some bad, G, inferInstance,
    ⟨le_rfl, fg, by simpa using prior_three least, by simpa using least, z, pos, ?_⟩, sat⟩
  intro i
  have inc : outN D i ⊆ outN G i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
  exact (rows i).trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => (pos j).le)) (Nat.cast_nonneg _)) _)

/-- It suffices to cover the cost in one of the orientations. -/
def TestThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 →
      Paid G (forward G) ∨ Paid (revAdj G) (forward (revAdj G))

theorem TestThrough.no_shift {n : ℕ} (test : TestThrough n) : ¬ShiftFailure 3 n := by
  intro fail
  obtain ⟨m, hm, le, G, _, first, sat⟩ := first_three fail
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases test m hm le G first sat with h | h
  · exact no_payment first h
  exact no_payment first.reverse h

end
end LeanCH.DirectCapstone.PathPrune

namespace LeanCH.DirectCapstone
open Finset PathPrune

theorem literal_CH3_of_path_payment {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : TestThrough n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  refine test.no_shift ⟨hn, chAdj G n, inferInstance, free, fun _ => 1, fun _ => one_pos, ?_⟩
  intro i
  have lt : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have h := ch_minOutdeg_to_finset_card hmin i
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast lt

end LeanCH.DirectCapstone
