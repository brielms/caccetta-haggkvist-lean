import checkpoints.direct_capstone.DirectCH.RectangleCover

/-! # Simultaneous rectangle prices through an initial segment of orders -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {q n : ℕ}

/-- At the first order where rectangle prices fail the very same
graph has a strict shifted violation. -/
theorem first (low : Below q (Fintype.card V)) (hf : IsQFree D q) (bad : ¬Pack D q) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧
      ∀ v, (∑ j, x j) < x v + (q : ℝ) * ∑ j ∈ outN D v, x j := by
  classical
  obtain ⟨I, _, _, S, T, p, x, ne, edge, pp, high, pos, win⟩ := failed bad
  have hit (v : V) : ∃ i, v ∈ S i := by
    by_contra! miss
    let U := univ.erase v
    have sub (i) : S i ⊆ U := fun a ha =>
      mem_erase.mpr ⟨fun e => miss i (e ▸ ha), mem_univ _⟩
    let _ : Nonempty U :=
      ((ne (Classical.arbitrary I)).mono (sub _)).to_subtype
    have lt : Fintype.card U < Fintype.card V := by
      rw [Fintype.card_coe]
      exact card_lt_univ_of_notMem (notMem_erase v univ)
    exact restrict_cover U sub ne edge p pp high
      (low U lt _ (isQFree_subtype hf (fun a => a ∈ U)))
  refine ⟨x, pos, fun v => ?_⟩
  obtain ⟨i, hi⟩ := hit v
  have single := singles low hf edge hit x (fun j => (pos j).le) win i v hi
  have b := win i
  rw [single, sum_singleton] at b
  have incl : T i ⊆ outN D v := fun j hj => mem_outN.mpr (edge i v hi j hj)
  exact b.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg incl (fun j _ _ => (pos j).le)) (Nat.cast_nonneg q)) _)

/-- No constant loss in the cutoff, order or self coefficient. -/
theorem below_iff (q n : ℕ) :
    Below q n ↔ ∀ m < n, ¬ShiftFailure q m := by
  constructor
  · intro low m hm bad
    obtain ⟨pos, G, _, hf, x, xp, high⟩ := bad
    let _ : Nonempty (Fin m) := ⟨⟨0, pos⟩⟩
    have h := low (Fin m) (by simpa using hm) (revAdj G) (isQFree_revAdj hf)
    apply h.blocks (fun i => {i}) (inN G) (fun i => singleton_nonempty i)
      (fun i a ha b hb => by rw [mem_singleton.mp ha]; exact (show G b i from mem_inN.mp hb))
      x (fun i => (xp i).le)
    intro v
    have g : 0 < ∑ i, gain q {v} (outN G v) i * x i := by
      rw [total_gain, sum_singleton, sub_pos]
      exact high v
    simpa only [gain, mem_outN, mem_inN, mem_singleton, eq_comm (a := v), mul_comm (x _)] using g
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro lt U _ _ _ card G free
      classical
      by_contra bad
      have prior : Below q (Fintype.card U) :=
        ih _ card (fun m hm => lt m (hm.trans card))
      obtain ⟨x, px, rows⟩ := first prior free bad
      exact lt _ card (shiftFailure free x px rows)

end
end LeanCH.DirectCapstone.Rectify
