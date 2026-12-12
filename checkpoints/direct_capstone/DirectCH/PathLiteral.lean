import checkpoints.direct_capstone.DirectCH.PathBalance

/-! # A global bound on shortfalls for the literal conjecture

For a set of successors compare the number reached outside the whole
outgoing neighborhood with the size of the set. The excess due just
to the sizes of the two sides is free. A strict failure requires at
least half a unit of additional deficit per low vertex at order 3r.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

open SeymourCuts

def shortfalls (D : V → V → Prop) [DecidableRel D] (e : V → ℕ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, T.card ≤
    (reached D i T).card + ((outN D i).card - (holes D i).card + e i)

def lowRows (D : V → V → Prop) [DecidableRel D] :=
  univ.filter fun i => (outN D i).card ≤ (holes D i).card

theorem lowRows_eq (D : V → V → Prop) [DecidableRel D] :
    lowRows D = low D (fun _ => 1) := by
  ext i
  simp [lowRows, low, full]

theorem lowRows_nonempty [Nonempty V] (hf : IsQFree D 3) :
    (lowRows D).Nonempty := by
  obtain ⟨i, _, small⟩ := TiedNeighborhoods.ActiveInterval.reverse_witness
    (isQFree_revAdj hf) univ univ_nonempty (p := fun _ => 1) (fun _ _ => one_pos)
  rw [show TiedNeighborhoods.missing (revAdj D) univ i = holes D i by
    ext j; simp [holes, revAdj]] at small
  change (∑ _j ∈ outN D i, (1 : ℝ)) ≤ _ at small
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa using small⟩⟩

theorem shortfall_pressure (hf : IsQFree D 3) {r : ℕ}
    (hr : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    {e : V → ℕ} (cut : shortfalls D e) :
    (1 + 3 * r - Fintype.card V) * (lowRows D).card ≤ 2 * ∑ i, e i := by
  have more : Additional D (fun _ => 1) (fun i => e i) := by
    intro i T hT
    have hc := cut _ _ hT
    simp only [full, sum_const, nsmul_eq_mul, mul_one]
    by_cases h : (holes D i).card ≤ (outN D i).card
    · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast h : ((holes D i).card : ℝ) ≤
        (outN D i).card))]
      have k : (T.card : ℝ) ≤ (reached D i T).card +
          (((outN D i).card - (holes D i).card : ℕ) + (e i : ℝ)) := by exact_mod_cast hc
      rwa [Nat.cast_sub h] at k
    have le := le_of_not_ge h
    rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast le : ((outN D i).card : ℝ) ≤
      (holes D i).card)), zero_add]
    rw [Nat.sub_eq_zero_of_le le, zero_add] at hc
    exact_mod_cast hc
  have t := pressure hf (fun _ => zero_le_one) more
  rw [← lowRows_eq] at t
  have lowb (i) (_ : i ∈ lowRows D) :
      ((1 + 3 * r - Fintype.card V : ℕ) : ℝ) ≤ (1 : ℝ) * slack D (fun _ => 1) i := by
    have h : (r : ℝ) ≤ (outN D i).card := by exact_mod_cast hr i
    rw [Nat.cast_sub (size.trans (by omega))]
    simp only [slack, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have le := (sum_le_sum lowb).trans t
  simp only [sum_const, nsmul_eq_mul, budget, one_mul, mul_comm ((lowRows D).card : ℝ)] at le
  exact_mod_cast le

end
end LeanCH.DirectCapstone.PathPrune

namespace LeanCH.DirectCapstone
open Finset PathPrune

theorem literal_CH3_of_small_shortfall {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    {e : Fin n → ℕ} (cut : shortfalls (chAdj G n) e)
    (small : 2 * (∑ i, e i) < (1 + 3 * r - n) * (lowRows (chAdj G n)).card ∨
      (∑ i, e i) = 0) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  have lower := shortfall_pressure free (ch_minOutdeg_to_finset_card hmin) (by simpa using hnr) cut
  rw [Fintype.card_fin] at lower
  apply lower.not_gt
  rcases small with h | h
  · exact h
  rw [h, mul_zero]
  exact Nat.mul_pos (by omega) (card_pos.mpr (lowRows_nonempty free))

end LeanCH.DirectCapstone
