import checkpoints.direct_capstone.DirectCH.SquareFamily

/-! # Directed square counts for literal CH at cutoff three

Choose exactly r outgoing arcs at each vertex and apply the weighted
count to the constant prices 1/r. Every ordered opposite pair used by
a square stays nonadjacent when the unused arcs are restored.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

namespace UnitLoads.SquareCount
variable {V : Type*} [Fintype V] [DecidableEq V] {D E : V → V → Prop}
    [DecidableRel D] [DecidableRel E] {r : ℕ}

/-- Number of directed four-step returns with a specified starting
position. A directed square contributes four on a 3-free graph. -/
def fourReturns (D : V → V → Prop) [DecidableRel D] : ℕ :=
  ∑ x, ∑ y, (bank D x y).card * (bank D y x).card

lemma bank_mono (sub : ∀ i j, E i j → D i j) (x y : V) : bank E x y ⊆ bank D x y :=
  fun _ h => mem_bank.mpr ⟨sub _ _ (mem_bank.mp h).1, sub _ _ (mem_bank.mp h).2⟩

lemma moves_mono (sub : ∀ i j, E i j → D i j) (p : V × V) : moves E p ⊆ moves D p :=
  union_subset_union (product_subset_product (bank_mono sub _ _) (bank_mono sub _ _))
    (product_subset_product (bank_mono sub _ _) (bank_mono sub _ _))

private lemma weighted_returns (D : V → V → Prop) [DecidableRel D] (hr : 0 < r) :
    squares D (fun _ => 1 / (r : ℝ)) * (r : ℝ) ^ 4 ≤ fourReturns D := by
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold squares fourReturns
  simp only [sum_mul, Nat.cast_sum, Nat.cast_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_sum]
  simp only [mul_sum, sum_mul]
  refine le_trans (sum_le_sum (g := fun y =>
      ((bank D x y).card : ℝ) * ((bank D y x).card : ℝ)) (fun y _ => ?_))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  simp only [mass, sum_const, nsmul_eq_mul]
  field_simp
  exact le_rfl

/-- An arbitrary order version on the original graph. Along with the
four-step count it gives a family in which every pair has more than
17 r² / 168 ordered rotations in the same family. -/
theorem many_of_min_degree [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (degree : ∀ v, r ≤ (outN D v).card) (order : Fintype.card V ≤ 3 * r) :
    17 * Fintype.card V * r ^ 3 < 168 * fourReturns D ∧
    ∃ S ⊆ missingPairs D, S.Nonempty ∧
      ∀ p ∈ S, 17 * r ^ 2 < 168 * (S ∩ moves D p).card := by
  have h (i : V) : ∃ T : Finset V, T ⊆ outN D i ∧ T.card = r :=
    exists_subset_card_eq (degree i)
  choose T sub card using h
  let E := fun i j => j ∈ T i
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (j ∈ T i))
  have inc (i j : V) (e : E i j) : D i j := mem_outN.mp (sub i e)
  have free := isQFree_mono inc hf
  let a := fun _ : V => 1 / (r : ℝ)
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  have eq : (∑ i, a i) = (Fintype.card V : ℝ) / r := by simp [a, div_eq_mul_inv]
  have pos : 0 < ∑ i, a i := by rw [eq]; positivity
  have total : ∑ i, a i ≤ 3 := by
    rw [eq, div_le_iff₀ rp]; exact_mod_cast order
  have row (i : V) : ∑ j ∈ outN E i, a j = 1 := by
    have e : outN E i = T i := by ext; simp [E, mem_outN]
    rw [e]
    simp only [a, sum_const, card, nsmul_eq_mul]
    field_simp
  have nn (i : V) : 0 ≤ a i := by unfold a; positivity
  constructor
  · have cap : fourReturns E ≤ fourReturns D :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.mul_le_mul
        (card_le_card (bank_mono inc _ _)) (card_le_card (bank_mono inc _ _))
    have hi := abundant free nn pos total row
    rw [eq] at hi
    have b := (mul_lt_mul_of_pos_right hi (show 0 < (r : ℝ)^4 by positivity)).trans_le
      ((weighted_returns E hr).trans (Nat.cast_le.mpr cap))
    have c : (17 : ℝ) * (Fintype.card V : ℝ) * r ^ 3 < 168 * (fourReturns D : ℝ) := by
      field_simp at b
      linarith only [b]
    exact_mod_cast c
  obtain ⟨S, _, ne, many⟩ := recurrent free nn pos total row
  have count (p : V × V) (hp : p ∈ S) : 17 * r ^ 2 < 168 * (S ∩ moves D p).card := by
    have smaller := many p hp
    simp only [sum_const, nsmul_eq_mul, a] at smaller
    have k : (17 : ℝ) * r ^ 2 < 168 * ((S ∩ moves E p).card : ℝ) := by
      field_simp at smaller
      linarith only [smaller]
    have kn : 17 * r ^ 2 < 168 * (S ∩ moves E p).card := by exact_mod_cast k
    exact kn.trans_le (Nat.mul_le_mul_left _ (card_le_card
      (inter_subset_inter (Subset.refl S) (moves_mono inc p))))
  refine ⟨S, ?_, ne, count⟩
  intro p hp
  have posCard : 0 < (S ∩ moves D p).card := by have := count p hp; omega
  obtain ⟨q, hq⟩ := card_pos.mp posCard
  exact mem_filter.mpr ⟨mem_univ _, moves_nonedge hf (moves_symm.mp (mem_inter.mp hq).2)⟩

end UnitLoads.SquareCount

open UnitLoads.SquareCount

/-- Literal CH for graphs with few directed four-step returns or with
a sparse pair at every stage of deleting opposite pairs of squares. -/
theorem literal_CH3_of_sparse_squares {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (few : 168 * fourReturns (chAdj G n) ≤ 17 * n * r ^ 3 ∨
      ∀ S ⊆ missingPairs (chAdj G n), S.Nonempty →
        ∃ p ∈ S, 168 * (S ∩ moves (chAdj G n) p).card ≤ 17 * r ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra no
  have hf : IsQFree (chAdj G n) 3 :=
    fun k pos le => ch_noCycle_to_isQFree hloop no k pos (le.trans hq)
  obtain ⟨count, S, sub, ne, many⟩ := many_of_min_degree hf hr
    (ch_minOutdeg_to_finset_card hmin) (by simpa)
  rcases few with bound | peel
  · rw [Fintype.card_fin] at count
    exact count.not_ge bound
  obtain ⟨p, hp, low⟩ := peel S sub ne
  exact (many p hp).not_ge low

end
end LeanCH.DirectCapstone
