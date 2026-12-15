import checkpoints.direct_capstone.DirectCH.GapLocal

/-! # A linear price comparison on a first failure at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


open UnitLoads

def gain (D : V → V → Prop) [DecidableRel D] (w a : V → ℝ) :=
  crossMass w a (arrows D) - crossMass w a (gaps D)

/-- Fix c and x for w. The remaining constraints are linear in
the new positive prices a, the nonnegative dilation d and the losses y. -/
def Transfer (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ c x, Limit D w w c x ∧
    ∃ a d y, Limit D w a d y ∧
      gain D w w ≤ gain D w a - d * unused D w w x - c * unused D w a y

theorem Transfer.small (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (test : Transfer D w) : pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨_,_,L,_,_,_,M,win⟩ := test
  unfold gain at win
  change pairMass w (arrows D) - pairMass w (gaps D) ≤ _ at win
  linarith only [linear hf pw L M,win]

variable [Nonempty V]

private lemma first_excess (F : ShiftFirst D 3) :
    pairMass (forward D) (arrows D) - pairMass (forward D) (gaps D) =
      ∑ j, forward D j := by
  rw [excess F.free]
  simp_rw [fun i => (forward_exact F i).2, mul_one]

theorem first_limit (F : ShiftFirst D 3) (bound : ∀ i, ∀ T ⊆ outN D i,
    (∑ j ∈ T, forward D j) ≤ (∑ k ∈ reached D i T, forward D k) + x i) :
    ∃ c < (1 / 2 : ℝ), Limit D (forward D) (forward D) c x := by
  let w := forward D
  have pw (i) : 0 < w i := (forward_exact F i).1
  have den : 0 < ∑ j, w j := sum_pos (fun j _ => pw j) univ_nonempty
  obtain ⟨i,_,lo⟩ := exists_min_image univ w univ_nonempty
  let q := w i / ∑ j, w j
  let b := (2 + q) / 3
  have qp : 0 < q := div_pos (pw i) den
  have qu : q ≤ 1 := (div_le_one den).mpr
    (single_le_sum (fun j _ => (pw j).le) (mem_univ i))
  have bp : 0 < b := by unfold b; positivity
  have bl : b ≤ 1 := by unfold b; linarith only [qu]
  have cut (a) (T) (sub : T ⊆ outN D a) : b * (∑ j ∈ T, w j) ≤
      ∑ k ∈ reached D a T, w k := by
    rcases T.eq_empty_or_nonempty with eq | ne
    · rw [eq,sum_empty,mul_zero]
      exact sum_nonneg fun j _ => (pw j).le
    obtain ⟨j,hj⟩ := ne
    have miss : a ∉ T := fun h => isQFree_irrefl (by decide) F.free a (mem_outN.mp (sub h))
    let z (l : V) := if l ∈ T then w l else 0
    have zn (l) : 0 ≤ z l := by unfold z; split; exact (pw l).le; exact le_rfl
    obtain ⟨k,pk,small⟩ := F.boundary z zn ⟨j,by simpa [z,hj] using pw j⟩ ⟨a,by simp [z,miss]⟩
    have ks : k ∈ T := by by_contra off; simp [z,off] at pk
    have low : w k + 3 * (∑ l ∈ outN D k ∩ T, w l) ≤ ∑ l ∈ T, w l := by
      simp only [z,ks,↓reduceIte,Nat.cast_ofNat,← sum_filter,filter_mem_eq_inter,univ_inter] at small
      exact small
    have leave := leave_mass F.free (fun k => (pw k).le) sub ks
    have p : q * (∑ l ∈ T, w l) ≤ w a := by
      apply le_trans _ (lo a (mem_univ _))
      have sx := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ T) (fun l _ _ => (pw l).le)
      exact (mul_le_mul_of_nonneg_left sx qp.le).trans_eq (div_mul_cancel₀ _ den.ne')
    unfold b
    unfold w at *
    linarith only [low,leave,p,(forward_exact F k).2,(forward_exact F a).2]
  have L : Limit D w w (1 / b - 1) x := by
    refine ⟨pw,sub_nonneg.mpr ((le_div_iff₀ bp).mpr (by simpa using bl)),?_,bound⟩
    intro j T sub
    rw [add_sub_cancel,one_div,inv_mul_eq_div,le_div_iff₀ bp,mul_comm]
    exact cut j T sub
  refine ⟨_,?_,L⟩
  rw [sub_lt_iff_lt_add,div_lt_iff₀ bp]
  unfold b
  linarith only [qp]

/-- Any pointwise shortfall bounds on a minimal shifted failure
must cost strictly more than three times the total inverse mass. -/
theorem first_cost (F : ShiftFirst D 3) (bound : ∀ i, ∀ T ⊆ outN D i,
    (∑ j ∈ T, forward D j) ≤ (∑ k ∈ reached D i T, forward D k) + x i) :
    3 * (∑ i, forward D i) < PathPrune.budget (forward D) x := by
  obtain ⟨c,hc,L⟩ := first_limit F bound
  have p := total F.free L.pos L
  rw [first_excess F] at p
  have pos := sum_pos (fun i _ => L.pos i) univ_nonempty
  by_contra! le
  linarith only [p,mul_le_mul_of_nonneg_left le L.nn,mul_lt_mul_of_pos_right hc pos]

theorem no_transfer (F : ShiftFirst D 3) : ¬Transfer D (forward D) := by
  intro h
  have pw (i) := (forward_exact F i).1
  have pos := sum_pos (fun i _ => pw i) univ_nonempty
  linarith only [h.small F.free pw,first_excess F,pos]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open UnitLoads SquareLift.Shortfall PathPrune

theorem literal_CH3_of_shortfall_transfer
    (test : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 →
        Transfer D (forward D) ∨ Transfer (revAdj D) (forward (revAdj D))) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_discount_rule
  intro n m hm _ D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact False.elim ((test m hm D first sat).elim (no_transfer first) (no_transfer first.reverse))

end LeanCH.DirectCapstone
