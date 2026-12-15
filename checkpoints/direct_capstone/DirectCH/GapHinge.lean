import checkpoints.direct_capstone.DirectCH.GapMatching
import checkpoints.direct_capstone.DirectCH.GapRepair
import checkpoints.direct_capstone.DirectCH.GapAllowance

/-! # Two-sided cut payments even when arcs or gaps have no return -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


namespace MatchCost

variable {g : V → V → ℝ} {i j : V} {e : V → ℕ}

/-- Unit demand on every arc. Prices may vanish in either direction. -/
abbrev Rates1 (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) :=
  Front D (fun _ => 1) h

def cut (x : ℝ) := max 0 (1 - x)

def lost (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i : V) :=
  ∑ j ∈ outN D i, cut (h i j)

def meet (D : V → V → Prop) [DecidableRel D] (h g : V → V → ℝ) :=
  ∑ i, ∑ j ∈ outN D i, cut (h i j) * cut (g j i)

def excess1 (D : V → V → Prop) [DecidableRel D] :=
  pairMass (fun _ => 1) (arrows D) - pairMass (fun _ => 1) (gaps D)

omit [DecidableEq V] in
theorem orient_sum (D : V → V → Prop) [DecidableRel D] (p : V → V → ℝ) :
    (∑ i, ∑ j ∈ outN D i, p i j) = ∑ j, ∑ i ∈ inN D j, p i j := by
  simp only [outN,inN,sum_filter]
  rw [sum_comm]

private lemma back (G : Rates1 (revAdj D) g) : Back D (fun _ => 1) g := by
  have eq : arrows (revAdj D) = flipSet (arrows D) := by
    ext ⟨i,j⟩; rw [mem_arrows,flip_mem,mem_arrows]; rfl
  unfold Rates1 Front at G
  rwa [eq,Cost.rev_gaps] at G

private lemma quota (H : Rates1 D h) (i k : V) : 0 ≤ quote D h i k := by
  rcases quote_cases D h i k with e|⟨j,_,_,e⟩
  · exact e.ge
  rw [e]
  exact one_div_nonneg.mpr ((H i).nn j)

/-- The zero-price case contributes zero to the clipped cost. -/
private lemma retained (H : Rates1 D h) (i : V) :
    (∑ j ∈ outN D i, min (h i j) 1) ≤
      ∑ k ∈ rowSet (gaps D) i, min (quote D h i k) 1 := by
  have eq (j : V) : min (h i j) 1 = 1 * h i j * min (1 / h i j) 1 := by
    rcases ((H i).nn j).eq_or_lt with z|pos
    · simp [← z]
    rw [one_mul,mul_min_of_nonneg _ _ pos.le, mul_one_div_cancel pos.ne',mul_one,min_comm]
  have le := move (fun _ => one_pos) H i
    (f := fun j => min (1 / h i j) 1) (u := fun k => min (quote D h i k) 1)
    (fun j _ => le_min (one_div_nonneg.mpr ((H i).nn j)) zero_le_one)
    (fun k _ => le_min (quota H i k) zero_le_one)
    (fun _ ij _ _ jk => min_le_min (low_quote ij jk) le_rfl)
  rw [sum_congr rfl (fun j _ => eq j)]
  simpa only [one_mul] using le

theorem hinge (hf : IsQFree D 3) (H : Rates1 D h) (G : Rates1 (revAdj D) g) :
    (∑ i, lost (revAdj D) g i) - meet D h g ≤
      (∑ i, lost D h i) - excess1 D := by
  let B (i k : V) := cut (quote D h i k)
  have pay (i : V) : (∑ j ∈ outN D i, (cut (g j i) - cut (h i j) * cut (g j i))) ≤
      ∑ k ∈ rowSet (gaps D) i, B k i := by
    have tr := move (fun _ => one_pos) H i (f := fun j => cut (g j i)) (u := fun k => B k i)
      (fun _ _ => le_max_left ..) (fun _ _ => le_max_left ..)
      (fun j ij k _ jk => max_le_max le_rfl (sub_le_sub_left
        (opposite hf (fun _ => one_pos) H (back G) ij jk) 1))
    simp only [one_mul] at tr
    refine le_trans (sum_le_sum fun j _ => ?_) tr
    rw [← one_sub_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_comm.mp (le_max_right _ _)) (le_max_left ..)
  have flip : (∑ i, ∑ k ∈ rowSet (gaps D) i, B k i) =
      ∑ i, ∑ k ∈ rowSet (gaps D) i, B i k := by
    simpa only [pairing,one_mul] using pair_flip D (fun _ => 1) (fun _ => 1) B
  have a := sum_le_sum (s := univ) (fun i _ => pay i)
  rw [flip] at a
  have b := sum_le_sum (s := univ) (fun i _ => retained H i)
  have one (x : ℝ) : min x 1 = 1 - cut x := by
    unfold cut
    rcases le_total x 1 with l|l
    · rw [min_eq_left l,max_eq_right (sub_nonneg.mpr l)]; ring
    rw [min_eq_right l,max_eq_left (sub_nonpos.mpr l),sub_zero]
  have rev : (∑ i, ∑ j ∈ outN D i, cut (g j i)) = ∑ j, lost (revAdj D) g j :=
    orient_sum D (fun i j => cut (g j i))
  unfold excess1
  rw [arc_rows,pair_rows]
  simp only [one,sum_sub_distrib,one_mul] at b ⊢
  simp only [B,sum_sub_distrib,rev] at a
  unfold meet lost at *
  linarith only [a,b]

theorem overlap (hf : IsQFree D 3) (H : Rates1 D h) (G : Rates1 (revAdj D) g) :
    excess1 D ≤ meet D h g := by
  have a := hinge hf H G
  have b := hinge (isQFree_revAdj hf) G H
  have m : meet D h g = meet (revAdj D) g h := by
    rw [meet,orient_sum]
    simp only [meet,show ∀ i, outN (revAdj D) i = inN D i from fun _ => rfl,mul_comm]
  have e : excess1 (revAdj D) = excess1 D := by
    rw [excess1,excess1,Cost.rev_gaps,arc_rows,arc_rows]
    have t := orient_sum D (fun _ _ => 1)
    simp only [one_mul,show ∀ i, outN (revAdj D) i = inN D i from fun _ => rfl,t]
  rw [e,← m] at b
  change (∑ i, lost D h i) - meet D h g ≤ (∑ i, lost (revAdj D) g i) - excess1 D at b
  linarith only [a,b]

end MatchCost

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
