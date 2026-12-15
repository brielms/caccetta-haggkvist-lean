import checkpoints.direct_capstone.DirectCH.GapHinge

/-! # A bound on the share of a reverse shortfall collected by one parent -/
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

open SeymourCuts

def mismatch (D : V → V → Prop) [DecidableRel D] (i : V) :=
  (outN D i).card - (holes D i).card

def high (D : V → V → Prop) [DecidableRel D] (i : V) : ℝ :=
  if mismatch D i = 0 then 0 else 1

theorem accounting (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (i : V) :
    (inN D i).card + (holes D i).card + 1 = 2*r := by
  have h := SeymourCuts.mass hf (fun _ => 1) i
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  have total : (inN D i).card + (outN D i).card + (holes D i).card + 1 =
      Fintype.card V := by exact_mod_cast h
  rw [reg] at total
  omega

theorem row_max (H : Rates1 D h) (i) :
    (∃ T ⊆ outN D i, lost D h i = (T.card : ℝ) - (reached D i T).card) ∧
    ∀ S ⊆ outN D i, (S.card : ℝ) - (reached D i S).card ≤ lost D h i := by
  obtain ⟨eq,best⟩ := SquareRate.Prices.threshold H (fun _ => one_pos) i 1
  simp only [arcs_row,SquareRate.cost,reach_eq,one_mul,sum_const,nsmul_eq_mul,mul_one] at eq best
  let T := (outN D i).filter fun j => h i j < 1
  have same : lost D h i = (T.card : ℝ) - (reached D i T).card := by
    rw [← eq]
    have ct : (T.card : ℝ) = ∑ _j ∈ T, (1 : ℝ) := by simp
    rw [ct,← sum_sub_distrib]
    unfold T lost
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    unfold cut
    split
    next h => exact max_eq_right (sub_nonneg.mpr h.le)
    next h => exact max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
  exact ⟨⟨T,filter_subset _ _,same⟩,by rw [same]; exact best⟩

theorem attains (H : Rates1 D h) (ij : j ∈ outN D i) :
    ∃ T ⊆ outN D i, j ∈ T ∧ ((reached D i T).card : ℝ) ≤ h i j * T.card := by
  obtain ⟨T,s,jt,p⟩ := (H i).witness j (by rwa [arcs_row])
  rw [arcs_row] at s
  refine ⟨T,s,jt,?_⟩
  have z := p T (Subset.refl _)
  simpa [SquareRate.cost,reach_eq,show reached D i ∅ = ∅ by ext; simp [reach_mem]] using z

theorem reverse_min (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (G : Rates1 (revAdj D) g) (j) :
    2 * (mismatch D j : ℝ) - high D j ≤ lost (revAdj D) g j := by
  have h := (row_max G j).2 (outN (revAdj D) j) (Subset.refl _)
  have b : reached (revAdj D) j (outN (revAdj D) j) ⊆ holes D j := by
    intro k hk
    have e := (reach_mem.mp hk).1
    rw [Cost.rev_gaps,mem_gaps] at e
    exact mem_filter.mpr ⟨mem_univ _,e.1.symm,e.2⟩
  unfold high
  split
  next hz =>
    rw [hz,Nat.cast_zero,mul_zero,sub_zero]
    exact sum_nonneg fun _ _ => le_max_left _ _
  next pos =>
    have a := accounting hf reg size j
    have l := card_le_card b
    have x : 2 * mismatch D j + (reached (revAdj D) j (outN (revAdj D) j)).card ≤
        (outN (revAdj D) j).card + 1 := by
      change _ ≤ (inN D j).card + 1
      unfold mismatch at pos ⊢
      rw [reg] at pos ⊢
      omega
    have y : 2 * (mismatch D j : ℝ) + ((reached (revAdj D) j (outN (revAdj D) j)).card : ℝ)
        ≤ ((outN (revAdj D) j).card : ℝ) + 1 := by exact_mod_cast x
    linarith only [h,y]

/-- A parent with a large indegree already reaches many reverse gaps
by itself. Even if several parents have to share those gaps, its
discount is only a small fraction of the whole reverse deficit. -/
theorem parent_share (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (G : Rates1 (revAdj D) g)
    (ij : j ∈ outN D i) (hj : mismatch D j ≠ 0) :
    1 ≤ lost (revAdj D) g j ∧
    ((mismatch D i : ℝ) + 1) * cut (g j i) ≤ lost (revAdj D) g j := by
  let R := lost (revAdj D) g j
  have rev := reverse_min hf reg size G j
  rw [high,ite_eq_right hj] at rev
  have one : (1 : ℝ) ≤ mismatch D j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have lo : 1 ≤ R := by unfold R; linarith only [rev,one]
  refine ⟨lo,?_⟩
  obtain ⟨S,sub,mem,pay⟩ := attains G (i := j) (j := i) (by simpa [mem_outN,revAdj] using ij)
  let b : ℝ := (reached (revAdj D) j S).card
  have bound : (mismatch D i : ℝ) + 1 ≤ b + R := by
    by_cases empty : mismatch D i = 0
    · have : 0 ≤ b := Nat.cast_nonneg _
      rw [empty,Nat.cast_zero]
      linarith only [lo,this]
    have leave := leave_mass (isQFree_revAdj hf) (fun _ => zero_le_one) sub mem
    simp only [sum_const,nsmul_eq_mul,mul_one] at leave
    have card : (outN (revAdj D) i ∩ S).card < S.card := by
      refine card_lt_card ⟨inter_subset_right,fun s => ?_⟩
      exact isQFree_irrefl (by decide) (isQFree_revAdj hf) i (mem_outN.mp (mem_inter.mp (s mem)).1)
    have l : (inN D i).card + S.card ≤
        (outN (revAdj D) i ∩ S).card + (inN D j).card + (reached (revAdj D) j S).card := by
      change (outN (revAdj D) i).card + S.card ≤
        (outN (revAdj D) i ∩ S).card + (outN (revAdj D) j).card + (reached (revAdj D) j S).card
      exact_mod_cast leave
    have e : mismatch D i + 2 ≤ (reached (revAdj D) j S).card + 2 * mismatch D j := by
      have u := accounting hf reg size i
      have v := accounting hf reg size j
      unfold mismatch at hj empty ⊢
      rw [reg] at hj empty
      simp only [reg]
      omega
    have er : (mismatch D i : ℝ) + 2 ≤ b + 2 * (mismatch D j : ℝ) := by
      unfold b; exact_mod_cast e
    unfold R
    linarith only [rev,er]
  have lower : (S.card : ℝ) - b ≤ R := (row_max G j).2 S sub
  have upper : b ≤ g j i * (b + R) :=
    pay.trans (mul_le_mul_of_nonneg_left (by linarith only [lower]) ((G j).nn i))
  refine (mul_le_mul_of_nonneg_right bound (show 0 ≤ cut (g j i) from le_max_left ..)).trans ?_
  change _ ≤ R
  unfold cut
  rcases le_total 0 (1 - g j i) with l|l
  · rw [max_eq_right l]; linarith only [upper]
  rw [max_eq_left l,mul_zero]
  exact zero_le_one.trans lo

end MatchCost

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
