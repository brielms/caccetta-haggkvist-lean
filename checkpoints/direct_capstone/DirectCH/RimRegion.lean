import checkpoints.direct_capstone.DirectCH.RimAverage

/-! # Bounding simultaneous regional charges by the total need on disjoint sets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune SeymourCuts

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p L : ℕ} {S T U H : Finset V}

variable {i j v : V}

variable (C : Context D r k b)

private def pool (D : V → V → Prop) [DecidableRel D] (r d L : ℕ) (S : Finset V) :=
  univ.filter fun j => ∃ T, Shortfall D r T ∧ T.card ≤ 2 * L ∧ j ∈ high D r d T ∧
    ¬Disjoint S T

include C

/-- Maximizing the sum of needs makes every omitted set affordable.
It may replace all chosen sets that meet it. -/
private theorem choose_family (L : ℕ) :
    ∃ A : Finset (Finset V), (∀ S ∈ A, Shortfall D r S ∧ S.card ≤ 2 * L) ∧
      (∑ S ∈ A, need D r S) ≤ 2 * (k * b) ∧
      ∀ T, Shortfall D r T → T.card ≤ 2 * L →
        need D r T ≤ ∑ S ∈ A, if Disjoint S T then 0 else need D r S := by
  let P (A : Finset (Finset V)) := (∀ S ∈ A, Shortfall D r S ∧ S.card ≤ 2 * L) ∧
    (A : Set (Finset V)).PairwiseDisjoint id
  have ne : (univ.filter P).Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨A,hA,best⟩ := exists_max_image _ (fun F => ∑ S ∈ F, need D r S) ne
  obtain ⟨ok,dis⟩ := (mem_filter.mp hA).2
  refine ⟨A,ok,C.disjoint_cost (fun S h => C.support (ok S h).1) dis,?_⟩
  intro T bad small
  let B := A.filter fun S => Disjoint S T
  have mem (S) (h : S ∈ B) : S ∈ A ∧ Disjoint S T := mem_filter.mp h
  have fresh : T ∉ B := by
    intro h
    obtain ⟨j,hj⟩ := (C.support bad).1
    exact disjoint_left.mp (mem T h).2 hj hj
  have valid : P (insert T B) := by
    constructor
    · intro S h
      rcases mem_insert.mp h with rfl | g
      · exact ⟨bad,small⟩
      exact ok S (mem S g).1
    intro S hs U hu diff
    rcases mem_insert.mp hs with a | a <;> rcases mem_insert.mp hu with g | g
    · exact False.elim (diff (a.trans g.symm))
    · subst S
      exact (mem U g).2.symm
    · subst U
      exact (mem S a).2
    exact dis (mem S a).1 (mem U g).1 diff
  have cost := best _ (mem_filter.mpr ⟨mem_univ _,valid⟩)
  rw [sum_insert fresh] at cost
  have split : (∑ S ∈ A, need D r S) = (∑ S ∈ B, need D r S) +
      ∑ S ∈ A, (if Disjoint S T then 0 else need D r S) := by
    unfold B
    rw [sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    split <;> simp
  omega

private lemma pool_card (bad : Shortfall D r S) (small : S.card ≤ 2 * L) (base : k * b ≤ L) :
    (pool D r (k * b) L S).card ≤ 122 * L := by
  let P := pool D r (k * b) L S
  have witness (j) (hj : j ∈ P) :
      ∃ T, Shortfall D r T ∧ T.card ≤ 2 * L ∧ j ∈ high D r (k * b) T ∧ ¬Disjoint S T :=
    (mem_filter.mp hj).2
  have high_in (j) (hj : j ∈ P) : r ≤ (inN D j).card + 6 * L := by
    obtain ⟨T,_,lo,h,_⟩ := witness j hj
    have taxj := (mem_filter.mp h).2
    unfold tax at taxj
    omega
  have cl (i) (hi : i ∈ P) (j) (hj : j ∈ P) :
      (outN D i \ outN D j).card ≤ 6 * L := by
    obtain ⟨T,a,t,it,ht⟩ := witness i hi
    obtain ⟨U,g,u,ju,hu⟩ := witness j hj
    obtain ⟨x,hx,xt⟩ := not_disjoint_iff.mp ht
    obtain ⟨y,hy,yu⟩ := not_disjoint_iff.mp hu
    have ix := a.near C.free C.rows i (mem_filter.mp it).1 x xt
    have xy := bad.near C.free C.rows x hx y hy
    have yj := g.near C.free C.rows y yu j (mem_filter.mp ju).1
    have e := chain (outN D i) (outN D x) (outN D j)
    have f := chain (outN D x) (outN D y) (outN D j)
    omega
  have bound := cluster_bound C.free C.rows C.size C.sp P cl high_in
  change P.card ≤ 122 * L
  omega

theorem Context.band (base : k * b ≤ L) :
    ∃ y : V → ℕ, (∑ i, y i) ≤ 244 * L * (k * b) ∧
      ∀ T, Shortfall D r T → T.card ≤ 2 * L → ∀ i ∈ high D r (k * b) T, need D r T ≤ y i := by
  obtain ⟨A,ok,budget,cover⟩ := choose_family C L
  let P := pool D r (k * b) L
  refine ⟨fun i => ∑ S ∈ A, if i ∈ P S then need D r S else 0,?_,?_⟩
  · rw [sum_comm]
    refine le_trans ?_ (show 122 * L * (∑ S ∈ A, need D r S) ≤ 244 * L * (k * b) from
      by linarith only [Nat.mul_le_mul_left L budget])
    rw [mul_sum]
    refine sum_le_sum fun S h => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (pool_card C (ok S h).1 (ok S h).2 base)
  intro T bad small j hj
  apply (cover T bad small).trans
  refine sum_le_sum fun S _ => ?_
  split
  · exact Nat.zero_le _
  next h =>
    have mem : j ∈ P S := mem_filter.mpr ⟨mem_univ _,T,bad,small,hj,h⟩
    rw [ite_eq_left mem]

end
end LeanCH.DirectCapstone.Wheel.Graded
