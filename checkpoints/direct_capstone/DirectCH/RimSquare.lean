import checkpoints.direct_capstone.DirectCH.RimRegion
import checkpoints.direct_capstone.DirectCH.RimCost

/-! # A square-root bound up to logarithms for disjoint rims -/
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

include C

private theorem layer (base : k * b ≤ L) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 488 * ((k * b : ℕ) : ℝ) ∧
      ∀ T, Shortfall D r T → L < T.card → T.card ≤ 2 * L →
        T.card ≤ 2 * (high D r (k * b) T).card → (need D r T : ℝ) ≤ ∑ i ∈ T, z i := by
  have pos : 0 < L := (Nat.mul_pos C.hk C.hb).trans_le base
  obtain ⟨y,cap,all⟩ := C.band base
  let z (j) := 2 * (y j : ℝ) / L
  have nz (i) : 0 ≤ z i := by unfold z; positivity
  refine ⟨z,nz,?_,?_⟩
  · unfold z
    rw [← sum_div,← mul_sum,← Nat.cast_sum,div_le_iff₀ (by positivity : (0 : ℝ) < L)]
    have le : (∑ j, y j) * 2 ≤ 488 * (k * b) * L := by linarith only [cap]
    rw [mul_comm 2]
    exact_mod_cast le
  intro T bad big small few
  have ub := sum_le_sum (s := high D r (k * b) T) fun j hj => all T bad small j hj
  rw [sum_const,smul_eq_mul] at ub
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show high D r (k * b) T ⊆ T from
    filter_subset _ _) (fun j _ _ => nz j))
  unfold z
  rw [← sum_div,← mul_sum,← Nat.cast_sum,le_div_iff₀ (by positivity : (0 : ℝ) < L)]
  have bound : need D r T * L ≤ 2 * ∑ j ∈ high D r (k * b) T, y j := by
    linarith only [Nat.mul_le_mul_left (need D r T) (big.le.trans few),ub]
  exact_mod_cast bound

private theorem layers (j : ℕ) (base : k * b ≤ L) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 488 * ((k * b : ℕ) : ℝ) * j ∧
      ∀ T, Shortfall D r T → L < T.card → T.card ≤ L * 2 ^ j →
        T.card ≤ 2 * (high D r (k * b) T).card → (need D r T : ℝ) ≤ ∑ i ∈ T, z i := by
  induction j generalizing L with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,by simp,?_⟩
    intro T _ big small
    simp only [pow_zero,mul_one] at small
    exact (big.not_ge small).elim
  | succ j ih =>
    obtain ⟨x,nx,px,ax⟩ := layer C base
    obtain ⟨y,ny,py,ay⟩ := ih (L := 2 * L) (by omega)
    refine ⟨fun i => x i + y i,fun i => add_nonneg (nx i) (ny i),?_,?_⟩
    · rw [sum_add_distrib,Nat.cast_succ]
      linarith only [px,py]
    intro T bad big small few
    rw [sum_add_distrib]
    by_cases le : T.card ≤ 2 * L
    · exact le_add_of_le_of_nonneg (ax T bad big le few) (sum_nonneg fun i _ => ny i)
    rw [pow_succ] at small
    exact le_add_of_nonneg_of_le (sum_nonneg fun i _ => nx i)
      (ay T bad (lt_of_not_ge le) (small.trans_eq (by ring)) few)

/-- A single schedule covers every row. Its total depends on the
packing bound and the logarithm of the order, with no power of n. -/
theorem Context.schedule (hr : 0 < r) :
    ∃ z : V → ℝ, (∀ j, 0 ≤ z j) ∧
      (∑ j, z j) ≤ (((30 + 488 * b) * (k * b) : ℕ) : ℝ) ∧ CoversCuts D r z := by
  obtain ⟨x,cap,small⟩ := C.average
  obtain ⟨y,ny,budget,large⟩ := layers C b (le_refl _)
  let z (i) := (x i : ℝ) / r + y i
  have nn (i) : 0 ≤ z i := add_nonneg (by positivity) (ny i)
  refine ⟨z,nn,?_,?_⟩
  · have xp : (∑ i, (x i : ℝ) / r) ≤ 30 * ((k * b : ℕ) : ℝ) := by
      rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (by positivity : (0 : ℝ) < r)]
      have h : ∑ i, x i ≤ 30 * (k * b) * r := by
        linarith only [cap,Nat.mul_le_mul_right (k * b) C.size]
      exact_mod_cast h
    unfold z
    rw [sum_add_distrib]
    refine (add_le_add xp budget).trans_eq ?_
    push_cast
    ring
  intro i T sub
  by_cases bad : (outN D i).card + (reached D i T).card < r + T.card
  · have h : Shortfall D r T := ⟨i,sub,bad⟩
    have claim : (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) +
        (need D r T : ℝ) := by
      have bound := closed_card C.free sub
      exact_mod_cast (show r + T.card ≤
        (outN D i).card + (reached D i T).card + need D r T by unfold need; omega)
    apply claim.trans
    refine add_le_add_right ?_ _
    unfold z
    rw [sum_add_distrib]
    by_cases low : T.card ≤ k * b ∨ 2 * (high D r (k * b) T).card ≤ T.card
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => ny j)
      rw [← sum_div,← Nat.cast_sum,le_div_iff₀ (by positivity : (0 : ℝ) < r),mul_comm]
      exact_mod_cast small T h low
    push Not at low
    have pos := Nat.mul_pos C.hk C.hb
    have limit : T.card ≤ k * b * 2 ^ b := (card_le_univ T).trans
      ((Nat.le_mul_of_pos_right _ C.hk).trans (C.colors.le.trans (Nat.le_mul_of_pos_left _ pos)))
    exact le_add_of_nonneg_of_le (sum_nonneg fun j _ => by positivity)
      (large T h low.1 limit low.2.le)
  have le : (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) := by
    exact_mod_cast le_of_not_gt bad
  exact le.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => nn j))

omit C in
theorem square_root [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (rows : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (hk : 0 < k) (hb : 0 < b) (colors : Fintype.card V * k < 2 ^ b)
    (ord : ((30 + 488 * b) * (k * b)) ^ 2 ≤ Fintype.card V) : Packed D k := by
  by_contra no
  have ctx : Context D r k b := ⟨hf,rows,size,hk,hb,colors,no⟩
  obtain ⟨z,nz,cap,pay⟩ := ctx.schedule hr
  have cost := pow_le_pow_left₀ (sum_nonneg fun j _ => nz j) cap 2
  have ub : ((((30 + 488 * b) * (k * b) : ℕ) : ℝ) ^ 2) ≤ Fintype.card V := by exact_mod_cast ord
  exact defeat hf rows size nz (cost.trans ub) (fun i T sub _ => pay i T sub)

end
end LeanCH.DirectCapstone.Wheel.Graded

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_square_root_packing {G : CH.Digraph} {n r k b : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (hk : 0 < k) (hb : 0 < b) (colors : n * k < 2 ^ b)
    (large : ((30 + 488 * b) * (k * b)) ^ 2 ≤ n)
    (few : ¬ Wheel.Packed (chAdj G n) k) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  exact few (Wheel.Graded.square_root hf hr deg (by simpa using size) hk hb
    (by simpa using colors) (by simpa using large))

end LeanCH.DirectCapstone
