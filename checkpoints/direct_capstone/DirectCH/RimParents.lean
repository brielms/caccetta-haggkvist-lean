import checkpoints.direct_capstone.DirectCH.RimDebt

/-! # Incoming neighborhoods of vertices in one deficient set -/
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

def tax (D : V → V → Prop) [DecidableRel D] (r d : ℕ) (i : V) :=
  r + d - (inN D i).card

include C

lemma Context.levy :
    ∑ j, tax D r (k * b) j ≤ Fintype.card V * (k * b) := by
  have flip : (∑ j, (inN D j).card) = ∑ j, (outN D j).card := by
    simp only [inN,outN,card_filter]
    rw [sum_comm]
  have h := sum_le_sum (s := univ) fun j _ => C.rows j
  have e := sum_congr (show (univ : Finset V) = univ from rfl) fun j _ =>
    (show tax D r (k * b) j + (inN D j).card = r + k * b from
      Nat.sub_add_cancel (row_bounds C.free C.rows C.size C.sp j).2)
  rw [sum_add_distrib,flip] at e
  simp only [sum_const,smul_eq_mul,card_univ,Nat.mul_add] at e h
  omega

private lemma cut_size (sub : U ⊆ outN D j) :
    r + U.card ≤ k * b + (outN D j).card + (reached D j U).card := by
  rcases U.eq_empty_or_nonempty with e | ne
  · have := C.rows j
    rw [e,card_empty]
    omega
  obtain ⟨x,hx,small⟩ := C.sp j U sub ne
  have m := leave_mass C.free (fun _ => zero_le_one) sub hx
  simp only [sum_const,nsmul_eq_mul,mul_one] at m
  have h : (outN D x).card + U.card ≤ (outN D x ∩ U).card + (outN D j).card +
      (reached D j U).card := by exact_mod_cast m
  have := C.rows x
  omega

/-- The parents of v avoid all exits from the common successors of
j and v. Only the few successors of j missing at v can be parents. -/
theorem Context.diff (bad : Shortfall D r T) (hv : v ∈ T) (hj : j ∈ T) :
    (inN D v \ inN D j).card ≤ tax D r (k * b) j + 2 * T.card := by
  let U := outN D j ∩ outN D v
  let B := reached D j U
  let P := inN D v \ inN D j
  have dis1 : Disjoint (inN D j) (outN D j) :=
    disjoint_left.mpr fun _ a e => isQFree_asym (by decide) C.free (mem_inN.mp a) (mem_outN.mp e)
  have dis2 : Disjoint (inN D j ∪ outN D j) B := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨_,a,c⟩ := mem_gaps.mp (reach_mem.mp h).1
    exact (mem_union.mp hx).elim (fun w => c (mem_inN.mp w)) (fun w => a (mem_outN.mp w))
  have dis3 : Disjoint (inN D j ∪ outN D j ∪ B) (P \ outN D j) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨u,no⟩ := mem_sdiff.mp h
    obtain ⟨xv,n⟩ := mem_sdiff.mp u
    rcases mem_union.mp hx with y | z
    · exact (mem_union.mp y).elim n no
    obtain ⟨_,a,ha,ax⟩ := reach_mem.mp z
    exact isQFree_no_tri le_rfl C.free (mem_outN.mp (mem_inter.mp ha).2) ax (mem_inN.mp xv)
  have count := card_le_univ ((inN D j ∪ outN D j ∪ B) ∪ (P \ outN D j))
  rw [card_union_of_disjoint dis3,card_union_of_disjoint dis2,card_union_of_disjoint dis1] at count
  have sub : P ∩ outN D j ⊆ outN D j \ outN D v := by
    intro x hx
    obtain ⟨h,a⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨a,fun e => isQFree_asym (by decide) C.free
      (mem_inN.mp (mem_sdiff.mp h).1) (mem_outN.mp e)⟩
  have le := bad.near C.free C.rows j hj v hv
  have out := card_inter_add_card_sdiff (outN D j) (outN D v)
  have inc := card_inter_add_card_sdiff P (outN D j)
  have overlap := card_le_card sub
  have cut := cut_size C (show U ⊆ outN D j from inter_subset_left)
  have order := C.size
  have deg := C.rows j
  change P.card ≤ r + k * b - (inN D j).card + 2 * T.card
  change U.card + _ = _ at out
  change _ ≤ k * b + (outN D j).card + B.card at cut
  omega

end
end LeanCH.DirectCapstone.Wheel.Graded
