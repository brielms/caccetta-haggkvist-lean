import checkpoints.direct_capstone.DirectCH.RimPrices

/-! # A joint budget for arbitrary disjoint sets contained in rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune SeymourCuts

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p L : ℕ} {S T U H : Finset V}

variable {i j v : V}

structure Context (D : V → V → Prop) [DecidableRel D] (r k b : ℕ) : Prop where
  free : IsQFree D 3
  rows : ∀ i, r ≤ (outN D i).card
  size : Fintype.card V ≤ 3 * r
  hk : 0 < k
  hb : 0 < b
  colors : Fintype.card V * k < 2 ^ b
  no : ¬ Packed D k

variable (C : Context D r k b)

def closed (D : V → V → Prop) [DecidableRel D] (T : Finset V) :=
  T ∪ T.biUnion (outN D)

def need (D : V → V → Prop) [DecidableRel D] (r : ℕ) (T : Finset V) :=
  r + T.card - (closed D T).card

def InRow (D : V → V → Prop) [DecidableRel D] (T : Finset V) : Prop :=
  T.Nonempty ∧ ∃ i, T ⊆ outN D i

lemma closed_mono (D : V → V → Prop) [DecidableRel D] (sub : T ⊆ U) :
    closed D T ⊆ closed D U := by
  apply union_subset_union sub
  intro j hj
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,sub hi,h⟩

lemma closed_card (hf : IsQFree D 3) (sub : T ⊆ outN D i) :
    (closed D T).card ≤ (outN D i).card + (reached D i T).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  refine union_subset (sub.trans subset_union_left) ?_
  intro y hy
  obtain ⟨x,hx,xy⟩ := mem_biUnion.mp hy
  have a := mem_outN.mp (sub hx)
  have b := mem_outN.mp xy
  by_cases h : y ∈ outN D i
  · exact mem_union_left _ h
  refine mem_union_right _ (reach_mem.mpr ⟨mem_gaps.mpr
    ⟨?_,fun e => h (mem_outN.mpr e),isQFree_no_tri le_rfl hf a b⟩,x,hx,b⟩)
  intro e
  subst y
  exact isQFree_asym (by decide) hf a b

include C

lemma Context.sp : SparseRows D (k * b) := sparse C.hk (color_test C.hk C.colors) C.no

lemma Context.support (bad : Shortfall D r T) : InRow D T := by
  obtain ⟨a,s,h⟩ := bad
  have := C.rows a
  exact ⟨card_pos.mp (by omega),a,s⟩

lemma Context.local_cost (row : InRow D T) :
    ∃ F, Inside D T F ∧ need D r T ≤ 2 * b * F.card := by
  by_cases z : need D r T = 0
  · exact ⟨∅,by simp [Inside,z]⟩
  obtain ⟨ne,i,sub⟩ := row
  have all (j) (hj : j ∈ T) : need D r T ≤ (outN D j ∩ T).card := by
    have inc : T ∪ outN D j ⊆ closed D T :=
      union_subset subset_union_left (fun y hy =>
        mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hy⟩))
    have a := card_le_card inc
    have h := card_union_add_card_inter T (outN D j)
    rw [inter_comm] at h
    have := C.rows j
    unfold need
    omega
  have rim : HasRim D T := by
    refine rim_of_sinkless sub ne fun j hj => ?_
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero z) (all j hj))
    exact ⟨y,(mem_inter.mp hy).2,mem_outN.mp (mem_inter.mp hy).1⟩
  obtain ⟨F,inc,j,hj,small⟩ := local_sparse C.no C.colors sub rim
  exact ⟨F,inc,(all j hj).trans small⟩

private lemma pack {A : Finset (Finset V)} (rows : ∀ T ∈ A, InRow D T)
    (dis : (A : Set (Finset V)).PairwiseDisjoint id) :
    ∃ F, Inside D (A.biUnion id) F ∧ (∑ T ∈ A, need D r T) ≤ 2 * b * F.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Inside]⟩
  | @insert S A fresh ih =>
    have apart : Disjoint S (A.biUnion id) := by
      apply disjoint_left.mpr
      intro x hx hit
      obtain ⟨T,hT,xt⟩ := mem_biUnion.mp hit
      have diff : S ≠ T := fun eq => fresh (eq.symm ▸ hT)
      exact disjoint_left.mp (dis (mem_insert_self S A) (mem_insert_of_mem hT) diff) hx xt
    obtain ⟨F,inF,low⟩ := ih (fun T ht => rows T (mem_insert_of_mem ht))
      (fun T ht U hu => dis (mem_insert_of_mem ht) (mem_insert_of_mem hu))
    obtain ⟨G,inG,high⟩ := C.local_cost (rows S (mem_insert_self S A))
    obtain ⟨ok,eq⟩ := Graded.join inG inF apart.symm
    rw [biUnion_insert, sum_insert fresh]
    refine ⟨G ∪ F,ok,?_⟩
    rw [eq,Nat.mul_add]
    exact Nat.add_le_add high low

/-- The sets need not have the same center. -/
theorem Context.disjoint_cost {A : Finset (Finset V)} (rows : ∀ T ∈ A, InRow D T)
    (dis : (A : Set (Finset V)).PairwiseDisjoint id) :
    (∑ T ∈ A, need D r T) ≤ 2 * (k * b) := by
  obtain ⟨F,inF,le⟩ := pack C rows dis
  exact le.trans ((Nat.mul_le_mul_left _ (inF.lt C.no).le).trans_eq (by ring))

end
end LeanCH.DirectCapstone.Wheel.Graded
