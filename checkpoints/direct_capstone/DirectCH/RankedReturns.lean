import checkpoints.direct_capstone.DirectCH.RankedSullivan

/-! # Eliminating the priority list when the order may follow the weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Ranked
open PathPrune SquareRate Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ}

/-- Choose a reply f(k) to each incoming arc k → l. An invalid reply
covers nothing. A vertex j is counted just once even if there are
several walks l → f(k) → j → k → l. -/
def covered (D : V → V → Prop) [DecidableRel D] (l : V) (f : V → V) :=
  univ.filter fun j => ∃ k ∈ inN D l, D l (f k) ∧ D (f k) j ∧ D j k

theorem order_to_return (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i) (l : V)
    (p : V → V → ℕ) : ∃ f,
    (∑ k ∈ inN D l, reward D 3 1 p w l k) ≤ ∑ j ∈ covered D l f, w j := by
  choose f best _ using reward_max D 3 1 p w l
  let C := fun k => collect D 3 1 p l k (f k)
  have dis : Set.PairwiseDisjoint (↑(inN D l) : Set V) C := by
    intro k hk b hb ne
    exact disjoint_left.mpr fun _ x y => ne
      (unique hf (positions_mem.mpr (by decide)) (mem_inN.mp hk) (mem_inN.mp hb) x y)
  have sub : (inN D l).biUnion C ⊆ covered D l f := by
    intro j hj
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hj
    obtain ⟨li,ij,jk,_⟩ := (mem_filter.mp h).2
    obtain ⟨i,e,eq⟩ := li
    obtain ⟨b,g,beq⟩ := jk
    change i = f k at eq
    change b = k at beq
    subst i b
    exact mem_filter.mpr ⟨mem_univ _,k,hk,e,ij,g⟩
  have cap := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => nw j)
  rw [sum_biUnion dis] at cap
  exact ⟨f,(sum_congr rfl (fun k _ => (best k).symm)).le.trans cap⟩

/-- For every covered j designate just one closing k. Giving this k
first priority at j realizes the whole union in one order. -/
theorem return_to_order (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i) (l : V)
    (f : V → V) : ∃ p, (∑ j ∈ covered D l f, w j) ≤
    ∑ k ∈ inN D l, reward D 3 1 p w l k := by
  have ex (j : V) : ∃ k, j ∈ covered D l f →
      k ∈ inN D l ∧ D l (f k) ∧ D (f k) j ∧ D j k := by
    by_cases h : j ∈ covered D l f
    · obtain ⟨k,hk,rest⟩ := (mem_filter.mp h).2
      exact ⟨k, fun _ => ⟨hk,rest⟩⟩
    exact ⟨l,fun hj => (h hj).elim⟩
  choose pick hit using ex
  let p : V → V → ℕ := fun j k => if pick j = k then 0 else 1
  let C := fun k => collect D 3 1 p l k (f k)
  have dis : Set.PairwiseDisjoint (↑(inN D l) : Set V) C := by
    intro k hk b hb ne
    exact disjoint_left.mpr fun _ x y => ne
      (unique hf (positions_mem.mpr (by decide)) (mem_inN.mp hk) (mem_inN.mp hb) x y)
  have sub : covered D l f ⊆ (inN D l).biUnion C := by
    intro j hj
    obtain ⟨hk,li,ij,jk⟩ := hit j hj
    have a : hasWalk D 1 j (pick j) := ⟨_,jk,rfl⟩
    have b : hasWalk D (3 - 1 - 1) l (f (pick j)) := ⟨_,li,rfl⟩
    have corners := band_corners hf (t := 1) (positions_mem.mpr (by decide))
      _ _ _ _ (mem_arrows.mpr ij) (mem_arrows.mpr (mem_inN.mp hk)) a b
    refine mem_biUnion.mpr ⟨pick j,hk,mem_filter.mpr
      ⟨mem_univ _,b,ij,a,(band_mem.mp corners.1).1,?_⟩⟩
    intro x _ _ ne
    simp [p,ne]
  have cap := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => nw j)
  rw [sum_biUnion dis] at cap
  exact ⟨p,cap.trans (sum_le_sum fun k _ => (reward_max D 3 1 p w l k).choose_spec.2 (f k))⟩

def CoverRule (D : V → V → Prop) [DecidableRel D] :=
  ∀ w : V → ℝ, (∀ j, 0 ≤ w j) → ∃ l f,
    2 * (∑ j ∈ outN D l, w j) ≤ (∑ i ∈ inN D l, w i) + ∑ j ∈ covered D l f, w j

theorem adaptive_iff_cover (hf : IsQFree D 3) : Adaptive D ↔ CoverRule D := by
  constructor
  · intro ok w nw
    obtain ⟨p,l,win⟩ := ok w nw
    obtain ⟨f,le⟩ := order_to_return hf nw l p
    exact ⟨l,f,(sub_nonneg.mp win).trans (add_le_add_right le _)⟩
  intro ok w nw
  obtain ⟨l,f,win⟩ := ok w nw
  obtain ⟨p,le⟩ := return_to_order hf nw l f
  exact ⟨p,l,sub_nonneg.mpr (win.trans (add_le_add_right le _))⟩

def returnRow (D : V → V → Prop) [DecidableRel D] (a : V × (V → V)) (j : V) :=
  base D a.1 j + if j ∈ covered D a.1 a.2 then 1 else 0

/-- A distribution on pivot and reply choices. Its column test
contains no priorities or adversarial weights. -/
def ReturnLaw (D : V → V → Prop) [DecidableRel D] :=
  ∃ z : V × (V → V) → ℝ, (∀ a, 0 ≤ z a) ∧ ∑ a, z a = 1 ∧
    ∀ j, 0 ≤ ∑ a, z a * returnRow D a j

theorem cover_iff_law [Nonempty V] (D : V → V → Prop) [DecidableRel D] :
    CoverRule D ↔ ReturnLaw D := by
  unfold ReturnLaw
  rw [← Endpoint.minimax]
  have iff (w : V → ℝ) (l : V) (f : V → V) :
      0 ≤ ∑ j, returnRow D (l,f) j * w j ↔
      2 * (∑ j ∈ outN D l, w j) ≤ (∑ i ∈ inN D l, w i) + ∑ j ∈ covered D l f, w j := by
    simp only [returnRow,add_mul,sum_add_distrib,base_sum,ite_mul,one_mul,zero_mul,
      sum_ite_mem,univ_inter]
    constructor <;> intro h <;> linarith only [h]
  exact ⟨fun ok w nw => by
    obtain ⟨l,f,win⟩ := ok w nw
    exact ⟨(l,f),(iff w l f).mpr win⟩,
    fun ok w nw => by
    obtain ⟨⟨l,f⟩,win⟩ := ok w nw
    exact ⟨l,f,(iff w l f).mp win⟩⟩

theorem adaptive_iff_return [Nonempty V] (hf : IsQFree D 3) :
    Adaptive D ↔ ReturnLaw D :=
  (adaptive_iff_cover hf).trans (cover_iff_law D)

theorem Joint.return_law [Nonempty V] {I : Type} [Fintype I] {P : I → V → V → ℕ}
    {v : I → V} {b : I → ℝ} {s : I → V → V → ℝ}
    (c : Joint D P v b s) (hf : IsQFree D 3) : ReturnLaw D :=
  (adaptive_iff_return hf).mp c.test.adaptive

end Ranked

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Ranked TiedNeighborhoods

/-- It suffices to find a probability on pivots with one reply per
incoming arc. Either orientation of each graph is enough. -/
theorem literal_CH3_of_return_laws
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      Flat D → Flat (revAdj D) → ReturnLaw D ∨ ReturnLaw (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_adaptive_ranked_laws
  intro m hm D _ hf sat prime h g flat back
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (rule m hm D hf sat prime h g flat back).imp
    (adaptive_iff_return hf).mpr (adaptive_iff_return (isQFree_revAdj hf)).mpr

end LeanCH.DirectCapstone
