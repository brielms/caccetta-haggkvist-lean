import checkpoints.laws_external_20261130.results.ext_l1_two_source_holes

namespace LeanCH.BR.ExtL1HeightFrontier
open Finset BRq2 BRq3 ClaudeLawS6 ExtL1Cycle ExtL1Geometry

private theorem base_reserve {O : ℕ → ℕ} {B P g q r : ℕ}
    (height : B + 2 ≤ P) (r1 : 1 ≤ r) (above : ∀ i, B < i → i ≤ P → r ≤ O i + 1)
    (space : g + (∑ i ∈ Icc B P, O i) + 1 ≤ q + (P - B) * r) :
    g+O B+O (B+1)+2 ≤ q+(P-B)+r := by
  have window : Icc B P = insert B (insert (B+1) (Icc (B+2) P)) := by
    ext i; simp only [mem_Icc,mem_insert]; omega
  rw [window,sum_insert (by simp),sum_insert (by simp)] at space
  have st := sum_le_sum (s := Icc (B+2) P) (f := fun _ => r-1) (g := O)
    (fun i im => by obtain ⟨lo,hi⟩ := mem_Icc.mp im; have := above i (by omega) hi; omega)
  simp only [sum_const,Nat.card_Icc,nsmul_eq_mul] at st
  change (P+1-(B+2))*(r-1) ≤ ∑ i ∈ Icc (B+2) P, O i at st
  have he : P-B=(P+1-(B+2))+1 := by omega
  have balance : (P+1-(B+2))*(r-1)+(P-B)+r=(P-B)*r+1 := by
    rw [he]
    obtain ⟨v,rv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [rv]
    simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
    ring
  omega

theorem raised_limit {O : ℕ → ℕ} {B P b g q r : ℕ}
    (lo : B < b) (hi : b ≤ P) (r1 : 1 ≤ r) (first : r ≤ O B)
    (inner : ∀ i : ℕ, B < i → i < b → r < O i) (upper : ∀ i : ℕ, b < i → i ≤ P → r ≤ O i+1)
    (space : g+(∑ i ∈ Icc B P,O i)+1 ≤ q+(P-B)*r) :
    g+2*(b-B) ≤ q+(P-B) := by
  let U := Ioo B b
  let W := Ioc b P
  have dj : Disjoint U W := disjoint_left.mpr (fun i left right => by
    have := (mem_Ioo.mp left).2; have := (mem_Ioc.mp right).1; omega)
  have window : Icc B P = insert B (insert b (U ∪ W)) := by
    ext i; simp only [U,W,mem_Icc,mem_insert,mem_union,mem_Ioo,mem_Ioc]; omega
  have left : B ∉ insert b (U ∪ W) := by simp only [U,W,mem_insert,mem_union,mem_Ioo,mem_Ioc]; omega
  have right : b ∉ U ∪ W := by simp [U,W]
  rw [window,sum_insert left,sum_insert right,sum_union dj] at space
  have ups := sum_le_sum (s := U) (f := fun _ => r+1) (g := O)
    (fun i im => inner i (mem_Ioo.mp im).1 (mem_Ioo.mp im).2)
  have downs := sum_le_sum (s := W) (f := fun _ => r-1) (g := O)
    (fun i im => by have := upper i (mem_Ioc.mp im).1 (mem_Ioc.mp im).2; omega)
  simp only [U,W,sum_const,Nat.card_Ioo,Nat.card_Ioc,nsmul_eq_mul] at ups downs
  change (b-B-1)*(r+1) ≤ ∑ i ∈ U,O i at ups
  change (P-b)*(r-1) ≤ ∑ i ∈ W,O i at downs
  have he : P-B=(b-B-1)+1+(P-b) := by omega
  have balance : r+(b-B-1)*(r+1)+(P-b)*(r-1)+(P-b)=(P-B)*r+(b-B-1) := by
    rw [he]
    obtain ⟨v,rv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [rv]
    simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
    ring
  omega

/-- In a long strictly wide run, every failure either starts at the base
with at least r off-cycle vertices two levels higher, or starts higher at
an index controlled by the total number of layers and the cycle excess. -/
theorem failure_frontier {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : Window D V L q r B P) (b1 : 1 ≤ B) (height : B + 3 ≤ P)
    (scale : 2 * (P - B) ≤ r + 1) (slack : r + (P - B) + 1 ≤ q)
    (wide : ∀ i, B < i → i ≤ P → r < (L i).card)
    (budget : (∑ i ∈ Icc B P, (L i).card) + 1 ≤ q + (P - B) * r)
    (fail : ¬∃ x ∈ Yc D V L (P-1), outN D V x ⊆ L P \ Tl D V L P) :
    ∃ g b C, q < g ∧ B ≤ b ∧ b ≤ P ∧
      (b=B → r ≤ (L (B+2) \ C).card) ∧ (B<b → g+2*(b-B) ≤ q+(P-B)) ∧
      g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r := by
  obtain ⟨g,b,F,C,gq,per,arc,pts,_,_,low,high,below,cross,size⟩ :=
    window_cycle_general H (by omega) (by omega) b1 (by omega) fail
  let circ : Circuit D V C q g F := ⟨H.free,gq,per,arc,pts⟩
  have room : g+(∑ i ∈ Icc B P, (L i \ C).card)+1 ≤ q+(P-B)*r := by omega
  refine ⟨g,b,C,gq,low,high,?_,?_,room⟩
  · intro base
    subst b
    by_contra! mid
    obtain reserve := base_reserve (O := fun i => (L i \ C).card) (by omega) (by omega) cross room
    exact ExtL1TwoSourceHoles.bottom_small_third circ (ExtL1HeightThree.base_rows H (by omega))
      (by omega) scale slack (cross (B+1) (by omega) (by omega)) mid reserve
  · intro raised
    have eq (i : ℕ) (ib : i<b) : L i \ C=L i := sdiff_eq_left.mpr (below i ib).symm
    apply raised_limit (O := fun i => (L i \ C).card) raised high (by omega) ?_ ?_ cross room
    · rw [eq B raised]
      exact H.lo B le_rfl (by omega)
    · intro i bi ib
      rw [eq i ib]
      exact wide i bi (by omega)

#print axioms failure_frontier
end LeanCH.BR.ExtL1HeightFrontier
