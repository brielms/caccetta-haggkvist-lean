import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

namespace CH.TrianglePayment.FivePrices
open Finset
abbrev Label := Fin 5
abbrev Word := Fin 7 → Fin 3

private def pairs : Fin 7 → Label × Label := ![(0,2),(1,3),(0,3),(0,4),(1,4),(2,4),(3,4)]

private def upper (w : Word) (i j : Label) : Fin 3 :=
  match i.val,j.val with
  | 0,1 | 1,2 | 2,3 => 1
  | 0,2 => w 0 | 1,3 => w 1 | 0,3 => w 2 | 0,4 => w 3
  | 1,4 => w 4 | 2,4 => w 5 | 3,4 => w 6 | _,_ => 0

private def edge (w : Word) (i j : Label) : Bool :=
  if i<j then upper w i j==1 else upper w j i==2

private def sign (w : Word) (i j : Label) : ℤ :=
  (if edge w i j then 1 else 0) -
  (if i≠j ∧ edge w i j=false ∧ edge w j i=false then 1 else 0)

private def prices : Fin 9 → Label → ℤ := ![
  ![-1,-1,-1,-1,0], ![-1,-1,-1,0,-1], ![1,1,1,1,0], ![0,1,1,1,1], ![0,-1,1,0,0],
  ![1,1,0,1,1], ![-1,1,0,0,0], ![0,-1,0,0,1], ![0,0,0,-1,1]]

private def row (w : Word) (z : Fin 9) (i : Label) := ∑ j,sign w i j*prices z j
private def valid (w : Word) := (∀ j, ∃ i, edge w i j=true) ∧
  ∀ i j k, edge w i j=true → edge w j k=true → edge w k i=false
private instance (w : Word) : Decidable (valid w) :=
  inferInstanceAs (Decidable ((∀ j,∃ i,edge w i j=true) ∧
    ∀ i j k,edge w i j=true → edge w j k=true → edge w k i=false))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem certificates : ∀ w : Word, valid w → ∃ z, (∀ i,0≤row w z i) ∧ ∃ i,0<row w z i := by
  decide +kernel

/-- Five positive weights on a source-free orientation with no directed
triangles cannot balance entering against neutral weight at all five vertices. -/
theorem no_five_columns (A : Label → Label → Prop) [DecidableRel A]
    (di : ∀ u v,A u v → ¬A v u) (tri : ∀ a b c,A a b → A b c → ¬A c a)
    (path₀ : A 0 1) (path₁ : A 1 2) (path₂ : A 2 3) (parents : ∀ j,∃ i,A i j)
    (p : Label → ℝ) (pos : ∀ i,0<p i)
    (balance : ∀ j,(∑ i,if A i j then p i else 0)=
      ∑ i,if i≠j ∧ ¬A i j ∧ ¬A j i then p i else 0) : False := by
  let w : Word := fun k => if A (pairs k).1 (pairs k).2 then 1
    else if A (pairs k).2 (pairs k).1 then 2 else 0
  have matchEdge (i j : Label) : edge w i j=true ↔ A i j := by
    fin_cases i <;> fin_cases j <;> norm_num [edge,upper,w,pairs] <;> (try split_ifs) <;> grind
  have admissible : valid w := by
    constructor
    · intro j; obtain ⟨i,ij⟩ := parents j; exact ⟨i,(matchEdge ..).mpr ij⟩
    · intro i j k ij jk
      exact Bool.eq_false_iff.mpr (fun ki => tri _ _ _ ((matchEdge ..).mp ij) ((matchEdge ..).mp jk) ((matchEdge ..).mp ki))
  obtain ⟨z,nonneg,i,strict⟩ := certificates w admissible
  have priceCol (j : Label) : (∑ i,p i*(sign w i j:ℝ))=0 := by
    have ne (a b : Label) : edge w a b=false ↔ ¬A a b := by simp [Bool.eq_false_iff,matchEdge]
    simpa [sign,matchEdge,ne,mul_sub,Finset.sum_sub_distrib,mul_ite,sub_eq_zero] using balance j
  have total : (∑ i,p i*(row w z i:ℝ))=0 := by
    calc
      _ = ∑ i, ∑ j, p i*(sign w i j:ℝ)*prices z j := by simp [row,mul_sum,mul_assoc]
      _ = ∑ j, ∑ i, p i*(sign w i j:ℝ)*prices z j := sum_comm
      _ = 0 := by simp [←sum_mul,priceCol]
  have positive : 0<∑ i,p i*(row w z i:ℝ) := (sum_pos_iff_of_nonneg
    (fun j (_ : j∈(univ:Finset Label)) => mul_nonneg (pos j).le (by exact_mod_cast nonneg j))).mpr
      ⟨i,mem_univ _,mul_pos (pos i) (by exact_mod_cast strict)⟩
  linarith

end CH.TrianglePayment.FivePrices

/-- info: 'CH.TrianglePayment.FivePrices.no_five_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.FivePrices.no_five_columns
