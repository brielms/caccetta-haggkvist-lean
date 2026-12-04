import checkpoints.triangle_arbitrary_20261202.deletion.BlockerExchange

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- For a proposed partition, round each layer's required degree separately.
Even a layer with no outgoing arcs to the other parts gives a strictly lower
degree when there are at least q other nonempty parts. -/
theorem rounded_layers {I : Type*} [Fintype I] [Nonempty I]
    {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ}
    (S : I → Finset ℕ) (cap : I → ℕ)
    (qp : 0<q) (many : q < Fintype.card I) (order : W.card=q*r)
    (sub : ∀ i, S i ⊆ W) (live : ∀ i, (S i).Nonempty)
    (mass : ∑ i, (S i).card=W.card)
    (rows : ∀ x ∈ W, r ≤ (outN D W x).card)
    (outside : ∀ i, ∀ x ∈ S i, (outN D (W \ S i) x).card ≤ cap i)
    (budget : (∑ i, cap i) + (∑ i, ((S i).card-1)/q) < Fintype.card I*r) :
    DensePart D W q r := by
  classical
  obtain ⟨i,win⟩ : ∃ i, cap i + ((S i).card-1)/q < r := by
    by_contra! all
    have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ => all i)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at sum
    omega
  have si := card_pos.mpr (live i)
  have rest := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=fun j => (S j).card)
    (fun j _ => card_pos.mpr (live j))
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] at rest
  have split := sum_erase_add (univ : Finset I) (fun j => (S j).card) (mem_univ i)
  rw [mass] at split
  have bound : (S i).card+q ≤ q*r := by omega
  let d := ((S i).card-1)/q+1
  have small : d < r := by
    have rp : 0<r := by by_contra! no; simp [show r=0 by omega] at bound; omega
    have eq : q*r = (r-1)*q+q := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
      simp [Nat.mul_succ,Nat.mul_comm]
    have less : ((S i).card-1)/q < r-1 := (Nat.div_lt_iff_lt_mul qp).mpr (by omega)
    dsimp [d]; omega
  have width : (S i).card ≤ q*d := by
    have rem := Nat.mod_lt ((S i).card-1) qp
    have identity := Nat.mod_add_div ((S i).card-1) q
    dsimp [d]; rw [Nat.mul_add,mul_one]; omega
  refine ⟨S i,sub i,live i,by omega,d,by simp [d],small,width,?_⟩
  intro x hx
  have count := card_outN_union (D:=D) (show Disjoint (S i) (W \ S i) from disjoint_sdiff) x
  rw [union_sdiff_of_subset (sub i)] at count
  have pay := rows x (sub i hx)
  have lim := outside i x hx
  dsimp [d]; omega

/-- At n=3r, four nonempty parts may collectively exceed the four exact
successor-layer budgets by one and still force a proper lower-degree child. -/
theorem four_layers_one_extra {D : CH.Digraph} {W : Finset ℕ} {r : ℕ}
    (S : Fin 4 → Finset ℕ) (cap : Fin 4 → ℕ) (order : W.card=3*r)
    (sub : ∀ i, S i ⊆ W) (live : ∀ i, (S i).Nonempty)
    (mass : ∑ i, (S i).card=W.card) (rows : ∀ x ∈ W, r ≤ (outN D W x).card)
    (outside : ∀ i, ∀ x ∈ S i, (outN D (W \ S i) x).card ≤ cap i)
    (budget : (∑ i, cap i) ≤ W.card+1) : DensePart D W 3 r := by
  apply rounded_layers S cap (by decide) (by decide) order sub live mass rows outside
  have localBound (i : Fin 4) : 3*(((S i).card-1)/3)+1 ≤ (S i).card := by
    have pos := card_pos.mpr (live i)
    omega
  have total := sum_le_sum (s:=(univ : Finset (Fin 4))) (fun i _ => localBound i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,mass] at total
  rw [Fintype.card_fin]
  omega

/-- One observed exchange of labels between members of a chosen family. -/
structure Observation (F : Finset ℕ → Prop) (T : Finset ℕ) (a b : ℕ) : Prop where
  before : F T
  after : F (side T a b)
  leaves : a ∈ T
  enters : b ∉ T

private theorem insert_count {D : CH.Digraph} {T : Finset ℕ} {a x : ℕ} (off : a ∉ T) :
    (outN D (insert a T) x).card = (outN D T x).card + if D x a=true then 1 else 0 := by
  classical
  by_cases hit : D x a=true
  · have row : outN D (insert a T) x = insert a (outN D T x) := by
      ext y
      by_cases eq : y=a <;> simp [mem_outN,eq,hit]
    rw [row,card_insert_of_notMem (fun h => off (mem_outN.mp h).1),ite_eq_left hit]
  · have row : outN D (insert a T) x = outN D T x := by
      ext y
      by_cases eq : y=a <;> simp [mem_outN,eq,hit]
    rw [row,ite_eq_right hit,add_zero]

theorem exchange_row_count {D : CH.Digraph} {F T a b} (obs : Observation F T a b) (x : ℕ) :
    (outN D (side T a b) x).card + (if D x a=true then 1 else 0) =
      (outN D T x).card + (if D x b=true then 1 else 0) := by
  have eq := insert_count (D:=D) (x:=x) (a:=a) (T:=T.erase a) (by simp)
  rw [insert_erase obs.leaves] at eq
  rw [side,insert_count (fun h => obs.enters (mem_of_mem_erase h)),eq]
  omega

/-- Negative adjacency information read from row-count changes in the chosen
family. Equal counts transport a known absence in either direction. -/
inductive Missing (D : CH.Digraph) (F : Finset ℕ → Prop) (x : ℕ) : ℕ → Prop
  | self (off : D x x≠true) : Missing D F x x
  | falls {T a b} (obs : Observation F T a b)
      (lt : (outN D (side T a b) x).card < (outN D T x).card) : Missing D F x b
  | rises {T a b} (obs : Observation F T a b)
      (lt : (outN D T x).card < (outN D (side T a b) x).card) : Missing D F x a
  | enter {T a b} (obs : Observation F T a b)
      (eq : (outN D T x).card = (outN D (side T a b) x).card) (old : Missing D F x a) : Missing D F x b
  | leave {T a b} (obs : Observation F T a b)
      (eq : (outN D T x).card = (outN D (side T a b) x).card) (old : Missing D F x b) : Missing D F x a

theorem Missing.sound {D F x y} (record : Missing D F x y) : D x y≠true := by
  induction record with
  | self off => exact off
  | @falls T a b obs lt =>
    have eq := exchange_row_count (D:=D) obs x
    intro hit
    rw [ite_eq_left hit] at eq
    split at eq <;> omega
  | @rises T a b obs lt =>
    have eq := exchange_row_count (D:=D) obs x
    intro hit
    rw [ite_eq_left hit] at eq
    split at eq <;> omega
  | enter obs eq _ ih =>
    have h := exchange_row_count (D:=D) obs x
    intro hit
    rw [ite_eq_right ih,ite_eq_left hit] at h
    omega
  | leave obs eq _ ih =>
    have h := exchange_row_count (D:=D) obs x
    intro hit
    rw [ite_eq_right ih,ite_eq_left hit] at h
    omega

/-- Turn missing-arc records from one exchange family into an actual induced
dense part. Only the cardinalities of the uncertified external targets enter
the four-part budget. -/
theorem dense_from_records {D : CH.Digraph} {W : Finset ℕ} {r : ℕ}
    (F : Finset ℕ → Prop) (S : Fin 4 → Finset ℕ) (possible : Fin 4 → ℕ → Finset ℕ)
    (cap : Fin 4 → ℕ) (order : W.card=3*r) (sub : ∀ i, S i ⊆ W)
    (live : ∀ i, (S i).Nonempty) (mass : ∑ i, (S i).card=W.card)
    (rows : ∀ x ∈ W, r ≤ (outN D W x).card)
    (ruledOut : ∀ i, ∀ x ∈ S i, ∀ y ∈ W \ S i, y ∉ possible i x → Missing D F x y)
    (width : ∀ i, ∀ x ∈ S i, (possible i x).card ≤ cap i)
    (budget : (∑ i, cap i) ≤ W.card+1) : DensePart D W 3 r := by
  apply four_layers_one_extra S cap order sub live mass rows _ budget
  intro i x hx
  apply (card_le_card (t:=possible i x) ?_).trans (width i x hx)
  intro y hy
  by_contra unseen
  exact (ruledOut i x hx y (mem_outN.mp hy).1 unseen).sound (mem_outN.mp hy).2

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.four_layers_one_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.four_layers_one_extra

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.dense_from_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.dense_from_records
