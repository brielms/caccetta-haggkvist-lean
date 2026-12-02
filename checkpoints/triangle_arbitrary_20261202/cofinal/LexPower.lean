import checkpoints.compromise_generic_20261201.cg_AsymptoticOrders

namespace LeanCH.BR.LexPower
open Finset BRq2 CofinalDegrees

/-- The outer label uses the quotient, and the label in each fibre uses the remainder. -/
def product (G H : CH.Digraph) (m : ℕ) : CH.Digraph := fun a b =>
  if a/m = b/m then H (a%m) (b%m) else G (a/m) (b/m)

theorem product_free {G H : CH.Digraph} {q n m : ℕ} (mp : 0<m)
    (outer : QFree G (range n) q) (inner : QFree H (range m) q) :
    QFree (product G H m) (range (n*m)) q := by
  refine qfree_of_quotient_blocks (fun x => x/m) ?_ ?_ outer ?_
  · intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr (mem_range.mp hx))
  · intro a b _ edge
    by_cases same : a/m=b/m
    · exact Or.inl same
    · exact Or.inr (by simpa [product,same] using edge)
  · intro i
    let S := (range (n*m)).filter (fun x => x/m=i)
    have project {a b l : ℕ} (walk : Walk (product G H m) S a b l) :
        a/m=i → Walk H (range m) (a%m) (b%m) l := by
      induction walk with
      | refl => exact fun _ => .refl _
      | step hb edge _ ih =>
        intro ha
        have phase := (mem_filter.mp hb).2
        exact .step (mem_range.mpr (Nat.mod_lt _ mp))
          (by simpa only [product,ite_eq_left (ha.trans phase.symm)] using edge) (ih phase)
    intro a l pos limit walk
    cases l with
    | zero => omega
    | succ l =>
      have ha := (walk.unsnoc).choose_spec.2.1
      exact inner _ _ pos limit (project walk (mem_filter.mp ha).2)

private theorem cell {m : ℕ} (mp : 0<m) (u j : ℕ) (hj : j<m) :
    (u*m+j)/m=u ∧ (u*m+j)%m=j := by
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ mp,Nat.div_eq_of_lt hj,zero_add]
  · simp [Nat.add_mod,Nat.mod_eq_of_lt hj]

theorem product_degree {G H : CH.Digraph} {n m d e : ℕ} (mp : 0<m)
    (loops : CH.Loopless G n) (outer : CH.MinOutdegreeAtLeast G n d)
    (inner : CH.MinOutdegreeAtLeast H m e) :
    CH.MinOutdegreeAtLeast (product G H m) (n*m) (d*m+e) := by
  classical
  intro a ha
  let u := a/m
  have hu : u<n := (Nat.div_lt_iff_lt_mul mp).mpr ha
  let R := (range n).filter (fun v => G u v=true)
  let E := R ×ˢ range m
  let I := (range m).filter (fun j => H (a%m) j=true)
  let heads := E.image (fun t => t.1*m+t.2) ∪ I.image (fun j => u*m+j)
  have rem (j : ℕ) (hj : j∈I) : j<m := mem_range.mp (mem_filter.mp hj).1
  have extCell (t : ℕ×ℕ) (ht : t∈E) := cell mp t.1 t.2 (mem_range.mp (mem_product.mp ht).2)
  have other (t : ℕ×ℕ) (ht : t∈E) : t.1 ≠ u := by
    have arc := (mem_filter.mp (mem_product.mp ht).1).2
    intro eq
    rw [eq,loops _ hu] at arc
    contradiction
  have dis : Disjoint (E.image (fun t => t.1*m+t.2)) (I.image (fun j => u*m+j)) := by
    apply disjoint_left.mpr
    intro v he hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,h⟩ := mem_image.mp hi
    exact other t ht ((extCell t ht).1.symm.trans
      ((congrArg (fun x => x/m) h.symm).trans (cell mp u j (rem _ hj)).1))
  have ec : (E.image (fun t => t.1*m+t.2)).card=E.card := by
    apply card_image_iff.mpr
    intro x hx y hy eq
    exact Prod.ext ((extCell x hx).1.symm.trans ((congrArg (fun z => z/m) eq).trans (extCell y hy).1))
      ((extCell x hx).2.symm.trans ((congrArg (fun z => z%m) eq).trans (extCell y hy).2))
  have size : heads.card=R.card*m+I.card := by
    dsimp only [heads]
    rw [card_union_of_disjoint dis,ec,card_product,card_range,
      card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  have enough : d*m+e ≤ heads.card := by
    rw [size]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Compose.FloorSix.out_card outer hu))
      (Compose.FloorSix.out_card inner (Nat.mod_lt _ mp))
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq enough
  refine ⟨T.toList,by simpa using card,T.nodup_toList,?_⟩
  intro b hb
  rcases mem_union.mp (sub (mem_toList.mp hb)) with he | hi
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨inside,arc⟩ := mem_filter.mp (mem_product.mp ht).1
    have h := extCell t ht
    refine ⟨(Nat.div_lt_iff_lt_mul mp).mp (by rw [h.1]; exact mem_range.mp inside),?_⟩
    have ne : a/m ≠ t.1 := (other t ht).symm
    simpa only [product,h.1,ite_eq_right ne] using arc
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := cell mp u j (rem _ hj)
    refine ⟨(Nat.div_lt_iff_lt_mul mp).mp (by rw [h.1]; exact hu),?_⟩
    simpa only [product,h.1,h.2,u,ite_true] using (mem_filter.mp hj).2

/-- A counterexample at an order and degree floor, for a fixed walk-length cutoff. -/
def Bad (q n d : ℕ) : Prop :=
  ∃ G : CH.Digraph, CH.Loopless G n ∧ CH.MinOutdegreeAtLeast G n d ∧ QFree G (range n) q

theorem bad_product {q n m d e : ℕ} (mp : 0<m) (outer : Bad q n d) (inner : Bad q m e) :
    Bad q (n*m) (d*m+e) := by
  obtain ⟨G,lg,dg,fg⟩ := outer
  obtain ⟨H,lh,dh,fh⟩ := inner
  exact ⟨product G H m,fun v _ => by simpa only [product,ite_true] using lh (v%m) (Nat.mod_lt _ mp),
    product_degree mp lg dg dh,product_free mp fg fh⟩

/-- After t further substitutions the degree multiplier is 1+n+...+n^t. -/
def multiplier (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => multiplier n t*n+1

theorem order_identity (n t : ℕ) (np : 0<n) :
    n^(t+1)=(n-1)*multiplier n t+1 := by
  have h : n-1+1=n := by omega
  induction t with
  | zero => simp [multiplier,h]
  | succ t ih =>
    rw [pow_succ,ih,multiplier]
    nlinarith only [h]

/-- The same counterexample serves as the fibre at every level. -/
theorem bad_power {q n d : ℕ} (np : 0<n) (bad : Bad q n d) (t : ℕ) :
    Bad q (n^(t+1)) (d*multiplier n t) := by
  induction t with
  | zero => simpa [multiplier] using bad
  | succ t ih =>
    simpa only [pow_succ, multiplier, Nat.mul_add, Nat.mul_one, ←Nat.mul_assoc] using
      bad_product np ih bad

/-- A theorem at any one of the exact self-product orders pulls back to its base. -/
theorem of_power {q n d t : ℕ} (np : 0<n)
    (top : Top q (d*multiplier n t) ((n-1)*multiplier n t+1)) : Top q d n := by
  intro G loop degree
  by_contra missing
  have base : Bad q n d := ⟨G,loop,degree,qfree_of_noShort loop missing⟩
  obtain ⟨E,l,e,f⟩ := bad_power np base t
  rw [order_identity n t np] at l e f
  exact ShenReachTransition.no_cycle_of_free f (top E l e)

end LeanCH.BR.LexPower

/-- info: 'LeanCH.BR.LexPower.of_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.LexPower.of_power
