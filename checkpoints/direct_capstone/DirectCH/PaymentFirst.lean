import checkpoints.direct_capstone.DirectCH.PaymentWindow
import checkpoints.direct_capstone.DirectCH.Q3KirchhoffClosure
import checkpoints.direct_capstone.DirectCH.StationaryLevel

/-! # A first failure of the shared bound is prime and strongly connected -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

open Q3ClosureCore Q3KirchhoffClosure

/-- Existence at a given order with the full degree window. -/
def AtOrder (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : V → V → Prop)
    (w : V → ℝ) (t : ℝ), Fintype.card V = n ∧ Failure D w t

variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {w : V → ℝ} {t : ℝ}

/-- Collapse a module to one of its representatives. Both possible
outcomes of the block argument strictly decrease the order. -/
theorem Failure.smaller (bad : Failure D w t) {S : Finset V}
    (modu : IsModule D S) (big : 2 ≤ S.card) (lt : S.card < Fintype.card V) :
    ∃ m < Fintype.card V, AtOrder m := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Sᶜ.card by rw [card_compl]; omega)
  have miss := mem_compl.mp hz
  let J := {v : V // v = a ∨ v ∉ S}
  let f (v : V) : J := if h : v ∈ S then ⟨a,Or.inl rfl⟩ else ⟨v,Or.inr h⟩
  have fix (i : J) : f i.val = i := by
    apply Subtype.ext
    rcases i.property with e | e
    · simp [f,e,ha]
    simp [f,e]
  let _ : Nonempty J := ⟨f a⟩
  let U (i : J) := {v : V // f v = i}
  let _ : ∀ i : J, Nonempty (U i) := fun i => ⟨⟨i.val,fix i⟩⟩
  let e : Sigma U ≃ V := Equiv.sigmaFiberEquiv f
  let _ : Nonempty (Sigma U) := ⟨e.symm a⟩
  let C (x y : Sigma U) := D (e x) (e y)
  let E (i j : J) := D i.val j.val
  let H (i : J) (x y : U i) := D x.val y.val
  have cross (u v : V) (ne : f u ≠ f v) : D u v ↔ D (f u).val (f v).val := by
    by_cases hu : u ∈ S
    · have hv : v ∉ S := fun h => ne (by simp [f,hu,h])
      simpa [f,hu,hv] using (modu v hv u hu a ha).2
    by_cases hv : v ∈ S
    · simpa [f,hu,hv] using (modu u hu v hv a ha).1
    simp [f,hu,hv]
  have blocks : Blocks C E H := by
    refine ⟨fun _ _ a => ResidualFlow.isQFree_asymm (by decide : 2 ≤ 3) bad.free a,
      fun _ _ _ => Iff.rfl,?_⟩
    intro i j ij x y
    have h := cross x.val y.val (by rw [x.property,y.property]; exact ij)
    rw [x.property,y.property] at h
    exact h
  rcases blocks.descend (bad.relabel e) with ⟨i,child⟩ | outer
  · have ltU : Fintype.card (U i) < Fintype.card V := by
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      intro onto
      obtain ⟨x,hx⟩ := onto a
      obtain ⟨y,hy⟩ := onto z
      have same : f a = f z := by rw [← hx,← hy,x.property,y.property]
      have az := congrArg Subtype.val same
      have : a = z := by simpa [f,ha,miss] using az
      exact miss (this ▸ ha)
    exact ⟨_,ltU,U i,inferInstance,inferInstance,_,_,_,rfl,child⟩
  have ltJ : Fintype.card J < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    intro onto
    obtain ⟨i,hi⟩ := onto b
    have p := i.property
    rw [hi] at p
    exact p.elim (mem_erase.mp hb).1 (fun nb => nb (mem_erase.mp hb).2)
  exact ⟨_,ltJ,J,inferInstance,inferInstance,_,_,_,rfl,outer⟩

/-- A successor-closed restriction loses no outgoing mass. The
indegree part of a row can only improve on restoring outside vertices. -/
theorem Failure.closed (bad : Failure D w t)
    (S : Finset V) (ne : S.Nonempty) (closed : ∀ i ∈ S, ∀ j, D i j → j ∈ S) :
    Failure (fun i j : S => D i.val j.val) (fun i => w i.val) t := by
  let _ : Nonempty S := ne.to_subtype
  let R (i j : S) := D i.val j.val
  have le (i : S) : load R (fun j => w j.val) i = load D w i.val := by
    change (∑ j : S, if D i.val j.val then w j.val else 0) = _
    rw [sum_coe_sort S (fun j => if D i.val j then w j else 0)]
    refine sum_subset (subset_univ S) ?_
    intro j _ no
    rw [ite_eq_right (fun h => no (closed i.val i.property j h))]
  refine ⟨isQFree_subtype bad.free (· ∈ S),fun i => ?_,?_⟩
  · show 3 * load R (fun j => w j.val) i ≤ t ∧ _
    rw [le]
    exact bad.window i.val
  rintro ⟨p,hp,ok⟩
  apply bad.unpaid
  apply (iff_prices (fun j => (bad.window.pos j).le)).mpr
  intro x nx xw
  obtain ⟨i,hi⟩ := exists_row hp ok (fun j => nx j.val) (fun j => xw j.val)
  refine ⟨i.val,hi.trans ?_⟩
  let term (j) := drift D i.val j * w j + diff D i.val j * x j
  apply le_trans (b := ∑ j ∈ S, term j)
  · rw [← sum_coe_sort S term]
    apply sum_le_sum
    intro j _
    have eq : second R i j ↔ second D i.val j.val := by
      constructor
      · rintro ⟨h,a,k,b,c⟩
        exact ⟨fun e => h (Subtype.ext e),a,k.val,b,c⟩
      rintro ⟨h,a,k,b,c⟩
      exact ⟨fun e => h (congrArg Subtype.val e),a,⟨k,closed i.val i.property k b⟩,b,c⟩
    have same : diff R i j = diff D i.val j.val := by simp only [diff,eq]; rfl
    exact le_of_eq (congrArg (fun b => drift R i j * w j.val + b * x j.val) same)
  refine sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_
  intro j _ miss
  have no : ¬ D i.val j := fun h => miss (closed i.val i.property _ h)
  unfold term drift diff
  simp only [ite_eq_right no,sub_zero]
  split_ifs <;> nlinarith [bad.window.pos j,nx j]

theorem Failure.strong (bad : Failure D w t)
    (prior : ∀ m < Fintype.card V, ¬ AtOrder m) : IsStronglyConnected D := by
  intro a b
  let S := univ.filter fun j => ∃ k : ℕ, hasWalk D k a j
  have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,0,rfl⟩⟩
  have closed : ∀ i ∈ S, ∀ j, D i j → j ∈ S := by
    intro i hi j ij
    obtain ⟨k,walk⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,k+1,?_⟩
    have step (m : ℕ) (u) (h : hasWalk D m u i) : hasWalk D (m+1) u j := by
      induction m generalizing u with
      | zero =>
        have e : u = i := h
        exact ⟨j,by rw [e]; exact ij,rfl⟩
      | succ m ih =>
        obtain ⟨v,e,p⟩ := h
        exact ⟨v,e,ih _ p⟩
    exact step k a walk
  by_contra hn
  have miss : b ∉ S := fun hb => hn (mem_filter.mp hb).2
  have lt : Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun onto => by obtain ⟨y,e⟩ := onto b; exact miss (e ▸ y.property))
  exact prior _ lt ⟨S,inferInstance,ne.to_subtype,_,_,_,rfl,bad.closed S ne closed⟩

/-- The inequalities are strict at every row for one common price.
The quotient may have unequal weights even if the seed is regular. -/
theorem prime_obstruction {n : ℕ} (seed : AtOrder n) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (E : U → U → Prop) (z : U → ℝ)
      (s : ℝ) (x : U → ℝ),
      Fintype.card U ≤ n ∧ (∀ m < Fintype.card U, ¬ AtOrder m) ∧
      IsQFree E 3 ∧ IsStronglyConnected E ∧
      (∀ S : Finset U, IsModule E S → 2 ≤ S.card → S.card < Fintype.card U → False) ∧
      Window E z s ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ z j) ∧ ∀ i, score E z x i < 0 := by
  classical
  have ex : ∃ m, AtOrder m := ⟨n,seed⟩
  obtain ⟨U,fin,ne,E,z,s,card,bad⟩ := Nat.find_spec ex
  have prior : ∀ m < Fintype.card U, ¬ AtOrder m := by
    rw [card]
    exact fun _ h => Nat.find_min ex h
  have prime : ∀ S : Finset U, IsModule E S → 2 ≤ S.card → S.card < Fintype.card U → False := by
    intro S modS large lt
    obtain ⟨m,hm,f⟩ := bad.smaller modS large lt
    exact prior m hm f
  have hx := mt (iff_prices (D := E) (fun j => (bad.window.pos j).le)).mpr bad.unpaid
  push Not at hx
  obtain ⟨x,nx,xw,neg⟩ := hx
  exact ⟨U,fin,ne,E,z,s,x,card.le.trans (Nat.find_min' ex seed),prior,bad.free,
    bad.strong prior,prime,bad.window,nx,xw,neg⟩

/-- Any literal order violation after trimming to outdegree r starts
the descent with unit weights and threshold 3r. -/
theorem start [DecidableRel D] {r : ℕ} (free : IsQFree D 3)
    (reg : ResidualFlow.IsOutRegular D r) (small : Fintype.card V ≤ 3 * r) :
    AtOrder (Fintype.card V) := by
  refine ⟨V,inferInstance,inferInstance,D,fun _ => 1,3 * (r : ℝ),rfl,free,?_,?_⟩
  · intro i
    have deg : load D (fun _ => 1) i = (r : ℝ) := by
      have c := congrArg (fun m : ℕ => (m : ℝ)) (reg i)
      simpa [load,outN,← sum_filter] using c
    rw [deg]
    exact ⟨le_rfl,by linarith⟩
  rintro ⟨p,hp,ok⟩
  exact small.not_gt (order free hp ok (fun i => (reg i).ge))

/-- The literal conjecture feeds directly into the finite descent. -/
theorem of_not_CH3 (fail : ¬ CaccettaHaggkvistFixedQ 3) : ∃ n, AtOrder n := by
  by_contra! no
  apply fail
  refine literal_CH3_of_stationary_level fun r _ U _ _ _ E _ small free reg _ _ _ _ => ?_
  exact (no (Fintype.card U) (start free reg small)).elim

end
end LeanCH.DirectCapstone.SharedPayment
