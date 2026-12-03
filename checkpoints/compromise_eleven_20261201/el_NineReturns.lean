import checkpoints.compromise_eleven_20261201.el_Eight
import checkpoints.compromise_generic_20261201.cg_Frame

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- Sum the triangle local degree bound over an arbitrary induced set. -/
theorem induced_arc_budget (A : Finset V) (r : ℕ)
    (positive : ∀ a ∈ A, 0 < (outN adj a ∩ A).card)
    (localBound : ∀ a ∈ A, (inN adj a ∩ A).card + (outN adj a ∩ A).card + r + 1 ≤
        A.card + ((outN adj a ∩ A).card - 1) / 3) :
    5 * (∑ a ∈ A, (outN adj a ∩ A).card) + A.card * (3*r+4) ≤ A.card * (3*A.card) := by
  have row (a : V) (ha : a ∈ A) : 3 * (inN adj a ∩ A).card + 2 * (outN adj a ∩ A).card +
      (3*r+4) ≤ 3*A.card := by have := localBound a ha; have := positive a ha; omega
  have h := sum_le_sum row
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
  rw [← double_count adj A A] at h
  linarith only [h]

/-- An oriented induced set contains at most one arc per unordered pair. -/
theorem twice_internal_arcs (noDigon : ∀ u v, adj u v → ¬ adj v u) (A : Finset V) :
    2 * (∑ a ∈ A, (outN adj a ∩ A).card) ≤ A.card * (A.card-1) := by
  have row (a : V) (ha : a ∈ A) :
      (outN adj a ∩ A).card + (inN adj a ∩ A).card ≤ A.card - 1 := by
    have hd : Disjoint (outN adj a ∩ A) (inN adj a ∩ A) := by
      apply disjoint_left.mpr
      intro v hv hv'
      exact noDigon a v ((mem_outN _ _ _).mp (mem_inter.mp hv).1)
        ((mem_inN _ _ _).mp (mem_inter.mp hv').1)
    have sub : (outN adj a ∩ A) ∪ (inN adj a ∩ A) ⊆ A.erase a := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · refine mem_erase.mpr ⟨?_, (mem_inter.mp h).2⟩
        intro e
        subst v
        have self := (mem_outN _ _ _).mp (mem_inter.mp h).1
        exact noDigon a a self self
      · refine mem_erase.mpr ⟨?_, (mem_inter.mp h).2⟩
        intro e
        subst v
        have self := (mem_inN _ _ _).mp (mem_inter.mp h).1
        exact noDigon a a self self
    simpa [card_union_of_disjoint hd, card_erase_of_mem ha] using card_le_card sub
  have h := sum_le_sum row
  rw [sum_add_distrib, ← double_count adj A A, sum_const, smul_eq_mul] at h
  omega

/-- Count missing arcs in a rectangle by their two endpoints. -/
theorem missing_arcs (A Z : Finset V) :
    ∑ a ∈ A, (Z \ outN adj a).card = ∑ c ∈ Z, (A \ inN adj c).card := by
  let nonedge := fun u v => ¬ adj u v
  have row (a : V) : Z \ outN adj a = outN nonedge a ∩ Z := by ext v; simp [nonedge, and_comm]
  have col (c : V) : A \ inN adj c = inN nonedge c ∩ A := by ext v; simp [nonedge, and_comm]
  simp_rw [row, col]
  exact double_count nonedge A Z

/-- Count outgoing arcs on one side of a cut and incoming arcs on the other.
The two occurrences of each crossing arc cancel. -/
theorem cut_degree_budget {N R Z : Finset V} (dis : Disjoint N R) (part : N ∪ R = Z)
    (w : V → ℕ) (c h : ℕ)
    (price : ∀ v ∈ N, c ≤ (outN adj v ∩ Z).card + w v)
    (cost : ∀ v ∈ R, h + (inN adj v ∩ Z).card ≤ w v) :
    c*N.card + h*R.card + (∑ v ∈ R, (inN adj v ∩ R).card) ≤
      (∑ v ∈ Z, w v) + ∑ v ∈ N, (outN adj v ∩ N).card := by
  have split (S : Finset V) : (S ∩ Z).card = (S ∩ N).card + (S ∩ R).card := by
    rw [← part, inter_union_distrib_left, card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
  have p := sum_le_sum price
  have t := sum_le_sum cost
  simp_rw [split] at p t
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at p t
  rw [double_count adj N R] at p
  rw [← part, sum_union dis]
  rw [Nat.mul_comm c, Nat.mul_comm h]
  omega

section Nine

variable (H : Amb11 adj) (y : V) (h9 : (second adj y).card = 9)

include H h9 in
theorem row_nine (a : V) (ha : a ∈ outN adj y) :
    (outN adj a ∩ outN adj y).card = 2 + ex adj y a := by
  have h := row_split adj H.noDigon y a ha
  rw [H.regular] at h
  have he := card_sdiff_add_card_inter (second adj y) (outN adj a)
  rw [inter_comm (second adj y), h9] at he
  unfold ex
  omega

include H h9 in
theorem nine_omission_bound : ∑ c ∈ second adj y, dl adj y c ≤ 28 := by
  have minRow (a : V) (ha : a ∈ outN adj y) : 2 ≤ (outN adj a ∩ outN adj y).card := by
    rw [row_nine H y h9 a ha]; omega
  have h := induced_arc_budget (outN adj y) 2 (fun a ha => by have := minRow a ha; omega)
    (fun a ha => CH.CompromiseTenLocal.local_degree_bound adj H.loopless H.noDigon H.noTri H.small
      _ 2 (by decide) minRow a ha (row_A_le_ten H y a ha))
  have eq := sum_congr rfl (fun a ha => row_nine H y h9 a ha)
  rw [eq, sum_add_distrib, sum_const, smul_eq_mul, H.regular] at h
  have equal : ∑ a ∈ outN adj y, ex adj y a = ∑ c ∈ second adj y, dl adj y c :=
    missing_arcs _ _
  omega

include H h9 in
theorem nine_return_cost (c : V) (hc : c ∈ second adj y) (hu : 0 < uu adj y c) :
    3 + pp adj y c + uu adj y c ≤ dl adj y c + (uu adj y c - 1)/3 := by
  have small : CH.CompromiseGeneric.SmallUpTo adj 11 := by
    intro T hn ht
    by_cases ten : T.card ≤ 10
    · exact H.small T hn ten
    · by_contra h
      push Not at h
      have four := H.chFour T hn (fun a ha => by have := h a ha; omega)
      omega
  have h := CH.CompromiseGeneric.return_cost adj H.loopless H.noDigon H.noTri 11 H.regular
    small hc hu
  rw [h9] at h
  change 11 + 1 + pp adj y c + uu adj y c ≤ dl adj y c + (uu adj y c - 1) / 3 + 9 at h
  omega

include H h9 in
theorem nine_return_omissions (c : V) (hc : c ∈ second adj y) (hu : 0 < uu adj y c) :
    4 + pp adj y c ≤ dl adj y c := by
  have := nine_return_cost H y h9 c hc hu
  omega

include H h9 in
theorem hit_column_charge (a : V) (ha : a ∈ outN adj y) (c : V) (hit : adj a c) :
    3 + ex adj y a ≤ (11 - (inN adj a).card) + uu adj y c + qq adj y c + (1 + ex adj y a)/3 := by
  have row := row_nine H y h9 a ha
  have g := inside_growth H y a ha (by omega)
  rw [row] at g
  have h := capture adj H.noDigon 11 H.regular H.bad y a ha c hit
  change (inN adj a).card + _ ≤ 10 + uu adj y c + qq adj y c at h
  omega

include H h9 in
theorem nonreturn_price_three (under : ∑ a ∈ outN adj y, (11 - (inN adj a).card) ≤ 9)
    (c : V) (nc : uu adj y c = 0) : 3 ≤ qq adj y c + dl adj y c := by
  classical
  let A := outN adj y
  let q := qq adj y c
  let t := dl adj y c
  let D := fun a => 11 - (inN adj a).card
  have h := sum_le_sum (s := A ∩ inN adj c) (fun a ha => (show 3-q ≤ D a by
    have price := hit_column_charge H y h9 a (mem_inter.mp ha).1 c ((mem_inN _ _ _).mp (mem_inter.mp ha).2)
    rw [nc] at price
    dsimp [q,D]
    omega))
  rw [sum_const, smul_eq_mul] at h
  have cap : ∑ a ∈ A ∩ inN adj c, D a ≤ 9 :=
    (sum_le_sum_of_subset inter_subset_left).trans under
  have card := card_sdiff_add_card_inter A (inN adj c)
  change t + (A ∩ inN adj c).card = A.card at card
  have nA : A.card = 11 := H.regular y
  rw [nA] at card
  change 3 ≤ q+t
  by_contra! low
  have nine : 9 ≤ (A ∩ inN adj c).card := by omega
  have two : q ≤ 2 := by omega
  interval_cases q <;> omega

include H h9 in
theorem nonreturn_price (under : ∑ a ∈ outN adj y, (11 - (inN adj a).card) ≤ 9)
    (many : 20 ≤ ∑ c ∈ second adj y, dl adj y c)
    (c : V) (nc : uu adj y c = 0) : 4 ≤ qq adj y c + dl adj y c := by
  classical
  let A := outN adj y
  let t := dl adj y c
  let q := qq adj y c
  let D := fun a => 11 - (inN adj a).card
  have pay (a : V) (ha : a ∈ A) (hit : adj a c) :
      3 + ex adj y a ≤ D a + q + (1 + ex adj y a)/3 := by
    simpa [D,q,nc] using hit_column_charge H y h9 a ha c hit
  change 4 ≤ q+t
  by_contra! low
  have nA : A.card = 11 := H.regular y
  change ∑ a ∈ A, D a ≤ 9 at under
  have card := card_sdiff_add_card_inter A (inN adj c)
  change t + (A ∩ inN adj c).card = A.card at card
  by_cases zero : t = 0
  · have equal : A ∩ inN adj c = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have row (a : V) (ha : a ∈ A) : 2 * ex adj y a ≤ 3 * D a + 1 := by
      have hi : a ∈ A ∩ inN adj c := equal.symm ▸ ha
      have := pay a ha ((mem_inN _ _ _).mp (mem_inter.mp hi).2)
      omega
    have total := sum_le_sum row
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul, nA] at total
    have e : ∑ a ∈ A, ex adj y a = ∑ c ∈ second adj y, dl adj y c := missing_arcs _ _
    omega
  · have row (a : V) (ha : a ∈ A ∩ inN adj c) : 3-q ≤ D a := by
      have := pay a (mem_inter.mp ha).1 ((mem_inN _ _ _).mp (mem_inter.mp ha).2)
      omega
    have total := sum_le_sum row
    rw [sum_const, smul_eq_mul] at total
    have sub : ∑ a ∈ A ∩ inN adj c, D a ≤ ∑ a ∈ A, D a := sum_le_sum_of_subset inter_subset_left
    have ht : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht with h | h | h
    all_goals
      rw [h] at card low
      have bound : q ≤ 2 := by omega
      interval_cases q <;> omega

include H h9 in
/-- At most four of the nine columns can return in a frame paying less than ten. -/
theorem nine_at_most_four_returns (under : ∑ a ∈ outN adj y, (11 - (inN adj a).card) ≤ 9) :
    ((second adj y).filter (fun c => 0 < uu adj y c)).card ≤ 4 := by
  classical
  let Z := second adj y
  let R := Z.filter (fun c => 0 < uu adj y c)
  let N := Z \ R
  have rsub : R ⊆ Z := filter_subset _ _
  have nsub : N ⊆ Z := sdiff_subset
  have partition : N ∪ R = Z := sdiff_union_of_subset rsub
  have disj : Disjoint N R := sdiff_disjoint
  have size := card_union_of_disjoint disj
  rw [partition, h9] at size
  change R.card ≤ 4
  by_contra! high
  have rpay := sum_le_sum (fun c (hc : c ∈ R) =>
    nine_return_omissions H y h9 c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at rpay
  have split : ∑ c ∈ Z, dl adj y c = (∑ c ∈ N, dl adj y c) + ∑ c ∈ R, dl adj y c := by
    rw [← sum_union disj, partition]
  have cap := nine_omission_bound H y h9
  change ∑ c ∈ Z, dl adj y c ≤ 28 at cap
  have many : 20 ≤ ∑ c ∈ Z, dl adj y c := by omega
  have nprice := sum_le_sum (fun c (hc : c ∈ N) =>
    nonreturn_price H y h9 under many c (by
      by_contra! h
      exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨nsub hc, by omega⟩)))
  rw [sum_add_distrib, sum_const, smul_eq_mul] at nprice
  have separate (c : V) : qq adj y c = (outN adj c ∩ N).card + (outN adj c ∩ R).card := by
    unfold qq
    change (outN adj c ∩ Z).card = _
    rw [← partition, inter_union_distrib_left, card_union_of_disjoint
      (disj.mono inter_subset_right inter_subset_right)]
  have qtotal : ∑ c ∈ N, qq adj y c =
      (∑ c ∈ N, (outN adj c ∩ N).card) + ∑ c ∈ R, (inN adj c ∩ N).card := by
    calc
      _ = ∑ c ∈ N, ((outN adj c ∩ N).card + (outN adj c ∩ R).card) :=
        sum_congr rfl (fun c _ => separate c)
      _ = _ := by rw [sum_add_distrib, double_count adj N R]
  have pin : ∑ c ∈ R, (inN adj c ∩ N).card ≤ ∑ c ∈ R, pp adj y c :=
    sum_le_sum (fun c _ => card_le_card (fun _ hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1, nsub (mem_inter.mp hx).2⟩))
  have inner := twice_internal_arcs H.noDigon N
  have ns : N.card ≤ 4 := by omega
  have a := Nat.mul_le_mul ns (show N.card - 1 ≤ 3 by omega)
  omega

include H h9 in
/-- Four returning columns require 26 of the 28 possible omissions. The five
remaining columns induce at least eight arcs, and every arc among the four
returning columns consumes one further unit of this same budget. -/
theorem four_returns_tight (under : ∑ a ∈ outN adj y, (11 - (inN adj a).card) ≤ 9)
    (four : ((second adj y).filter (fun c => 0 < uu adj y c)).card = 4) :
    let Z := second adj y
    let R := Z.filter (fun c => 0 < uu adj y c)
    let N := Z \ R
    26 + (∑ v ∈ R, (inN adj v ∩ R).card) ≤ ∑ c ∈ Z, dl adj y c ∧
      8 + (∑ v ∈ R, (inN adj v ∩ R).card) ≤ ∑ v ∈ N, (outN adj v ∩ N).card := by
  dsimp only
  let Z := second adj y
  let R := Z.filter (fun c => 0 < uu adj y c)
  let N := Z \ R
  have rsub : R ⊆ Z := filter_subset _ _
  have part : N ∪ R = Z := sdiff_union_of_subset rsub
  have dis : Disjoint N R := sdiff_disjoint
  have split := card_union_of_disjoint dis
  rw [part, h9] at split
  change R.card = 4 at four
  have size : N.card = 5 := by omega
  have non (v : V) (hv : v ∈ N) : uu adj y v = 0 := by
    by_contra! pos
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by omega⟩)
  have cost (v : V) (hv : v ∈ R) := nine_return_omissions H y h9 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have small := twice_internal_arcs H.noDigon N
  rw [size] at small
  have enough := cut_degree_budget dis part (dl adj y) 3 4
    (fun v hv => nonreturn_price_three H y h9 under v (non v hv)) cost
  rw [size, four] at enough
  have many : 20 ≤ ∑ c ∈ Z, dl adj y c := by omega
  have tight := cut_degree_budget dis part (dl adj y) 4 4
    (fun v hv => nonreturn_price H y h9 under many v (non v hv)) cost
  rw [size, four] at tight
  have upper := nine_omission_bound H y h9
  change (∑ c ∈ Z, dl adj y c) ≤ 28 at upper
  change 26 + (∑ v ∈ R, (inN adj v ∩ R).card) ≤ (∑ c ∈ Z, dl adj y c) ∧
    8 + (∑ v ∈ R, (inN adj v ∩ R).card) ≤ (∑ v ∈ N, (outN adj v ∩ N).card)
  omega

end Nine
end CH.CompromiseEleven

/-- info: 'CH.CompromiseEleven.nine_at_most_four_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEleven.nine_at_most_four_returns
