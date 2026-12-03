import checkpoints.compromise_eleven_20261201.el_Remaining

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- An exact cut identity, retaining the internal arcs on both sides. -/
theorem cut_arc_identity {N R Z : Finset V} (dis : Disjoint N R) (part : N ∪ R = Z)
    (w : V → ℕ) :
    (∑ c ∈ N, ((outN adj c ∩ Z).card + w c)) + (∑ c ∈ R, w c) +
      (∑ c ∈ R, (inN adj c ∩ R).card) =
    (∑ c ∈ Z, w c) + (∑ c ∈ N, (outN adj c ∩ N).card) + ∑ c ∈ R, (inN adj c ∩ Z).card := by
  have split (S : Finset V) : (S ∩ Z).card = (S ∩ N).card + (S ∩ R).card := by
    rw [← part, inter_union_distrib_left, card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
  simp_rw [split]
  simp only [sum_add_distrib, ← part, sum_union dis]
  rw [double_count adj N R]
  omega

/-- If every pointwise lower bound is paid and their sums agree, every point is tight. -/
theorem payments_exact {ι : Type*} (S : Finset ι) (f g : ι → ℕ)
    (le : ∀ i ∈ S, f i ≤ g i) (eq : (∑ i ∈ S, f i) = ∑ i ∈ S, g i) {i : ι} (hi : i ∈ S) :
    f i = g i := by
  by_contra h
  have lt := sum_lt_sum le ⟨i, hi, lt_of_le_of_ne (le i hi) h⟩
  omega

section Nine
variable (H : Amb11 adj) (y : V) (nine : (second adj y).card = 9)
private abbrev rowDeficit (adj : V → V → Prop) [DecidableRel adj] (a : V) := 11 - (inN adj a).card
local notation "A" => outN adj y
local notation "Z" => second adj y
local notation "E" => (∑ c ∈ Z, dl adj y c)
local notation "D" => rowDeficit adj

include H nine in
/-- A nonreturning column of price four in a dense omission frame must be universal.
At the only possible equality, 26 omissions, the extra premise bounds the number of
heads of any column inside the frame. -/
theorem tight_nonreturn_universal (cap : ∑ a ∈ A, D a ≤ 9) (dense : 26 ≤ E)
    (bounded : E = 26 → ∀ v ∈ Z, uu adj y v + qq adj y v ≤ 6)
    (c : V) (non : uu adj y c = 0) (tight : qq adj y c + dl adj y c = 4) :
    dl adj y c = 0 := by
  classical
  let I := A ∩ inN adj c
  let M := A \ inN adj c
  let q := qq adj y c
  let t := dl adj y c
  have card : M.card + I.card = 11 := (card_sdiff_add_card_inter A (inN adj c)).trans (H.regular y)
  have tc : M.card = t := rfl
  have hits := sum_le_sum (s := I) (fun a ha => (show
      2*ex adj y a + 8 ≤ 3*D a + 3*q by
    have h := hit_column_charge H y nine a (mem_inter.mp ha).1 c ((mem_inN _ _ _).mp (mem_inter.mp ha).2)
    rw [non] at h
    dsimp [q,rowDeficit]
    omega))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hits
  have maxe (a : V) (ha : a ∈ A) : ex adj y a ≤ 8 := by
    have h := row_A_le_ten H y a ha
    rw [row_nine H y nine a ha] at h
    omega
  have miss := sum_le_sum (s := M) (fun a ha => maxe a (mem_sdiff.mp ha).1)
  rw [sum_const, smul_eq_mul] at miss
  have parts (f : V → ℕ) : (∑ a ∈ M, f a) + (∑ a ∈ I, f a) = ∑ a ∈ A, f a := by
    have dis : Disjoint M I := sdiff_disjoint.mono_right inter_subset_right
    have partition : M ∪ I = A := by ext a; simp [M,I]; tauto
    rw [← sum_union dis, partition]
  have defParts := parts D
  have allOmit := parts (ex adj y)
  change _ = ∑ a ∈ A, (Z \ outN adj a).card at allOmit
  rw [missing_arcs (adj := adj) A Z] at allOmit
  change (∑ a ∈ M, ex adj y a) + (∑ a ∈ I, ex adj y a) = E at allOmit
  have ihcap : ∑ a ∈ I, D a ≤ 9 := by omega
  change q+t = 4 at tight
  change t = 0
  by_contra! pos
  have qs : q ≤ 3 := by omega
  have eq : q = 3 ∧ t = 1 ∧ E = 26 := by
    interval_cases q <;> norm_num at hits <;> omega
  have allPay (a : V) (ha : a ∈ M) : 2*ex adj y a ≤ 3*D a+10 := by
    have small := maxe a (mem_sdiff.mp ha).1
    have s := card_sdiff_add_card_inter Z (outN adj a)
    change ex adj y a + (Z ∩ outN adj a).card = (Z).card at s
    rw [nine] at s
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (Z ∩ outN adj a).card by omega)
    have p := hit_column_charge H y nine a (mem_sdiff.mp ha).1 v ((mem_outN _ _ _).mp (mem_inter.mp hv).2)
    have b := bounded eq.2.2 v (mem_inter.mp hv).1
    unfold rowDeficit
    omega
  have h := sum_le_sum allPay
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
  rw [eq.1] at hits
  omega

include H nine in
/-- Four returns exhaust the omission budget and force two universal columns
to point to one another. -/
theorem nine_at_most_three_returns (cap : ∑ a ∈ A, D a ≤ 9) :
    ((Z).filter (fun v => 0 < uu adj y v)).card ≤ 3 := by
  classical
  let R := (Z).filter (fun v => 0 < uu adj y v)
  let N := Z \ R
  let price := fun c => qq adj y c + dl adj y c
  let U := N.filter (fun c => price c = 4)
  have rsub : R ⊆ Z := filter_subset _ _
  have part : N ∪ R = Z := sdiff_union_of_subset rsub
  have dis : Disjoint N R := sdiff_disjoint
  change R.card ≤ 3
  by_contra! many
  have old := nine_at_most_four_returns H y nine cap
  change R.card ≤ 4 at old
  have four : R.card = 4 := by omega
  have tight := four_returns_tight H y nine cap four
  change 26 + (∑ v ∈ R, (inN adj v ∩ R).card) ≤ E ∧
    8 + (∑ v ∈ R, (inN adj v ∩ R).card) ≤ (∑ v ∈ N, (outN adj v ∩ N).card) at tight
  have dense : 26 ≤ E := by omega
  have split := card_union_of_disjoint dis
  rw [part, nine, four] at split
  have five : N.card = 5 := by omega
  have inn := twice_internal_arcs H.noDigon N
  rw [five] at inn
  have non (v : V) (hv : v ∈ N) : uu adj y v = 0 := by
    by_contra! positive
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by omega⟩)
  have priceN (v : V) (hv : v ∈ N) : 4 ≤ price v :=
    nonreturn_price H y nine cap (by omega) v (non v hv)
  have costR (v : V) (hv : v ∈ R) : 4 + pp adj y v ≤ dl adj y v :=
    nine_return_omissions H y nine v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have nsum := sum_le_sum priceN
  rw [sum_const, smul_eq_mul, five] at nsum
  have rsum := sum_le_sum costR
  rw [sum_add_distrib, sum_const, smul_eq_mul, four] at rsum
  have ledger := cut_arc_identity (adj := adj) dis part (dl adj y)
  change (∑ v ∈ N, price v) + (∑ v ∈ R, dl adj y v) + (∑ v ∈ R, (inN adj v ∩ R).card) =
    E + (∑ v ∈ N, (outN adj v ∩ N).card) + (∑ v ∈ R, pp adj y v) at ledger
  have width (exactE : E = 26) (v : V) (vz : v ∈ Z) : uu adj y v + qq adj y v ≤ 6 := by
    by_cases ret : v ∈ R
    · have eqsum : (∑ c ∈ R, (4 + pp adj y c)) = ∑ c ∈ R, dl adj y c := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, four]
        omega
      have eq := payments_exact R _ _ costR eqsum ret
      have rc := nine_return_cost H y nine v vz (mem_filter.mp ret).2
      have uu1 : uu adj y v ≤ 1 := by omega
      have vanish : (∑ v ∈ R, (outN adj v ∩ R).card) = 0 := by
        rw [double_count adj R R]; omega
      have one := single_le_sum (f := fun c => (outN adj c ∩ R).card) (fun _ _ => Nat.zero_le _) ret
      have bound : (outN adj v ∩ N).card ≤ N.card := card_le_card inter_subset_right
      have sep : qq adj y v = (outN adj v ∩ N).card + (outN adj v ∩ R).card := by
        unfold qq; rw [← part, inter_union_distrib_left, card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
      omega
    · have vn : v ∈ N := mem_sdiff.mpr ⟨vz, ret⟩
      have eqsum : (∑ _v ∈ N, (4 : ℕ)) = ∑ v ∈ N, price v := by
        rw [sum_const, smul_eq_mul, five]; omega
      have eq := payments_exact N _ _ priceN eqsum vn
      change 4 = qq adj y v + dl adj y v at eq
      rw [non v vn]; omega
  have existsPair : 2 ≤ U.card := by
    have row (v : V) (hv : v ∈ N) : 5 ≤ price v + (if price v = 4 then 1 else 0) := by
      have := priceN v hv
      split_ifs <;> omega
    have h := sum_le_sum row
    simp only [sum_add_distrib, sum_const, smul_eq_mul, five, ← sum_filter, Nat.mul_one] at h
    have bounds := nine_omission_bound H y nine
    change 5*5 ≤ (∑ v ∈ N, price v) + U.card at h
    omega
  have universal (c : V) (hc : c ∈ U) : dl adj y c = 0 :=
    tight_nonreturn_universal H y nine cap dense width c (non c (mem_filter.mp hc).1) (mem_filter.mp hc).2
  have sends (c : V) (hc : c ∈ U) : outN adj c ∩ Z = N.erase c := by
    have hN := (mem_filter.mp hc).1
    have eq := (mem_filter.mp hc).2
    change qq adj y c + dl adj y c = 4 at eq
    rw [universal c hc, Nat.add_zero] at eq
    have all : A ⊆ inN adj c := by
      have u := universal c hc
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp u)
    apply eq_of_subset_of_card_le
    · intro r hr
      have cr := (mem_outN _ _ _).mp (mem_inter.mp hr).1
      refine mem_erase.mpr ⟨fun h => H.loopless c (h ▸ cr), mem_sdiff.mpr ⟨(mem_inter.mp hr).2, ?_⟩⟩
      intro ret
      obtain ⟨a, ha⟩ := card_pos.mp (mem_filter.mp ret).2
      exact H.noTri c r a cr ((mem_outN _ _ _).mp (mem_inter.mp ha).1) ((mem_inN _ _ _).mp (all (mem_inter.mp ha).2))
    · change (N.erase c).card ≤ qq adj y c
      rw [card_erase_of_mem hN, five, eq]
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have edge (c v : V) (hc : c ∈ U) (hv : v ∈ U) (neq : v ≠ c) : adj c v := by
    have he : v ∈ N.erase c := mem_erase.mpr ⟨neq, (mem_filter.mp hv).1⟩
    rw [← sends c hc] at he
    exact (mem_outN _ _ _).mp (mem_inter.mp he).1
  exact H.noDigon a b (edge a b ha hb ne.symm) (edge b a hb ha ne)

end Nine
end CH.CompromiseEleven

/-- info: 'CH.CompromiseEleven.nine_at_most_three_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEleven.nine_at_most_three_returns
