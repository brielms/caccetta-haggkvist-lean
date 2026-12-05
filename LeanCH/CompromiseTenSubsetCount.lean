module

public import LeanCH.CompromiseTenTwoException

set_option linter.style.header false

/-! A degree count on a subset of the second neighbours of a ten/eight frame.

If every vertex of `S` has a head inside `S`, the local degree bound with minimum degree one,
summed over `S`, bounds the number of arcs inside `S`. Stated against per-vertex lower bounds
`b v ≤ 3` on the number of heads in `Z`, the arcs that leave `S` inside `Z` are the only loss. -/

open Finset CH.CompromiseSeven CH.CompromiseTenLocal
public section

namespace CH.CompromiseTenFrame.Frame

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {adj : V → V → Prop} [DecidableRel adj]

theorem subset_count (H : Ambient adj) (S : Finset V) (size : S.card ≤ 10)
    (positive : ∀ v ∈ S, 1 ≤ (outN adj v ∩ S).card) :
    2 * ∑ v ∈ S, (outN adj v ∩ S).card + 2 * S.card ≤
      S.card * S.card + ∑ v ∈ S, ((outN adj v ∩ S).card - 1) / 3 := by
  have point (v : V) (hv : v ∈ S) :
      (inN adj v ∩ S).card + (outN adj v ∩ S).card + 1 + 1 ≤
        S.card + ((outN adj v ∩ S).card - 1) / 3 :=
    local_degree_bound adj H.loopless H.noDigon H.noTri H.small S 1 le_rfl positive v hv
      ((card_le_card inter_subset_right).trans size)
  have total := sum_le_sum point
  have count := double_count adj S S
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at total
  omega

theorem subset_base (H : Ambient adj) (S : Finset V) (size : S.card ≤ 10)
    (positive : ∀ v ∈ S, 1 ≤ (outN adj v ∩ S).card) (b l : V → ℕ)
    (lower : ∀ v ∈ S, b v ≤ (outN adj v ∩ S).card + l v) (three : ∀ v ∈ S, b v ≤ 3) :
    2 * ∑ v ∈ S, b v + 2 * S.card ≤ S.card * S.card + 2 * ∑ v ∈ S, l v := by
  have base := subset_count H S size positive
  have point (v : V) (hv : v ∈ S) :
      2 * b v + ((outN adj v ∩ S).card - 1) / 3 ≤ 2 * (outN adj v ∩ S).card + 2 * l v := by
    have := lower v hv
    have := three v hv
    have := positive v hv
    omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum] at total
  omega

/-- The count inside a frame: the loss is the number of arcs from `S` to the rest of `Z`. -/
theorem frame_subset_count (H : Ambient adj) (f : Frame adj) (S : Finset V) (hS : S ⊆ f.Z)
    (positive : ∀ v ∈ S, 1 ≤ (outN adj v ∩ S).card) (b : V → ℕ)
    (lower : ∀ v ∈ S, b v ≤ f.zOut v) (three : ∀ v ∈ S, b v ≤ 3) :
    2 * ∑ v ∈ S, b v + 2 * S.card ≤
      S.card * S.card + 2 * ∑ y ∈ f.Z \ S, (inN adj y ∩ S).card := by
  have size : S.card ≤ 10 := (card_le_card hS).trans (by rw [f.cardZ]; omega)
  have split (v : V) : f.zOut v = (outN adj v ∩ S).card + (outN adj v ∩ (f.Z \ S)).card := by
    have union : outN adj v ∩ f.Z = (outN adj v ∩ S) ∪ (outN adj v ∩ (f.Z \ S)) := by
      rw [← inter_union_distrib_left, union_sdiff_of_subset hS]
    have disj : Disjoint (outN adj v ∩ S) (outN adj v ∩ (f.Z \ S)) :=
      disjoint_left.mpr (fun x hx hx' =>
        (mem_sdiff.mp (mem_inter.mp hx').2).2 (mem_inter.mp hx).2)
    change (outN adj v ∩ f.Z).card = _
    rw [union, card_union_of_disjoint disj]
  have base := subset_base H S size positive b (fun v => (outN adj v ∩ (f.Z \ S)).card)
    (fun v hv => by rw [← split v]; exact lower v hv) three
  have count := double_count adj S (f.Z \ S)
  rw [count] at base
  exact base

/-! ### Four exceptional columns

An undercharged frame cannot have four exceptional columns. Paper proof in the working notes
(`checkpoints/compromise_ten_20261125/FourColumns_Proof.md`). -/

/-- Exceptional columns with a head in `A`. -/
@[expose] def returning (f : Frame adj) := f.exceptional.filter (fun z => 1 ≤ f.aOut z)

theorem inner_arcs (H : Ambient adj) (S : Finset V) :
    2 * ∑ v ∈ S, (outN adj v ∩ S).card + S.card ≤ S.card * S.card := by
  have point (v : V) (hv : v ∈ S) :
      (outN adj v ∩ S).card + (inN adj v ∩ S).card + 1 ≤ S.card := by
    have disj : Disjoint (outN adj v ∩ S) (inN adj v ∩ S) := disjoint_left.mpr (fun x hx hx' =>
      H.noDigon v x ((mem_outN adj v x).mp (mem_inter.mp hx).1)
        ((mem_inN adj v x).mp (mem_inter.mp hx').1))
    have notMem : v ∉ (outN adj v ∩ S) ∪ (inN adj v ∩ S) := by
      intro h
      rcases mem_union.mp h with h | h
      · exact H.loopless v ((mem_outN adj v v).mp (mem_inter.mp h).1)
      · exact H.loopless v ((mem_inN adj v v).mp (mem_inter.mp h).1)
    have sub : insert v ((outN adj v ∩ S) ∪ (inN adj v ∩ S)) ⊆ S :=
      insert_subset hv (union_subset inter_subset_right inter_subset_right)
    have c := card_le_card sub
    rw [card_insert_of_notMem notMem, card_union_of_disjoint disj] at c
    exact c
  have total := sum_le_sum point
  have count := double_count adj S S
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at total
  omega

theorem all_pay (f : Frame adj) (pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9) :
    10 ≤ ∑ a ∈ f.A, (10 - (inN adj a).card) := by
  have point (a : V) (ha : a ∈ f.A) : 1 ≤ 10 - (inN adj a).card := by
    have := pay a ha
    omega
  have total := sum_le_sum point
  simp only [sum_const, smul_eq_mul, mul_one, f.cardA] at total
  exact total

theorem four_budget (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4) :
    (∑ z ∈ f.exceptional, f.omission z) + (∑ z ∈ f.good, f.omission z) ≤ 18 ∧
      f.good.card = 4 ∧ (∀ z ∈ f.exceptional, 4 ≤ f.omission z) ∧
      16 ≤ ∑ z ∈ f.exceptional, f.omission z := by
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have split := sum_sdiff (f := fun z => f.omission z) goodZ
  have total := f.total_le_eighteen H
  change (∑ z ∈ f.Z, f.omission z) ≤ 18 at total
  have cards := card_sdiff_add_card_eq_card goodZ
  have exc4 : ∀ z ∈ f.exceptional, 4 ≤ f.omission z := by
    intro z hz
    rw [f.exceptional_eq_filter] at hz
    exact (mem_filter.mp hz).2
  have low := sum_le_sum exc4
  simp only [sum_const, smul_eq_mul, four] at low
  refine ⟨?_, ?_, exc4, by omega⟩
  · change (∑ z ∈ f.Z \ f.good, f.omission z) + _ ≤ 18
    rw [split]
    exact total
  · change (f.Z \ f.good).card = 4 at four
    rw [f.cardZ] at cards
    omega

theorem four_omission_six (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4)
    (w : V) (hw : w ∈ f.exceptional) :
    f.omission w + 12 + (∑ z ∈ f.good, f.omission z) ≤ 18 := by
  obtain ⟨budget, _, exc4, _⟩ := f.four_budget H four
  have split := add_sum_erase f.exceptional (fun z => f.omission z) hw
  have rest : ∀ z ∈ f.exceptional.erase w, 4 ≤ f.omission z :=
    fun z hz => exc4 z (mem_of_mem_erase hz)
  have low := sum_le_sum rest
  simp only [sum_const, smul_eq_mul, card_erase_of_mem hw, four] at low
  change f.omission w + ∑ z ∈ f.exceptional.erase w, f.omission z =
    ∑ z ∈ f.exceptional, f.omission z at split
  omega

theorem return_cost (H : Ambient adj) (f : Frame adj) (y : V) (hy : y ∈ f.Z)
    (ret : 1 ≤ f.aOut y) :
    (inN adj y ∩ f.Z).card + 4 ≤ f.omission y ∧
      (2 ≤ f.aOut y → (inN adj y ∩ f.Z).card + 5 ≤ f.omission y) := by
  have bound := f.return_predecessor_bound H y hy ret
  constructor
  · omega
  · intro two
    omega

theorem return_budget (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4) :
    (∑ y ∈ f.returning, (inN adj y ∩ f.Z).card) + (∑ z ∈ f.good, f.omission z) ≤ 2 := by
  obtain ⟨budget, _, exc4, _⟩ := f.four_budget H four
  have point (x : V) (hx : x ∈ f.exceptional) :
      (if 1 ≤ f.aOut x then (inN adj x ∩ f.Z).card else 0) + 4 ≤ f.omission x := by
    split_ifs with ret
    · exact (f.return_cost H x (mem_sdiff.mp hx).1 ret).1
    · have := exc4 x hx
      omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, sum_const, smul_eq_mul, four] at total
  rw [← sum_filter] at total
  change (∑ y ∈ f.returning, (inN adj y ∩ f.Z).card) + 4 * 4 ≤ _ at total
  omega

theorem goods_three (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9) :
    ∀ g ∈ f.good, 3 ≤ f.zOut g := by
  intro g hg
  have minimum := f.undercharged_good_minimum H under g hg
  by_contra small
  have two : f.zOut g = 2 := by omega
  have bound := f.good_two_positive_bound H g hg two
  have retB := f.return_budget H four
  have single := single_le_sum (f := fun z => f.omission z) (fun z _ => Nat.zero_le _) hg
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [four]; omega : 0 < f.exceptional.card)
  have big : 4 ≤ f.omission x := (f.four_budget H four).2.2.1 x hx
  have column := f.positive_column_count x (mem_sdiff.mp hx).1
  change f.omission g ≤ ∑ z ∈ f.good, f.omission z at single
  omega

theorem good_arcs (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4) :
    (∑ g ∈ f.good, f.zOut g) ≤ 6 + ∑ x ∈ f.exceptional, (inN adj x ∩ f.good).card := by
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have goodCard := (f.four_budget H four).2.1
  have split (g : V) :
      f.zOut g = (outN adj g ∩ f.good).card + (outN adj g ∩ f.exceptional).card := by
    have union : outN adj g ∩ f.Z = (outN adj g ∩ f.good) ∪ (outN adj g ∩ (f.Z \ f.good)) := by
      rw [← inter_union_distrib_left, union_sdiff_of_subset goodZ]
    have disj : Disjoint (outN adj g ∩ f.good) (outN adj g ∩ (f.Z \ f.good)) :=
      disjoint_left.mpr (fun x hx hx' =>
        (mem_sdiff.mp (mem_inter.mp hx').2).2 (mem_inter.mp hx).2)
    change (outN adj g ∩ f.Z).card = _ + (outN adj g ∩ (f.Z \ f.good)).card
    rw [union, card_union_of_disjoint disj]
  have inner := inner_arcs H f.good
  have count := double_count adj f.good f.exceptional
  rw [sum_congr rfl (fun g _ => split g), sum_add_distrib, count]
  rw [goodCard] at inner
  omega

/-- A row that misses a column of `Z` is a positive row. -/
theorem positive_of_miss (f : Frame adj) (a z : V) (hz : z ∈ f.Z) (miss : ¬ adj a z) :
    1 ≤ f.extra a :=
  card_pos.mpr ⟨z, mem_sdiff.mpr ⟨hz, fun edge => miss ((mem_outN adj a z).mp edge)⟩⟩

/-- A column missed by no row is a head of every row. -/
theorem full_column (f : Frame adj) (z : V) (zero : f.omission z = 0) (a : V) (ha : a ∈ f.A) :
    adj a z := by
  have empty : f.A \ inN adj z = ∅ := card_eq_zero.mp zero
  have sub := sdiff_eq_empty_iff_subset.mp empty
  exact (mem_inN adj z a).mp (sub ha)

/-- Columns outside the returning set have no head in `A`. -/
theorem nonreturning_zero (H : Ambient adj) (f : Frame adj) (z : V) (hz : z ∈ f.Z)
    (outside : z ∉ f.returning) : f.aOut z = 0 := by
  by_cases hg : z ∈ f.good
  · exact f.good_return_zero H z hg
  · by_contra pos
    exact outside (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz, hg⟩, by omega⟩)

/-- Step A: a non-returning exceptional column with at most one head in `Z`. -/
theorem four_low_nonreturn (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9)
    (w : V) (hw : w ∈ f.exceptional) (noReturn : f.aOut w = 0) (low : f.zOut w ≤ 1) : False := by
  obtain ⟨budget, goodCard, exc4, excSum⟩ := f.four_budget H four
  have wZ : w ∈ f.Z := (mem_sdiff.mp hw).1
  have goods := f.goods_three H four under
  have om6 := f.four_omission_six H four w hw
  have two (a : V) (ha : a ∈ f.A) (edge : adj a w) : (inN adj a).card + 1 ≤ 9 :=
    f.head_deficit H a ha w edge 1 (by have := f.inside_at_least_two H a ha; omega)
  have three (a : V) (ha : a ∈ f.A) (edge : adj a w) (pos : 1 ≤ f.extra a) :
      (inN adj a).card + 2 ≤ 9 :=
    f.head_deficit H a ha w edge 2 (by have := f.inside_extra_positive H a ha pos; omega)
  let W := f.A.filter (fun a => adj a w)
  have cardW : W.card + f.omission w = 10 := by
    have split := card_sdiff_add_card_inter f.A (inN adj w)
    have same : f.A ∩ inN adj w = W := by
      ext a
      simp only [W, mem_inter, mem_filter, mem_inN]
    rw [same, f.cardA] at split
    change f.omission w + W.card = 10 at split
    omega
  by_cases five : f.omission w ≤ 5
  · have lowerW : ∀ a ∈ W, 2 ≤ 10 - (inN adj a).card := by
      intro a ha
      have := two a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      omega
    have sumW := sum_le_sum lowerW
    have upper := sum_le_sum_of_subset (f := fun a => 10 - (inN adj a).card)
      (filter_subset (fun a => adj a w) f.A)
    simp only [sum_const, smul_eq_mul] at sumW
    change W.card * 2 ≤ ∑ a ∈ W, (10 - (inN adj a).card) at sumW
    change (∑ a ∈ W, (10 - (inN adj a).card)) ≤ _ at upper
    omega
  · have goodZero : ∀ g ∈ f.good, f.omission g = 0 := by
      have zero : (∑ z ∈ f.good, f.omission z) = 0 := by omega
      exact sum_eq_zero_iff.mp zero
    have others : ∀ x ∈ f.exceptional, x ≠ w → f.omission x = 4 := by
      intro x hx xw
      have split := add_sum_erase f.exceptional (fun z => f.omission z) hw
      have xe : x ∈ f.exceptional.erase w := mem_erase.mpr ⟨xw, hx⟩
      have split2 := add_sum_erase (f.exceptional.erase w) (fun z => f.omission z) xe
      have rest : ∀ z ∈ (f.exceptional.erase w).erase x, 4 ≤ f.omission z :=
        fun z hz => exc4 z (mem_of_mem_erase (mem_of_mem_erase hz))
      have lowR := sum_le_sum rest
      simp only [sum_const, smul_eq_mul, card_erase_of_mem xe, card_erase_of_mem hw, four]
        at lowR
      have := exc4 x hx
      change f.omission w + ∑ z ∈ f.exceptional.erase w, f.omission z =
        ∑ z ∈ f.exceptional, f.omission z at split
      change f.omission x + ∑ z ∈ (f.exceptional.erase w).erase x, f.omission z =
        ∑ z ∈ f.exceptional.erase w, f.omission z at split2
      omega
    by_cases some3 : ∃ g ∈ f.good, f.zOut g = 3
    · obtain ⟨g, hg, q3⟩ := some3
      have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := by
        intro a ha
        by_cases edge : adj a w
        · have := two a ha edge
          omega
        · have pos := f.positive_of_miss a w wZ edge
          have inside := f.inside_extra_positive H a ha pos
          have := f.head_deficit H a ha g (f.full_column g (goodZero g hg) a ha) 0
            (by rw [f.good_return_zero H g hg, q3]; omega)
          omega
      have := f.all_pay pay
      omega
    · have allFour : ∀ g ∈ f.good, 4 ≤ f.zOut g := by
        intro g hg
        have := goods g hg
        by_contra h
        exact some3 ⟨g, hg, by omega⟩
      have arcs := f.good_arcs H four
      have sumG := sum_le_sum allFour
      simp only [sum_const, smul_eq_mul, goodCard] at sumG
      have retZero : ∀ x ∈ f.exceptional, 1 ≤ f.aOut x → (inN adj x ∩ f.good).card = 0 := by
        intro x hx ret
        have xw : x ≠ w := by
          intro e
          rw [e] at ret
          omega
        have cost := (f.return_cost H x (mem_sdiff.mp hx).1 ret).1
        have om := others x hx xw
        have sub : (inN adj x ∩ f.good).card ≤ (inN adj x ∩ f.Z).card :=
          card_le_card (inter_subset_inter_left (filter_subset _ _ : f.good ⊆ f.Z))
        omega
      have each : ∀ x ∈ f.exceptional,
          (inN adj x ∩ f.good).card ≤ if 1 ≤ f.aOut x then 0 else 4 := by
        intro x hx
        split_ifs with ret
        · exact (retZero x hx ret).le
        · exact (card_le_card inter_subset_right).trans goodCard.le
      have tot := sum_le_sum each
      have parts := card_filter_add_card_filter_not (s := f.exceptional)
        (fun z => 1 ≤ f.aOut z)
      rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul] at tot
      change f.returning.card + _ = _ at parts
      have rtSmall : f.returning.card ≤ 1 := by
        rw [four] at parts
        omega
      rcases Nat.eq_zero_or_pos f.returning.card with empty | pos
      · have rtE : f.returning = ∅ := card_eq_zero.mp empty
        have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := fun a ha =>
          f.zero_return_heads_deficient H a ha (fun z hz =>
            f.nonreturning_zero H z (mem_inter.mp hz).2 (by rw [rtE]; exact notMem_empty z))
        have := f.all_pay pay
        omega
      · obtain ⟨y, hy⟩ := card_eq_one.mp (by omega : f.returning.card = 1)
        have yR : y ∈ f.returning := by rw [hy]; exact mem_singleton_self y
        have yX : y ∈ f.exceptional := (mem_filter.mp yR).1
        have yRet : 1 ≤ f.aOut y := (mem_filter.mp yR).2
        have yw : y ≠ w := by
          intro e
          rw [e] at yRet
          omega
        have omy : f.omission y = 4 := others y yX yw
        have yZ : y ∈ f.Z := (mem_sdiff.mp yX).1
        have lower (a : V) (ha : a ∈ f.A) :
            (if adj a w then 2 else 0 : ℕ) + (if adj a y then 0 else 1 : ℕ) ≤
              10 - (inN adj a).card := by
          by_cases ew : adj a w <;> by_cases ey : adj a y
          · rw [ite_eq_left ew, ite_eq_left ey]
            have := two a ha ew
            omega
          · rw [ite_eq_left ew, ite_eq_right ey]
            have pos := f.positive_of_miss a y yZ ey
            have := three a ha ew pos
            omega
          · rw [ite_eq_right ew, ite_eq_left ey]
            omega
          · rw [ite_eq_right ew, ite_eq_right ey]
            have := f.zero_return_heads_deficient H a ha (fun z hz =>
              f.nonreturning_zero H z (mem_inter.mp hz).2 (by
                rw [hy, mem_singleton]
                intro e
                rw [e] at hz
                exact ey ((mem_outN adj a y).mp (mem_inter.mp hz).1)))
            omega
        have total := sum_le_sum lower
        rw [sum_add_distrib] at total
        have s1 : ∑ a ∈ f.A, (if adj a w then 2 else 0 : ℕ) = 2 * W.card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ a ∈ f.A, (if adj a y then 0 else 1 : ℕ) = f.omission y := by
          have same : f.A \ inN adj y = f.A.filter (fun a => ¬ adj a y) := by
            ext a
            simp only [mem_sdiff, mem_filter, mem_inN]
          change _ = (f.A \ inN adj y).card
          rw [same, card_filter]
          exact sum_congr rfl (fun a _ => by by_cases h : adj a y <;> simp [h])
        rw [s1, s2] at total
        omega

/-- Step B1: if every non-returning exception has two heads in `Z`, at most one exception
returns. -/
theorem four_two_returns (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9)
    (high : ∀ x ∈ f.exceptional, f.aOut x = 0 → 2 ≤ f.zOut x)
    (big : 2 ≤ f.returning.card) : False := by
  obtain ⟨_, goodCard, _, _⟩ := f.four_budget H four
  have goods := f.goods_three H four under
  have retB := f.return_budget H four
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have rtX : f.returning ⊆ f.exceptional := filter_subset _ _
  have rtZ : f.returning ⊆ f.Z := rtX.trans sdiff_subset
  let M := f.Z \ f.returning
  have MZ : M ⊆ f.Z := sdiff_subset
  have rest : f.Z \ M = f.returning := Finset.sdiff_sdiff_eq_self rtZ
  have cardM : M.card + f.returning.card = 8 := by
    have := card_sdiff_add_card_eq_card rtZ
    rw [f.cardZ] at this
    exact this
  have rtFour : f.returning.card ≤ 4 := (card_le_card rtX).trans four.le
  have goodM : f.good ⊆ M := by
    intro g hg
    refine mem_sdiff.mpr ⟨goodZ hg, fun hr => ?_⟩
    exact (mem_sdiff.mp (rtX hr)).2 hg
  have qTwo (v : V) (hv : v ∈ M) : 2 ≤ f.zOut v := by
    obtain ⟨vZ, vR⟩ := mem_sdiff.mp hv
    by_cases hg : v ∈ f.good
    · have := goods v hg
      omega
    · exact high v (mem_sdiff.mpr ⟨vZ, hg⟩) (f.nonreturning_zero H v vZ vR)
  let b : V → ℕ := fun v => if v ∈ f.good then 3 else 2
  have bLower (v : V) (hv : v ∈ M) : b v ≤ f.zOut v := by
    by_cases hg : v ∈ f.good
    · simp only [b, ite_eq_left hg]
      exact goods v hg
    · simp only [b, ite_eq_right hg]
      exact qTwo v hv
  have bThree (v : V) (_ : v ∈ M) : b v ≤ 3 := by
    by_cases hg : v ∈ f.good <;> simp [b, hg]
  have sumB : ∑ v ∈ M, b v = 2 * M.card + 4 := by
    have same : M.filter (fun v => v ∈ f.good) = f.good := by
      ext v
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨goodM h, h⟩⟩
    have parts := card_filter_add_card_filter_not (s := M) (fun v => v ∈ f.good)
    rw [same, goodCard] at parts
    change ∑ v ∈ M, (if v ∈ f.good then 3 else 2) = _
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, same, goodCard]
    omega
  have lossBound : ∑ y ∈ f.returning, (inN adj y ∩ M).card ≤ 2 := by
    have each : ∀ y ∈ f.returning, (inN adj y ∩ M).card ≤ (inN adj y ∩ f.Z).card :=
      fun y _ => card_le_card (inter_subset_inter_left MZ)
    have := sum_le_sum each
    omega
  have cases3 : f.returning.card = 2 ∨ f.returning.card = 3 ∨ f.returning.card = 4 := by omega
  by_cases positive : ∀ v ∈ M, 1 ≤ (outN adj v ∩ M).card
  · have count := f.frame_subset_count H M MZ positive b bLower bThree
    rw [rest, sumB] at count
    rcases cases3 with k | k | k
    · have mc : M.card = 6 := by omega
      rw [mc] at count
      omega
    · have mc : M.card = 5 := by omega
      rw [mc] at count
      omega
    · have mc : M.card = 4 := by omega
      rw [mc] at count
      omega
  · push Not at positive
    obtain ⟨v, hv, zeroOut⟩ := positive
    have splitZ (u : V) :
        f.zOut u = (outN adj u ∩ M).card + (outN adj u ∩ f.returning).card := by
      have union : outN adj u ∩ f.Z = (outN adj u ∩ M) ∪ (outN adj u ∩ f.returning) := by
        rw [← inter_union_distrib_left, sdiff_union_of_subset rtZ]
      have disj : Disjoint (outN adj u ∩ M) (outN adj u ∩ f.returning) :=
        disjoint_left.mpr (fun x hx hx' =>
          (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx').2)
      change (outN adj u ∩ f.Z).card = _
      rw [union, card_union_of_disjoint disj]
    have count := double_count adj M f.returning
    have splitV := add_sum_erase M (fun u => (outN adj u ∩ f.returning).card) hv
    have vTwo := qTwo v hv
    have vz := splitZ v
    change (outN adj v ∩ f.returning).card +
      ∑ u ∈ M.erase v, (outN adj u ∩ f.returning).card =
        ∑ u ∈ M, (outN adj u ∩ f.returning).card at splitV
    have restZero : ∑ u ∈ M.erase v, (outN adj u ∩ f.returning).card = 0 := by omega
    have noLoss := sum_eq_zero_iff.mp restZero
    have vBad : v ∉ f.good := fun hg => by
      have := goods v hg
      omega
    let S := M.erase v
    have SM : S ⊆ M := erase_subset _ _
    have near (u : V) (hu : u ∈ S) : f.zOut u ≤ (outN adj u ∩ S).card + 1 := by
      have zero := noLoss u hu
      have sub : outN adj u ∩ M ⊆ insert v (outN adj u ∩ S) := by
        intro x hx
        by_cases xv : x = v
        · rw [xv]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hx).1,
            mem_erase.mpr ⟨xv, (mem_inter.mp hx).2⟩⟩)
      have c := (card_le_card sub).trans (card_insert_le _ _)
      have := splitZ u
      omega
    have positiveS : ∀ u ∈ S, 1 ≤ (outN adj u ∩ S).card := by
      intro u hu
      have := near u hu
      have := qTwo u (SM hu)
      omega
    have sizeS : S.card ≤ 10 := (card_le_card (SM.trans MZ)).trans (by rw [f.cardZ]; omega)
    have count2 := subset_base H S sizeS positiveS b (fun _ => 1)
      (fun u hu => (bLower u (SM hu)).trans (near u hu)) (fun u hu => bThree u (SM hu))
    have sumS := add_sum_erase M b hv
    have bv : b v = 2 := by simp [b, vBad]
    have cardS : S.card + 1 = M.card := card_erase_add_one hv
    simp only [sum_const, smul_eq_mul, mul_one] at count2
    change 2 * ∑ u ∈ M.erase v, b u + 2 * S.card ≤ S.card * S.card + 2 * S.card at count2
    rcases cases3 with k | k | k
    · have sc : S.card = 5 := by omega
      rw [sc] at count2
      omega
    · have sc : S.card = 4 := by omega
      rw [sc] at count2
      omega
    · have sc : S.card = 3 := by omega
      rw [sc] at count2
      omega

/-- Steps B2 and B3: exactly one exception returns. -/
theorem four_one_return (H : Ambient adj) (f : Frame adj) (four : f.exceptional.card = 4)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9)
    (high : ∀ x ∈ f.exceptional, f.aOut x = 0 → 2 ≤ f.zOut x)
    (w : V) (single : f.returning = {w}) : False := by
  obtain ⟨budget, goodCard, exc4, excSum⟩ := f.four_budget H four
  have goods := f.goods_three H four under
  have retB := f.return_budget H four
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have wR : w ∈ f.returning := by
    rw [single]
    exact mem_singleton_self w
  have wX : w ∈ f.exceptional := (mem_filter.mp wR).1
  have wRet : 1 ≤ f.aOut w := (mem_filter.mp wR).2
  have wZ : w ∈ f.Z := (mem_sdiff.mp wX).1
  have wBad : w ∉ f.good := (mem_sdiff.mp wX).2
  have om6 := f.four_omission_six H four w wX
  have quiet (z : V) (hz : z ∈ f.Z) (ne : z ≠ w) : f.aOut z = 0 :=
    f.nonreturning_zero H z hz (by rw [single, mem_singleton]; exact ne)
  have qTwo (z : V) (hz : z ∈ f.Z) (ne : z ≠ w) : 2 ≤ f.zOut z := by
    by_cases hg : z ∈ f.good
    · have := goods z hg
      omega
    · exact high z (mem_sdiff.mpr ⟨hz, hg⟩) (quiet z hz ne)
  have noReturnPay (a : V) (ha : a ∈ f.A) (miss : ¬ adj a w) : (inN adj a).card ≤ 9 :=
    f.zero_return_heads_deficient H a ha (fun z hz => quiet z (mem_inter.mp hz).2 (by
      intro e
      rw [e] at hz
      exact miss ((mem_outN adj a w).mp (mem_inter.mp hz).1)))
  by_cases hq : 2 ≤ f.zOut w
  · have minimum : ∀ z ∈ f.Z, 2 ≤ f.zOut z := by
      intro z hz
      by_cases e : z = w
      · rw [e]
        exact hq
      · exact qTwo z hz e
    have twos := f.four_twos H minimum
    have sub : f.Z.filter (fun z => f.zOut z = 2) ⊆ f.exceptional := by
      intro z hz
      obtain ⟨zZ, q2⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨zZ, fun hg => ?_⟩
      have := goods z hg
      omega
    have eq := eq_of_subset_of_card_le sub (by rw [four]; exact twos)
    have excTwo : ∀ x ∈ f.exceptional, f.zOut x = 2 := by
      intro x hx
      rw [← eq] at hx
      exact (mem_filter.mp hx).2
    have edges := f.z_edge_budget H minimum
    have split := sum_sdiff (f := fun z => f.zOut z) goodZ
    have sumX : ∑ z ∈ f.exceptional, f.zOut z = 8 := by
      rw [sum_congr rfl excTwo, sum_const, smul_eq_mul, four]
    change (∑ z ∈ f.exceptional, f.zOut z) + ∑ z ∈ f.good, f.zOut z = ∑ z ∈ f.Z, f.zOut z
      at split
    have fullGood : ∃ g ∈ f.good, f.omission g = 0 ∧ f.zOut g = 3 := by
      by_contra none
      have point : ∀ g ∈ f.good, 4 ≤ f.omission g + f.zOut g := by
        intro g hg
        have := goods g hg
        by_contra small
        exact none ⟨g, hg, by omega, by omega⟩
      have total := sum_le_sum point
      simp only [sum_add_distrib, sum_const, smul_eq_mul, goodCard] at total
      omega
    obtain ⟨g, hg, gFull, g3⟩ := fullGood
    obtain ⟨x, hx, xw⟩ := exists_mem_ne (by rw [four]; omega : 1 < f.exceptional.card) w
    have xZ : x ∈ f.Z := (mem_sdiff.mp hx).1
    have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := by
      intro a ha
      by_cases zero : f.extra a = 0
      · have edge := f.zero_sees a (mem_filter.mpr ⟨ha, zero⟩) x xZ
        have inside := f.inside_at_least_two H a ha
        have := f.head_deficit H a ha x edge 0 (by rw [quiet x xZ xw, excTwo x hx]; omega)
        omega
      · have inside := f.inside_extra_positive H a ha (by omega)
        have := f.head_deficit H a ha g (f.full_column g gFull a ha) 0
          (by rw [f.good_return_zero H g hg, g3]; omega)
        omega
    have := f.all_pay pay
    omega
  · have low : f.zOut w ≤ 1 := by omega
    by_cases u1 : f.aOut w = 1
    · have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := by
        intro a ha
        by_cases edge : adj a w
        · have inside := f.inside_at_least_two H a ha
          have := f.head_deficit H a ha w edge 0 (by omega)
          omega
        · exact noReturnPay a ha edge
      have := f.all_pay pay
      omega
    · have u2 : 2 ≤ f.aOut w := by omega
      have cost := f.return_predecessor_bound H w wZ wRet
      let S := f.Z.erase w
      have SZ : S ⊆ f.Z := erase_subset _ _
      have cardS : S.card = 7 := by
        rw [card_erase_of_mem wZ, f.cardZ]
      have rest : f.Z \ S = {w} := by
        ext z
        simp only [mem_sdiff, mem_erase, mem_singleton, S]
        constructor
        · rintro ⟨zZ, h⟩
          by_contra ne
          exact h ⟨ne, zZ⟩
        · intro e
          rw [e]
          exact ⟨wZ, fun h => h.1 rfl⟩
      have near (u : V) (_ : u ∈ S) : f.zOut u ≤ (outN adj u ∩ S).card + 1 := by
        have sub : outN adj u ∩ f.Z ⊆ insert w (outN adj u ∩ S) := by
          intro x hx
          by_cases xw : x = w
          · rw [xw]
            exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hx).1,
              mem_erase.mpr ⟨xw, (mem_inter.mp hx).2⟩⟩)
        exact (card_le_card sub).trans (card_insert_le _ _)
      have positiveS : ∀ u ∈ S, 1 ≤ (outN adj u ∩ S).card := by
        intro u hu
        have := near u hu
        have := qTwo u (SZ hu) (ne_of_mem_erase hu)
        omega
      have goodS : f.good ⊆ S := fun g hg =>
        mem_erase.mpr ⟨fun e => wBad (e ▸ hg), goodZ hg⟩
      have loss : (inN adj w ∩ S).card ≤ (inN adj w ∩ f.Z).card :=
        card_le_card (inter_subset_inter_left SZ)
      by_cases someTwo : ∃ x ∈ f.exceptional, x ≠ w ∧ f.zOut x = 2
      · obtain ⟨x, hx, xw, x2⟩ := someTwo
        have xZ := (mem_sdiff.mp hx).1
        let b : V → ℕ := fun v => if v ∈ f.good then 3 else 2
        have count := f.frame_subset_count H S SZ positiveS b (fun v hv => by
            by_cases hg : v ∈ f.good
            · simp only [b, ite_eq_left hg]
              exact goods v hg
            · simp only [b, ite_eq_right hg]
              exact qTwo v (SZ hv) (ne_of_mem_erase hv))
          (fun v _ => by by_cases hg : v ∈ f.good <;> simp [b, hg])
        have sumB : ∑ v ∈ S, b v = 18 := by
          have same : S.filter (fun v => v ∈ f.good) = f.good := by
            ext v
            simp only [mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨goodS h, h⟩⟩
          have parts := card_filter_add_card_filter_not (s := S) (fun v => v ∈ f.good)
          rw [same, goodCard, cardS] at parts
          change ∑ v ∈ S, (if v ∈ f.good then 3 else 2) = _
          rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, same, goodCard]
          omega
        rw [rest, sum_singleton, sumB, cardS] at count
        have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := by
          intro a ha
          by_cases edge : adj a w
          · by_cases zero : f.extra a = 0
            · have ex := f.zero_sees a (mem_filter.mpr ⟨ha, zero⟩) x xZ
              have inside := f.inside_at_least_two H a ha
              have := f.head_deficit H a ha x ex 0 (by rw [quiet x xZ xw, x2]; omega)
              omega
            · have inside := f.inside_extra_positive H a ha (by omega)
              have := f.head_deficit H a ha w edge 0 (by omega)
              omega
          · exact noReturnPay a ha edge
        have := f.all_pay pay
        omega
      · have allThree : ∀ x ∈ S, 3 ≤ f.zOut x := by
          intro x hx
          by_cases hg : x ∈ f.good
          · exact goods x hg
          · have xX : x ∈ f.exceptional := mem_sdiff.mpr ⟨SZ hx, hg⟩
            have xw := ne_of_mem_erase hx
            have := qTwo x (SZ hx) xw
            by_contra small
            exact someTwo ⟨x, xX, xw, by omega⟩
        have count := f.frame_subset_count H S SZ positiveS (fun _ => 3) allThree
          (fun _ _ => le_rfl)
        rw [rest, sum_singleton] at count
        simp only [sum_const, smul_eq_mul, cardS] at count
        omega

/-- **Four exceptional columns pay the full charge.** -/
theorem four_exception_charge (H : Ambient adj) (f : Frame adj)
    (four : f.exceptional.card = 4) : 10 ≤ ∑ a ∈ f.A, (10 - (inN adj a).card) := by
  by_contra failure
  have under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9 := by omega
  by_cases lowCase : ∃ w ∈ f.exceptional, f.aOut w = 0 ∧ f.zOut w ≤ 1
  · obtain ⟨w, hw, u0, q1⟩ := lowCase
    exact f.four_low_nonreturn H four under w hw u0 q1
  · have high : ∀ x ∈ f.exceptional, f.aOut x = 0 → 2 ≤ f.zOut x := by
      intro x hx u0
      by_contra small
      exact lowCase ⟨x, hx, u0, by omega⟩
    rcases Nat.lt_or_ge f.returning.card 2 with small | big
    · rcases Nat.eq_zero_or_pos f.returning.card with empty | pos
      · have rtE : f.returning = ∅ := card_eq_zero.mp empty
        have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := fun a ha =>
          f.zero_return_heads_deficient H a ha (fun z hz =>
            f.nonreturning_zero H z (mem_inter.mp hz).2 (by rw [rtE]; exact notMem_empty z))
        have := f.all_pay pay
        omega
      · obtain ⟨w, single⟩ := card_eq_one.mp (by omega : f.returning.card = 1)
        exact f.four_one_return H four under high w single
    · exact f.four_two_returns H four under high big

/-- An undercharged frame has exactly three exceptional columns. -/
theorem undercharged_exactly_three (H : Ambient adj) (f : Frame adj)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9) : f.exceptional.card = 3 := by
  have bounds := f.undercharged_three_exceptions H under
  by_contra ne
  have four : f.exceptional.card = 4 := by omega
  have := f.four_exception_charge H four
  omega

/-! ### Three exceptional columns

An undercharged frame cannot have three exceptional columns either. Paper proof in the working
notes (`checkpoints/compromise_ten_20261125/ThreeColumns_Proof.md`): every good column has three
heads in `Z`; a non-returning exception has two; so some returning exception has at most one; and
then a row with in-degree ten would force total omission above eighteen. -/

omit [Fintype V] in
theorem sum_indicator (A T : Finset V) (h : T ⊆ A) :
    ∑ a ∈ A, (if a ∈ T then (1 : ℕ) else 0) = T.card := by
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr h]

omit [Fintype V] in
theorem sum_indicator_not (A T : Finset V) (h : T ⊆ A) :
    (∑ a ∈ A, (if a ∈ T then (0 : ℕ) else 1)) + T.card = A.card := by
  have pos := sum_indicator A T h
  have each : ∀ a ∈ A, (if a ∈ T then (0 : ℕ) else 1) + (if a ∈ T then (1 : ℕ) else 0) = 1 := by
    intro a _
    split_ifs <;> rfl
  have total := sum_congr rfl each
  rw [sum_add_distrib, pos, sum_const, smul_eq_mul, mul_one] at total
  exact total

omit [Fintype V] in
theorem sum_weights (M T : Finset V) (h : T ⊆ M) (c d : ℕ) :
    ∑ u ∈ M, (if u ∈ T then c else d) = T.card * c + (M.card - T.card) * d := by
  have parts := card_filter_add_card_filter_not (s := M) (fun u => u ∈ T)
  rw [filter_mem_eq_inter, inter_eq_right.mpr h] at parts
  have rest : (M.filter (fun u => ¬ u ∈ T)).card = M.card - T.card := by omega
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, filter_mem_eq_inter,
    inter_eq_right.mpr h, rest]

/-- The count with minimum degree two inside `S`. -/
theorem subset_count_two (H : Ambient adj) (S : Finset V) (size : S.card ≤ 10)
    (minimum : ∀ v ∈ S, 2 ≤ (outN adj v ∩ S).card) :
    2 * ∑ v ∈ S, (outN adj v ∩ S).card + 3 * S.card ≤
      S.card * S.card + ∑ v ∈ S, ((outN adj v ∩ S).card - 1) / 3 := by
  have point (v : V) (hv : v ∈ S) :
      (inN adj v ∩ S).card + (outN adj v ∩ S).card + 2 + 1 ≤
        S.card + ((outN adj v ∩ S).card - 1) / 3 :=
    local_degree_bound adj H.loopless H.noDigon H.noTri H.small S 2 (by omega) minimum v hv
      ((card_le_card inter_subset_right).trans size)
  have total := sum_le_sum point
  have count := double_count adj S S
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at total
  omega

/-- A set that carries an arc on every pair has a vertex pointing to all the others. -/
theorem dense_top (H : Ambient adj) (S : Finset V) (ne : S.Nonempty)
    (full : S.card * S.card ≤ 2 * ∑ v ∈ S, (outN adj v ∩ S).card + S.card) :
    ∃ v ∈ S, (outN adj v ∩ S).card + 1 = S.card := by
  have disj (v : V) : Disjoint (outN adj v ∩ S) (inN adj v ∩ S) :=
    disjoint_left.mpr (fun x hx hx' =>
      H.noDigon v x ((mem_outN adj v x).mp (mem_inter.mp hx).1)
        ((mem_inN adj v x).mp (mem_inter.mp hx').1))
  have sub (v : V) : (outN adj v ∩ S) ∪ (inN adj v ∩ S) ⊆ S.erase v := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · refine mem_erase.mpr ⟨fun e => ?_, (mem_inter.mp h).2⟩
      rw [e] at h
      exact H.loopless v ((mem_outN adj v v).mp (mem_inter.mp h).1)
    · refine mem_erase.mpr ⟨fun e => ?_, (mem_inter.mp h).2⟩
      rw [e] at h
      exact H.loopless v ((mem_inN adj v v).mp (mem_inter.mp h).1)
  have point (v : V) (hv : v ∈ S) :
      (outN adj v ∩ S).card + (inN adj v ∩ S).card + 1 ≤ S.card := by
    have c := card_le_card (sub v)
    rw [card_union_of_disjoint (disj v), card_erase_of_mem hv] at c
    have := card_pos.mpr ⟨v, hv⟩
    omega
  have count := double_count adj S S
  have tight (v : V) (hv : v ∈ S) :
      (outN adj v ∩ S).card + (inN adj v ∩ S).card + 1 = S.card := by
    by_contra strict
    have lt : (outN adj v ∩ S).card + (inN adj v ∩ S).card + 1 < S.card := by
      have := point v hv
      omega
    have total := sum_lt_sum point ⟨v, hv, lt⟩
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at total
    omega
  have adjacent (v : V) (hv : v ∈ S) (u : V) (hu : u ∈ S) (uv : u ≠ v) : adj v u ∨ adj u v := by
    have eq := eq_of_subset_of_card_le (sub v) (by
      rw [card_union_of_disjoint (disj v), card_erase_of_mem hv]
      have := tight v hv
      omega)
    have mem : u ∈ (outN adj v ∩ S) ∪ (inN adj v ∩ S) := by
      rw [eq]
      exact mem_erase.mpr ⟨uv, hu⟩
    rcases mem_union.mp mem with h | h
    · exact Or.inl ((mem_outN adj v u).mp (mem_inter.mp h).1)
    · exact Or.inr ((mem_inN adj v u).mp (mem_inter.mp h).1)
  obtain ⟨v, hv, hmax⟩ := exists_max_image S (fun v => (outN adj v ∩ S).card) ne
  refine ⟨v, hv, ?_⟩
  by_contra notTop
  have vOut : v ∉ outN adj v ∩ S := fun h =>
    H.loopless v ((mem_outN adj v v).mp (mem_inter.mp h).1)
  have small : (insert v (outN adj v ∩ S)).card < S.card := by
    rw [card_insert_of_notMem vOut]
    have := point v hv
    omega
  obtain ⟨u, hu, uOut⟩ := exists_mem_notMem_of_card_lt_card small
  have uv : u ≠ v := fun e => uOut (by rw [e]; exact mem_insert_self v _)
  have notHead : ¬ adj v u := fun e =>
    uOut (mem_insert_of_mem (mem_inter.mpr ⟨(mem_outN adj v u).mpr e, hu⟩))
  have back : adj u v := (adjacent v hv u hu uv).resolve_left notHead
  have larger : insert v (outN adj v ∩ S) ⊆ outN adj u ∩ S := by
    intro h hh
    rcases mem_insert.mp hh with e | hOut
    · rw [e]
      exact mem_inter.mpr ⟨(mem_outN adj u v).mpr back, hv⟩
    · have vh : adj v h := (mem_outN adj v h).mp (mem_inter.mp hOut).1
      have hS := (mem_inter.mp hOut).2
      have hu' : h ≠ u := fun e => notHead (by rw [← e]; exact vh)
      rcases adjacent u hu h hS hu' with uh | hu2
      · exact mem_inter.mpr ⟨(mem_outN adj u h).mpr uh, hS⟩
      · exact absurd back (H.noTri v h u vh hu2)
  have c := card_le_card larger
  rw [card_insert_of_notMem vOut] at c
  have := hmax u hu
  omega

theorem three_budget (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3) :
    (∑ z ∈ f.exceptional, f.omission z) + (∑ z ∈ f.good, f.omission z) ≤ 18 ∧
      f.good.card = 5 ∧ (∀ z ∈ f.exceptional, 4 ≤ f.omission z) := by
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have split := sum_sdiff (f := fun z => f.omission z) goodZ
  have total := f.total_le_eighteen H
  change (∑ z ∈ f.Z, f.omission z) ≤ 18 at total
  have cards := card_sdiff_add_card_eq_card goodZ
  have exc4 : ∀ z ∈ f.exceptional, 4 ≤ f.omission z := by
    intro z hz
    rw [f.exceptional_eq_filter] at hz
    exact (mem_filter.mp hz).2
  refine ⟨?_, ?_, exc4⟩
  · change (∑ z ∈ f.Z \ f.good, f.omission z) + _ ≤ 18
    rw [split]
    exact total
  · change (f.Z \ f.good).card = 3 at three
    rw [f.cardZ] at cards
    omega

/-- The three exceptional columns by name. -/
theorem three_elems (f : Frame adj) (three : f.exceptional.card = 3) (w : V)
    (hw : w ∈ f.exceptional) :
    ∃ y x, y ∈ f.exceptional ∧ x ∈ f.exceptional ∧ y ≠ w ∧ x ≠ w ∧ y ≠ x ∧
      (∀ F : V → ℕ, ∑ z ∈ f.exceptional, F z = F w + F y + F x) ∧
      (∀ z ∈ f.exceptional, z = w ∨ z = y ∨ z = x) := by
  have c2 : (f.exceptional.erase w).card = 2 := by rw [card_erase_of_mem hw, three]
  obtain ⟨y, x, yx, eq⟩ := card_eq_two.mp c2
  have yE : y ∈ f.exceptional.erase w := by
    rw [eq]
    exact mem_insert_self _ _
  have xE : x ∈ f.exceptional.erase w := by
    rw [eq]
    exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨y, x, mem_of_mem_erase yE, mem_of_mem_erase xE, ne_of_mem_erase yE,
    ne_of_mem_erase xE, yx, ?_, ?_⟩
  · intro F
    rw [← add_sum_erase f.exceptional F hw, eq, sum_pair yx]
    omega
  · intro z hz
    by_cases e : z = w
    · exact Or.inl e
    · have mem : z ∈ ({y, x} : Finset V) := by
        rw [← eq]
        exact mem_erase.mpr ⟨e, hz⟩
      rcases mem_insert.mp mem with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (mem_singleton.mp h))

theorem three_good_arcs (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3) :
    (∑ g ∈ f.good, f.zOut g) ≤ 10 + ∑ x ∈ f.exceptional, (inN adj x ∩ f.good).card := by
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have goodCard := (f.three_budget H three).2.1
  have split (g : V) :
      f.zOut g = (outN adj g ∩ f.good).card + (outN adj g ∩ f.exceptional).card := by
    have union : outN adj g ∩ f.Z = (outN adj g ∩ f.good) ∪ (outN adj g ∩ (f.Z \ f.good)) := by
      rw [← inter_union_distrib_left, union_sdiff_of_subset goodZ]
    have disj : Disjoint (outN adj g ∩ f.good) (outN adj g ∩ (f.Z \ f.good)) :=
      disjoint_left.mpr (fun x hx hx' =>
        (mem_sdiff.mp (mem_inter.mp hx').2).2 (mem_inter.mp hx).2)
    change (outN adj g ∩ f.Z).card = _ + (outN adj g ∩ (f.Z \ f.good)).card
    rw [union, card_union_of_disjoint disj]
  have inner := inner_arcs H f.good
  have count := double_count adj f.good f.exceptional
  rw [sum_congr rfl (fun g _ => split g), sum_add_distrib, count]
  rw [goodCard] at inner
  omega

/-- Returning columns pay their predecessors; one of them may pay `j` more. -/
theorem three_return_budget (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (w : V) (wR : w ∈ f.returning) (j : ℕ)
    (cost : (inN adj w ∩ f.Z).card + j + 4 ≤ f.omission w) :
    (∑ y ∈ f.returning, (inN adj y ∩ f.Z).card) + j + (∑ z ∈ f.good, f.omission z) ≤ 6 := by
  obtain ⟨budget, _, exc4⟩ := f.three_budget H three
  obtain ⟨wX, wRet⟩ := mem_filter.mp wR
  have point (x : V) (hx : x ∈ f.exceptional) :
      (if 1 ≤ f.aOut x then (inN adj x ∩ f.Z).card else 0) + (if x = w then j else 0) + 4 ≤
        f.omission x := by
    by_cases e : x = w
    · rw [ite_eq_left e, e, ite_eq_left wRet]
      exact cost
    · rw [ite_eq_right e]
      split_ifs with ret
      · have := (f.return_cost H x (mem_sdiff.mp hx).1 ret).1
        omega
      · have := exc4 x hx
        omega
  have total := sum_le_sum point
  have s1 : ∑ y ∈ f.returning, (inN adj y ∩ f.Z).card =
      ∑ x ∈ f.exceptional, (if 1 ≤ f.aOut x then (inN adj x ∩ f.Z).card else 0) :=
    sum_filter _ _
  have s2 : ∑ x ∈ f.exceptional, (if x = w then j else 0) = j := by
    rw [sum_ite_eq' f.exceptional w (fun _ => j), ite_eq_left wX]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, three] at total
  rw [← s1, s2] at total
  omega

theorem return_split (f : Frame adj) (u : V) :
    f.zOut u = (outN adj u ∩ (f.Z \ f.returning)).card + (outN adj u ∩ f.returning).card := by
  have rtZ : f.returning ⊆ f.Z := (filter_subset _ _).trans sdiff_subset
  have union : outN adj u ∩ f.Z =
      (outN adj u ∩ (f.Z \ f.returning)) ∪ (outN adj u ∩ f.returning) := by
    rw [← inter_union_distrib_left, sdiff_union_of_subset rtZ]
  have disj : Disjoint (outN adj u ∩ (f.Z \ f.returning)) (outN adj u ∩ f.returning) :=
    disjoint_left.mpr (fun x hx hx' =>
      (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx').2)
  change (outN adj u ∩ f.Z).card = _
  rw [union, card_union_of_disjoint disj]

theorem return_loss (f : Frame adj) :
    ∑ u ∈ f.Z \ f.returning, (outN adj u ∩ f.returning).card ≤
      ∑ y ∈ f.returning, (inN adj y ∩ f.Z).card := by
  rw [double_count adj (f.Z \ f.returning) f.returning]
  exact sum_le_sum (fun y _ => card_le_card (inter_subset_inter_left sdiff_subset))

/-- Rows with in-degree at least ten. -/
@[expose] def unpaid (f : Frame adj) := f.A.filter (fun a => 10 ≤ (inN adj a).card)

theorem unpaid_returning_head (H : Ambient adj) (f : Frame adj) (a : V) (ha : a ∈ f.A)
    (bad : 10 ≤ (inN adj a).card) : ∃ y ∈ f.returning, adj a y := by
  by_contra none
  have := f.zero_return_heads_deficient H a ha (fun z hz =>
    f.nonreturning_zero H z (mem_inter.mp hz).2
      (fun hr => none ⟨z, hr, (mem_outN adj a z).mp (mem_inter.mp hz).1⟩))
  omega

theorem unpaid_head (H : Ambient adj) (f : Frame adj) (a : V) (ha : a ∈ f.A)
    (bad : 10 ≤ (inN adj a).card) (z : V) (edge : adj a z) :
    (f.inside a).card + 1 ≤ f.aOut z + f.zOut z := by
  by_contra small
  have := f.head_deficit H a ha z edge 0 (by omega)
  omega

/-- T1: in an undercharged frame with three exceptions every good column has three heads. -/
theorem three_goods_three (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9) :
    ∀ g ∈ f.good, 3 ≤ f.zOut g := by
  intro g hg
  obtain ⟨budget, goodCard, exc4⟩ := f.three_budget H three
  have minimum := f.undercharged_good_minimum H under
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  by_contra small
  have two : f.zOut g = 2 := by
    have := minimum g hg
    omega
  have gZ : g ∈ f.Z := goodZ hg
  have gOm : f.omission g ≤ 3 := (mem_filter.mp hg).2
  have gRet := f.good_return_zero H g hg
  have NA : f.unpaid ⊆ f.A := filter_subset _ _
  have missG : ∀ a ∈ f.unpaid, ¬ adj a g := by
    intro a ha edge
    obtain ⟨aA, bad⟩ := mem_filter.mp ha
    have inside := f.inside_at_least_two H a aA
    have := f.unpaid_head H a aA bad g edge
    omega
  have NP : f.unpaid ⊆ f.positiveRows := fun a ha =>
    mem_sdiff.mpr ⟨NA ha, fun hz => missG a ha (f.zero_sees a hz g gZ)⟩
  have cardNG : f.unpaid.card ≤ f.omission g :=
    card_le_card (fun a ha => mem_sdiff.mpr ⟨NA ha,
      fun h => missG a ha ((mem_inN adj g a).mp h)⟩)
  have BA : inN adj g ∩ f.positiveRows ⊆ f.A := fun a ha =>
    (mem_sdiff.mp (mem_inter.mp ha).2).1
  have point (a : V) (ha : a ∈ f.A) :
      (if a ∈ f.unpaid then (0 : ℕ) else 1) +
        (if a ∈ inN adj g ∩ f.positiveRows then (1 : ℕ) else 0) ≤
          10 - (inN adj a).card := by
    by_cases inB : a ∈ inN adj g ∩ f.positiveRows
    · have edge : adj a g := (mem_inN adj g a).mp (mem_inter.mp inB).1
      have pos := f.positive_extra a (mem_inter.mp inB).2
      have inside := f.inside_extra_positive H a ha pos
      have := f.head_deficit H a ha g edge 1 (by omega)
      rw [ite_eq_left inB]
      split_ifs <;> omega
    · rw [ite_eq_right inB]
      by_cases inU : a ∈ f.unpaid
      · rw [ite_eq_left inU]
        omega
      · rw [ite_eq_right inU]
        have : ¬ 10 ≤ (inN adj a).card := fun h => inU (mem_filter.mpr ⟨ha, h⟩)
        omega
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_indicator f.A _ BA] at total
  have s1 := sum_indicator_not f.A f.unpaid NA
  rw [f.cardA] at s1
  have colG := f.positive_column_count g gZ
  have retCol (y : V) (hy : y ∈ f.returning) :
      (inN adj y ∩ f.unpaid).card + (inN adj y ∩ f.Z).card + 4 ≤ f.positiveRows.card := by
    obtain ⟨yX, yRet⟩ := mem_filter.mp hy
    have yZ := (mem_sdiff.mp yX).1
    have col := f.positive_column_count y yZ
    have cost := (f.return_cost H y yZ yRet).1
    have sub : (inN adj y ∩ f.unpaid).card ≤ (inN adj y ∩ f.positiveRows).card :=
      card_le_card (inter_subset_inter_left NP)
    omega
  have nonempty : 1 ≤ f.unpaid.card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp nonempty
  obtain ⟨aA, bad⟩ := mem_filter.mp ha
  obtain ⟨y0, hy0, edge0⟩ := f.unpaid_returning_head H a aA bad
  have first := retCol y0 hy0
  have seen : 1 ≤ (inN adj y0 ∩ f.unpaid).card :=
    card_pos.mpr ⟨a, mem_inter.mpr ⟨(mem_inN adj y0 a).mpr edge0, ha⟩⟩
  have m5 : f.positiveRows.card = 5 := by omega
  have heads : ∀ b ∈ f.unpaid, 1 ≤ (outN adj b ∩ f.returning).card := by
    intro b hb
    obtain ⟨bA, bBad⟩ := mem_filter.mp hb
    obtain ⟨y, hy, edge⟩ := f.unpaid_returning_head H b bA bBad
    exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_outN adj b y).mpr edge, hy⟩⟩
  have headSum := sum_le_sum heads
  rw [double_count adj f.unpaid f.returning] at headSum
  simp only [sum_const, smul_eq_mul, mul_one] at headSum
  have each : ∀ y ∈ f.returning, (inN adj y ∩ f.unpaid).card + (inN adj y ∩ f.Z).card ≤ 1 := by
    intro y hy
    have := retCol y hy
    omega
  have eachSum := sum_le_sum each
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at eachSum
  have rtX : f.returning ⊆ f.exceptional := filter_subset _ _
  have rtCard := card_le_card rtX
  have noPred : ∑ y ∈ f.returning, (inN adj y ∩ f.Z).card = 0 := by omega
  have rtEq : f.returning = f.exceptional := eq_of_subset_of_card_le rtX (by omega)
  rw [rtEq] at noPred
  have zeroPred := sum_eq_zero_iff.mp noPred
  have inGood (v : V) (hv : v ∈ f.good) : outN adj v ∩ f.Z ⊆ outN adj v ∩ f.good := by
    intro h hh
    obtain ⟨hOut, hZ⟩ := mem_inter.mp hh
    refine mem_inter.mpr ⟨hOut, ?_⟩
    by_contra notGood
    have empty := card_eq_zero.mp (zeroPred h (mem_sdiff.mpr ⟨hZ, notGood⟩))
    have mem : v ∈ inN adj h ∩ f.Z :=
      mem_inter.mpr ⟨(mem_inN adj h v).mpr ((mem_outN adj v h).mp hOut), goodZ hv⟩
    rw [empty] at mem
    exact notMem_empty v mem
  have positive : ∀ v ∈ f.good, 1 ≤ (outN adj v ∩ f.good).card := by
    intro v hv
    have c := card_le_card (inGood v hv)
    have := minimum v hv
    change f.zOut v ≤ _ at c
    omega
  have count := f.frame_subset_count H f.good goodZ positive (fun _ => 2) minimum
    (fun _ _ => by omega)
  have lossZero : ∑ y ∈ f.Z \ f.good, (inN adj y ∩ f.good).card = 0 := by
    apply sum_eq_zero
    intro y hy
    have sub : (inN adj y ∩ f.good).card ≤ (inN adj y ∩ f.Z).card :=
      card_le_card (inter_subset_inter_left goodZ)
    have := zeroPred y hy
    omega
  rw [lossZero] at count
  simp only [sum_const, smul_eq_mul, goodCard] at count
  omega

/-- First half of T2: the facts forced by a non-returning exception with at most one head. -/
theorem three_low_prep (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9)
    (goods : ∀ g ∈ f.good, 3 ≤ f.zOut g)
    (w : V) (hw : w ∈ f.exceptional) (noReturn : f.aOut w = 0) (low : f.zOut w ≤ 1) :
    f.unpaid ⊆ f.A \ inN adj w ∧
      11 + f.positiveRows.card ≤ f.unpaid.card + 2 * f.omission w ∧
      10 ≤ ∑ x ∈ f.exceptional, (inN adj x ∩ f.good).card := by
  obtain ⟨budget, goodCard, exc4⟩ := f.three_budget H three
  have wZ : w ∈ f.Z := (mem_sdiff.mp hw).1
  have two (a : V) (ha : a ∈ f.A) (edge : adj a w) : (inN adj a).card + 1 ≤ 9 :=
    f.head_deficit H a ha w edge 1 (by have := f.inside_at_least_two H a ha; omega)
  have three' (a : V) (ha : a ∈ f.A) (edge : adj a w) (pos : 1 ≤ f.extra a) :
      (inN adj a).card + 2 ≤ 9 :=
    f.head_deficit H a ha w edge 2 (by have := f.inside_extra_positive H a ha pos; omega)
  have NA : f.unpaid ⊆ f.A := filter_subset _ _
  have missW : ∀ a ∈ f.unpaid, ¬ adj a w := by
    intro a ha edge
    have := two a (NA ha) edge
    have := (mem_filter.mp ha).2
    omega
  have NW : f.unpaid ⊆ f.A \ inN adj w := fun a ha =>
    mem_sdiff.mpr ⟨NA ha, fun h => missW a ha ((mem_inN adj w a).mp h)⟩
  have cardNW : f.unpaid.card ≤ f.omission w := card_le_card NW
  have col := f.positive_column_count w wZ
  have WA : inN adj w ∩ f.A ⊆ f.A := inter_subset_right
  have BA : inN adj w ∩ f.positiveRows ⊆ f.A := fun a ha =>
    (mem_sdiff.mp (mem_inter.mp ha).2).1
  have point (a : V) (ha : a ∈ f.A) :
      (if a ∈ inN adj w ∩ f.A then (1 : ℕ) else 0) +
        (if a ∈ inN adj w ∩ f.positiveRows then (1 : ℕ) else 0) +
          (if a ∈ f.unpaid then (0 : ℕ) else 1) ≤ 10 - (inN adj a).card := by
    by_cases edge : adj a w
    · have notU : a ∉ f.unpaid := fun h => missW a h edge
      rw [ite_eq_right notU]
      by_cases inB : a ∈ inN adj w ∩ f.positiveRows
      · have := three' a ha edge (f.positive_extra a (mem_inter.mp inB).2)
        rw [ite_eq_left inB]
        split_ifs <;> omega
      · have := two a ha edge
        rw [ite_eq_right inB]
        split_ifs <;> omega
    · have n1 : a ∉ inN adj w ∩ f.A := fun h => edge ((mem_inN adj w a).mp (mem_inter.mp h).1)
      have n2 : a ∉ inN adj w ∩ f.positiveRows :=
        fun h => edge ((mem_inN adj w a).mp (mem_inter.mp h).1)
      rw [ite_eq_right n1, ite_eq_right n2]
      by_cases inU : a ∈ f.unpaid
      · rw [ite_eq_left inU]
        omega
      · rw [ite_eq_right inU]
        have : ¬ 10 ≤ (inN adj a).card := fun h => inU (mem_filter.mpr ⟨ha, h⟩)
        omega
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_indicator f.A _ WA, sum_indicator f.A _ BA] at total
  have s3 := sum_indicator_not f.A f.unpaid NA
  have cardW : f.omission w + (inN adj w ∩ f.A).card = 10 := by
    have split := card_sdiff_add_card_inter f.A (inN adj w)
    rw [inter_comm, f.cardA] at split
    exact split
  rw [f.cardA] at s3
  have charge : 11 + f.positiveRows.card ≤ f.unpaid.card + 2 * f.omission w := by omega
  refine ⟨NW, charge, ?_⟩
  obtain ⟨y, x, hy, hx, _, _, _, sumX, _⟩ := f.three_elems three w hw
  have bud := sumX (fun z => f.omission z)
  have allFour : ∀ g ∈ f.good, 4 ≤ f.zOut g := by
    intro g hg
    have q := goods g hg
    by_contra small
    have q3 : f.zOut g = 3 := by omega
    have missG : f.unpaid ⊆ f.A \ inN adj g := by
      intro a ha
      obtain ⟨aA, bad⟩ := mem_filter.mp ha
      refine mem_sdiff.mpr ⟨aA, fun h => ?_⟩
      have pos := f.positive_of_miss a w wZ (missW a ha)
      have inside := f.inside_extra_positive H a aA pos
      have := f.unpaid_head H a aA bad g ((mem_inN adj g a).mp h)
      rw [f.good_return_zero H g hg, q3] at this
      omega
    have cardG : f.unpaid.card ≤ f.omission g := card_le_card missG
    have single := single_le_sum (f := fun z => f.omission z) (fun z _ => Nat.zero_le _) hg
    change f.omission g ≤ ∑ z ∈ f.good, f.omission z at single
    have := exc4 y hy
    have := exc4 x hx
    omega
  have arcs := f.three_good_arcs H three
  have sumG := sum_le_sum allFour
  simp only [sum_const, smul_eq_mul, goodCard] at sumG
  omega

/-- Second half of T2: exactly one other exception, `y`, returns. -/
theorem three_low_core (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9)
    (goods : ∀ g ∈ f.good, 3 ≤ f.zOut g)
    (w y x : V) (hw : w ∈ f.exceptional) (hy : y ∈ f.exceptional) (hx : x ∈ f.exceptional)
    (sumX : ∀ F : V → ℕ, ∑ z ∈ f.exceptional, F z = F w + F y + F x)
    (cover : ∀ z ∈ f.exceptional, z = w ∨ z = y ∨ z = x)
    (noReturn : f.aOut w = 0) (low : f.zOut w ≤ 1)
    (yRet : 1 ≤ f.aOut y) (xNo : f.aOut x = 0) : False := by
  obtain ⟨budget, goodCard, exc4⟩ := f.three_budget H three
  obtain ⟨NW, charge, arcs⟩ := f.three_low_prep H three under goods w hw noReturn low
  have wZ : w ∈ f.Z := (mem_sdiff.mp hw).1
  have yZ : y ∈ f.Z := (mem_sdiff.mp hy).1
  have xZ : x ∈ f.Z := (mem_sdiff.mp hx).1
  have xBad : x ∉ f.good := (mem_sdiff.mp hx).2
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have NA : f.unpaid ⊆ f.A := filter_subset _ _
  have colW := f.positive_column_count w wZ
  have colY := f.positive_column_count y yZ
  have bud := sumX (fun z => f.omission z)
  have arc := sumX (fun z => (inN adj z ∩ f.good).card)
  have missW (a : V) (ha : a ∈ f.unpaid) : ¬ adj a w := fun e =>
    (mem_sdiff.mp (NW ha)).2 ((mem_inN adj w a).mpr e)
  have NY : f.unpaid ⊆ inN adj y ∩ f.positiveRows := by
    intro a ha
    obtain ⟨aA, bad⟩ := mem_filter.mp ha
    obtain ⟨r, hr, edge⟩ := f.unpaid_returning_head H a aA bad
    obtain ⟨rX, rRet⟩ := mem_filter.mp hr
    have ry : r = y := by
      rcases cover r rX with e | e | e
      · rw [e] at rRet
        omega
      · exact e
      · rw [e] at rRet
        omega
    rw [ry] at edge
    have pos := f.positive_of_miss a w wZ (missW a ha)
    exact mem_inter.mpr ⟨(mem_inN adj y a).mpr edge,
      mem_sdiff.mpr ⟨aA, fun hz => by have := (mem_filter.mp hz).2; omega⟩⟩
  have cardNY := card_le_card NY
  have costY := (f.return_cost H y yZ yRet).1
  have ey4 := exc4 y hy
  have ex4 := exc4 x hx
  have capW : (inN adj w ∩ f.good).card ≤ 5 :=
    (card_le_card inter_subset_right).trans goodCard.le
  have heads : f.zOut x + (inN adj x ∩ f.good).card ≤ 5 + 1 + (outN adj x ∩ {y}).card := by
    have sub : outN adj x ∩ f.Z ⊆ ((f.good \ inN adj x) ∪ {w}) ∪ (outN adj x ∩ {y}) := by
      intro h hh
      obtain ⟨hOut, hZ⟩ := mem_inter.mp hh
      have xh : adj x h := (mem_outN adj x h).mp hOut
      by_cases hg : h ∈ f.good
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hg,
          fun hin => H.noDigon x h xh ((mem_inN adj x h).mp hin)⟩))
      · rcases cover h (mem_sdiff.mpr ⟨hZ, hg⟩) with e | e | e
        · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr e))
        · exact mem_union_right _ (mem_inter.mpr ⟨hOut, mem_singleton.mpr e⟩)
        · rw [e] at xh
          exact absurd xh (H.loopless x)
    have c := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have parts := card_sdiff_add_card_inter f.good (inN adj x)
    rw [inter_comm, goodCard] at parts
    rw [card_singleton] at c
    change f.zOut x ≤ _ at c
    omega
  have predY : (inN adj y ∩ f.good).card + (outN adj x ∩ {y}).card ≤ (inN adj y ∩ f.Z).card := by
    have swap := double_count adj {x} {y}
    simp only [sum_singleton] at swap
    have disj : Disjoint (inN adj y ∩ f.good) (inN adj y ∩ {x}) :=
      disjoint_left.mpr (fun v hv hv' => xBad (by
        rw [← mem_singleton.mp (mem_inter.mp hv').2]
        exact (mem_inter.mp hv).2))
    have sub : (inN adj y ∩ f.good) ∪ (inN adj y ∩ {x}) ⊆ inN adj y ∩ f.Z := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact mem_inter.mpr ⟨(mem_inter.mp h).1, goodZ (mem_inter.mp h).2⟩
      · refine mem_inter.mpr ⟨(mem_inter.mp h).1, ?_⟩
        rw [mem_singleton.mp (mem_inter.mp h).2]
        exact xZ
    have c := card_le_card sub
    rw [card_union_of_disjoint disj] at c
    omega
  have xq : f.zOut x ≤ 2 := by omega
  let U := f.A.filter (fun a => adj a w ∨ adj a x)
  have UA : U ⊆ f.A := filter_subset _ _
  have BA : inN adj w ∩ f.positiveRows ⊆ f.A := fun a ha =>
    (mem_sdiff.mp (mem_inter.mp ha).2).1
  have two (a : V) (ha : a ∈ f.A) (edge : adj a w) : (inN adj a).card + 1 ≤ 9 :=
    f.head_deficit H a ha w edge 1 (by have := f.inside_at_least_two H a ha; omega)
  have three' (a : V) (ha : a ∈ f.A) (edge : adj a w) (pos : 1 ≤ f.extra a) :
      (inN adj a).card + 2 ≤ 9 :=
    f.head_deficit H a ha w edge 2 (by have := f.inside_extra_positive H a ha pos; omega)
  have point (a : V) (ha : a ∈ f.A) :
      (if a ∈ f.unpaid then (0 : ℕ) else 1) +
        (if a ∈ inN adj w ∩ f.positiveRows then (1 : ℕ) else 0) +
          (if a ∈ U then (1 : ℕ) else 0) ≤ 10 - (inN adj a).card := by
    by_cases edge : adj a w
    · by_cases inB : a ∈ inN adj w ∩ f.positiveRows
      · have := three' a ha edge (f.positive_extra a (mem_inter.mp inB).2)
        rw [ite_eq_left inB]
        split_ifs <;> omega
      · have := two a ha edge
        rw [ite_eq_right inB]
        split_ifs <;> omega
    · have n2 : a ∉ inN adj w ∩ f.positiveRows :=
        fun h => edge ((mem_inN adj w a).mp (mem_inter.mp h).1)
      rw [ite_eq_right n2]
      by_cases ex : adj a x
      · have pos := f.positive_of_miss a w wZ edge
        have inside := f.inside_extra_positive H a ha pos
        have := f.head_deficit H a ha x ex 1 (by omega)
        split_ifs <;> omega
      · have notU : a ∉ U := fun h => by
          rcases (mem_filter.mp h).2 with e | e
          · exact edge e
          · exact ex e
        rw [ite_eq_right notU]
        by_cases inU : a ∈ f.unpaid
        · rw [ite_eq_left inU]
          omega
        · rw [ite_eq_right inU]
          have : ¬ 10 ≤ (inN adj a).card := fun h => inU (mem_filter.mpr ⟨ha, h⟩)
          omega
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_indicator f.A _ BA, sum_indicator f.A U UA]
    at total
  have s1 := sum_indicator_not f.A f.unpaid NA
  rw [f.cardA] at s1
  have cardU : 10 ≤ U.card + f.omission x := by
    have split := card_sdiff_add_card_inter f.A (inN adj x)
    rw [f.cardA] at split
    have sub : f.A ∩ inN adj x ⊆ U := fun a ha =>
      mem_filter.mpr ⟨(mem_inter.mp ha).1, Or.inr ((mem_inN adj x a).mp (mem_inter.mp ha).2)⟩
    have c := card_le_card sub
    change f.omission x + _ = 10 at split
    omega
  omega

/-- T2: in an undercharged frame with three exceptions, a non-returning exception has two
heads in `Z`. -/
theorem three_low_nonreturn (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9)
    (goods : ∀ g ∈ f.good, 3 ≤ f.zOut g)
    (w : V) (hw : w ∈ f.exceptional) (noReturn : f.aOut w = 0) (low : f.zOut w ≤ 1) : False := by
  obtain ⟨budget, goodCard, exc4⟩ := f.three_budget H three
  obtain ⟨NW, charge, arcs⟩ := f.three_low_prep H three under goods w hw noReturn low
  obtain ⟨y, x, hy, hx, yw, xw, yx, sumX, cover⟩ := f.three_elems three w hw
  have wZ : w ∈ f.Z := (mem_sdiff.mp hw).1
  have cardNW : f.unpaid.card ≤ f.omission w := card_le_card NW
  have col := f.positive_column_count w wZ
  have bud := sumX (fun z => f.omission z)
  have arc := sumX (fun z => (inN adj z ∩ f.good).card)
  have capG (z : V) : (inN adj z ∩ f.good).card ≤ 5 :=
    (card_le_card inter_subset_right).trans goodCard.le
  have retG (z : V) (hz : z ∈ f.exceptional) (ret : 1 ≤ f.aOut z) :
      (inN adj z ∩ f.good).card + 4 ≤ f.omission z := by
    have cost := (f.return_cost H z (mem_sdiff.mp hz).1 ret).1
    have sub : (inN adj z ∩ f.good).card ≤ (inN adj z ∩ f.Z).card :=
      card_le_card (inter_subset_inter_left (filter_subset _ _ : f.good ⊆ f.Z))
    omega
  have om10 : f.omission w ≤ 10 := (card_le_card sdiff_subset).trans f.cardA.le
  have nonempty : 1 ≤ f.unpaid.card := by omega
  by_cases yRet : 1 ≤ f.aOut y <;> by_cases xRet : 1 ≤ f.aOut x
  · have := retG y hy yRet
    have := retG x hx xRet
    have := capG w
    omega
  · exact f.three_low_core H three under goods w y x hw hy hx sumX cover noReturn low yRet
      (by omega)
  · exact f.three_low_core H three under goods w x y hw hx hy
      (fun F => by rw [sumX F]; omega)
      (fun z hz => by
        rcases cover z hz with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h))
      noReturn low xRet (by omega)
  · obtain ⟨a, ha⟩ := card_pos.mp nonempty
    obtain ⟨aA, bad⟩ := mem_filter.mp ha
    obtain ⟨r, hr, _⟩ := f.unpaid_returning_head H a aA bad
    obtain ⟨rX, rRet⟩ := mem_filter.mp hr
    rcases cover r rX with e | e | e <;> rw [e] at rRet <;> omega

/-- T3: some exceptional column has at most one head in `Z`. -/
theorem three_low_column (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (goods : ∀ g ∈ f.good, 3 ≤ f.zOut g) : ∃ w ∈ f.exceptional, f.zOut w ≤ 1 := by
  by_contra none
  have minimum : ∀ z ∈ f.Z, 2 ≤ f.zOut z := by
    intro z hz
    by_cases hg : z ∈ f.good
    · have := goods z hg
      omega
    · by_contra small
      exact none ⟨z, mem_sdiff.mpr ⟨hz, hg⟩, by omega⟩
  have twos := f.four_twos H minimum
  have sub : f.Z.filter (fun z => f.zOut z = 2) ⊆ f.exceptional := by
    intro z hz
    obtain ⟨zZ, q2⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨zZ, fun hg => ?_⟩
    have := goods z hg
    omega
  have := card_le_card sub
  omega

/-- T4: a positive row has in-degree at most nine. -/
theorem three_positive_pays (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (goods : ∀ g ∈ f.good, 3 ≤ f.zOut g)
    (high : ∀ x ∈ f.exceptional, f.aOut x = 0 → 2 ≤ f.zOut x)
    (w : V) (wX : w ∈ f.exceptional) (wRet : 1 ≤ f.aOut w) (low : f.zOut w ≤ 1)
    (a : V) (ha : a ∈ f.A) (pos : 1 ≤ f.extra a) (bad : 10 ≤ (inN adj a).card) : False := by
  obtain ⟨budget, goodCard, exc4⟩ := f.three_budget H three
  have goodZ : f.good ⊆ f.Z := filter_subset _ _
  have rtX : f.returning ⊆ f.exceptional := filter_subset _ _
  have rtZ : f.returning ⊆ f.Z := rtX.trans sdiff_subset
  have wR : w ∈ f.returning := mem_filter.mpr ⟨wX, wRet⟩
  have wZ : w ∈ f.Z := (mem_sdiff.mp wX).1
  have inside := f.inside_extra_positive H a ha pos
  let M := f.Z \ f.returning
  have MZ : M ⊆ f.Z := sdiff_subset
  have cardM : M.card + f.returning.card = 8 := by
    have := card_sdiff_add_card_eq_card rtZ
    rw [f.cardZ] at this
    exact this
  have rtThree : f.returning.card ≤ 3 := (card_le_card rtX).trans three.le
  have rtPos : 1 ≤ f.returning.card := card_pos.mpr ⟨w, wR⟩
  have goodM : f.good ⊆ M := by
    intro g hg
    refine mem_sdiff.mpr ⟨goodZ hg, fun hr => ?_⟩
    exact (mem_sdiff.mp (rtX hr)).2 hg
  let G3 := f.good.filter (fun g => f.zOut g = 3)
  have G3M : G3 ⊆ M := (filter_subset _ _).trans goodM
  have missG3 : ∀ g ∈ G3, 1 ≤ f.omission g := by
    intro g hg
    obtain ⟨gG, q3⟩ := mem_filter.mp hg
    have miss : ¬ adj a g := fun edge => by
      have := f.unpaid_head H a ha bad g edge
      rw [f.good_return_zero H g gG, q3] at this
      omega
    exact card_pos.mpr ⟨a, mem_sdiff.mpr ⟨ha, fun h => miss ((mem_inN adj g a).mp h)⟩⟩
  have g3Budget : G3.card ≤ ∑ z ∈ f.good, f.omission z := by
    have lowS := sum_le_sum missG3
    simp only [sum_const, smul_eq_mul, mul_one] at lowS
    have upper := sum_le_sum_of_subset (f := fun z => f.omission z)
      (filter_subset (fun g => f.zOut g = 3) f.good)
    exact lowS.trans upper
  have split (u : V) :
      f.zOut u = (outN adj u ∩ M).card + (outN adj u ∩ f.returning).card := f.return_split u
  have loss : ∑ u ∈ M, (outN adj u ∩ f.returning).card ≤
      ∑ y ∈ f.returning, (inN adj y ∩ f.Z).card := f.return_loss
  have total : ∑ u ∈ M, f.zOut u =
      ∑ u ∈ M, (outN adj u ∩ M).card + ∑ u ∈ M, (outN adj u ∩ f.returning).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun u _ => split u)
  have quiet (u : V) (hu : u ∈ M) : f.aOut u = 0 :=
    f.nonreturning_zero H u (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
  have qTwo (u : V) (hu : u ∈ M) (hg : u ∉ f.good) : 2 ≤ f.zOut u :=
    high u (mem_sdiff.mpr ⟨MZ hu, hg⟩) (quiet u hu)
  have g3Sum : ∑ u ∈ M, (if u ∈ G3 then (1 : ℕ) else 0) = G3.card := sum_indicator M G3 G3M
  rcases (by omega : f.returning.card = 1 ∨ 2 ≤ f.returning.card) with one | many
  · obtain ⟨w', single⟩ := card_eq_one.mp one
    have ww : w = w' := by
      rw [single] at wR
      exact mem_singleton.mp wR
    rw [← ww] at single
    obtain ⟨r, hr, edge⟩ := f.unpaid_returning_head H a ha bad
    rw [single, mem_singleton] at hr
    rw [hr] at edge
    have head := f.unpaid_head H a ha bad w edge
    have cost := f.return_predecessor_bound H w wZ wRet
    have om9 : f.omission w ≤ 9 := by
      have sub : f.A \ inN adj w ⊆ f.A.erase a := fun b hb =>
        mem_erase.mpr ⟨fun e => (mem_sdiff.mp hb).2 (by
          rw [e]
          exact (mem_inN adj w a).mpr edge), (mem_sdiff.mp hb).1⟩
      have c := card_le_card sub
      rw [card_erase_of_mem ha, f.cardA] at c
      exact c
    have retB := f.three_return_budget H three w wR 2 (by omega)
    have pSum : ∑ y ∈ f.returning, (inN adj y ∩ f.Z).card = (inN adj w ∩ f.Z).card := by
      rw [single, sum_singleton]
    have lOne (u : V) : (outN adj u ∩ f.returning).card ≤ 1 := by
      rw [single]
      exact (card_le_card inter_subset_right).trans (card_singleton w).le
    have cardM7 : M.card = 7 := by omega
    have zTwo (u : V) (hu : u ∈ M) : 2 ≤ f.zOut u := by
      by_cases hg : u ∈ f.good
      · have := goods u hg
        omega
      · exact qTwo u hu hg
    have positive : ∀ u ∈ M, 1 ≤ (outN adj u ∩ M).card := by
      intro u hu
      have := split u
      have := lOne u
      have := zTwo u hu
      omega
    have count := subset_count H M (by omega) positive
    have point (u : V) (hu : u ∈ M) :
        (if u ∈ f.good then 7 else 4) + ((outN adj u ∩ M).card - 1) / 3 ≤
          2 * (outN adj u ∩ M).card + 2 * (outN adj u ∩ f.returning).card +
            (if u ∈ G3 then (1 : ℕ) else 0) := by
      have s := split u
      have l := lOne u
      by_cases hg : u ∈ f.good
      · rw [ite_eq_left hg]
        have q := goods u hg
        by_cases h3 : u ∈ G3
        · rw [ite_eq_left h3]
          have := (mem_filter.mp h3).2
          omega
        · rw [ite_eq_right h3]
          have : f.zOut u ≠ 3 := fun e => h3 (mem_filter.mpr ⟨hg, e⟩)
          omega
      · rw [ite_eq_right hg]
        have notG3 : u ∉ G3 := fun h => hg (mem_filter.mp h).1
        rw [ite_eq_right notG3]
        have := qTwo u hu hg
        omega
    have sums := sum_le_sum point
    simp only [sum_add_distrib, ← mul_sum] at sums
    rw [g3Sum, sum_weights M f.good goodM 7 4, goodCard, cardM7] at sums
    rw [cardM7] at count
    omega
  · have retB := f.three_return_budget H three w wR 0 (by
      have := (f.return_cost H w wZ wRet).1
      omega)
    have inner := inner_arcs H M
    have point (u : V) (hu : u ∈ M) :
        (if u ∈ f.good then 4 else 2) ≤ f.zOut u + (if u ∈ G3 then (1 : ℕ) else 0) := by
      by_cases hg : u ∈ f.good
      · rw [ite_eq_left hg]
        have q := goods u hg
        by_cases h3 : u ∈ G3
        · rw [ite_eq_left h3]
          omega
        · rw [ite_eq_right h3]
          have : f.zOut u ≠ 3 := fun e => h3 (mem_filter.mpr ⟨hg, e⟩)
          omega
      · rw [ite_eq_right hg]
        have := qTwo u hu hg
        omega
    have sums := sum_le_sum point
    rw [sum_add_distrib, g3Sum, sum_weights M f.good goodM 4 2, goodCard] at sums
    rcases (by omega : f.returning.card = 2 ∨ f.returning.card = 3) with k | k
    · have mc : M.card = 6 := by omega
      rw [mc] at sums inner
      omega
    · have mc : M.card = 5 := by omega
      rw [mc] at sums inner
      omega

/-- T5: a zero row has in-degree at most nine. -/
theorem three_zero_pays (H : Ambient adj) (f : Frame adj) (three : f.exceptional.card = 3)
    (w : V) (wX : w ∈ f.exceptional) (low : f.zOut w ≤ 1)
    (a : V) (ha : a ∈ f.A) (zero : f.extra a = 0) (bad : 10 ≤ (inN adj a).card) : False := by
  obtain ⟨budget, goodCard, exc4⟩ := f.three_budget H three
  have rtX : f.returning ⊆ f.exceptional := filter_subset _ _
  have rtZ : f.returning ⊆ f.Z := rtX.trans sdiff_subset
  have wZ : w ∈ f.Z := (mem_sdiff.mp wX).1
  have aZero : a ∈ f.zeroExtra := mem_filter.mpr ⟨ha, zero⟩
  have inside := f.inside_at_least_two H a ha
  have large (z : V) (hz : z ∈ f.Z) : 3 ≤ f.aOut z + f.zOut z := by
    have := f.unpaid_head H a ha bad z (f.zero_sees a aZero z hz)
    omega
  have wRet2 : 2 ≤ f.aOut w := by
    have := large w wZ
    omega
  have wR : w ∈ f.returning := mem_filter.mpr ⟨wX, by omega⟩
  have cost := (f.return_cost H w wZ (by omega)).2 wRet2
  have retB := f.three_return_budget H three w wR 1 (by omega)
  let M := f.Z \ f.returning
  have MZ : M ⊆ f.Z := sdiff_subset
  have cardM : M.card + f.returning.card = 8 := by
    have := card_sdiff_add_card_eq_card rtZ
    rw [f.cardZ] at this
    exact this
  have rtThree : f.returning.card ≤ 3 := (card_le_card rtX).trans three.le
  have rtPos : 1 ≤ f.returning.card := card_pos.mpr ⟨w, wR⟩
  have split (u : V) :
      f.zOut u = (outN adj u ∩ M).card + (outN adj u ∩ f.returning).card := f.return_split u
  have loss : ∑ u ∈ M, (outN adj u ∩ f.returning).card ≤
      ∑ y ∈ f.returning, (inN adj y ∩ f.Z).card := f.return_loss
  have total : ∑ u ∈ M, f.zOut u =
      ∑ u ∈ M, (outN adj u ∩ M).card + ∑ u ∈ M, (outN adj u ∩ f.returning).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun u _ => split u)
  have qThree (u : V) (hu : u ∈ M) : 3 ≤ f.zOut u := by
    have := large u (MZ hu)
    have := f.nonreturning_zero H u (MZ hu) (mem_sdiff.mp hu).2
    omega
  have lCap (u : V) : (outN adj u ∩ f.returning).card ≤ f.returning.card :=
    card_le_card inter_subset_right
  rcases (by omega : f.returning.card = 1 ∨ f.returning.card = 2 ∨ f.returning.card = 3)
    with k | k | k
  · have mc : M.card = 7 := by omega
    have minimum : ∀ u ∈ M, 2 ≤ (outN adj u ∩ M).card := by
      intro u hu
      have := split u
      have := lCap u
      have := qThree u hu
      omega
    have count := subset_count_two H M (by omega) minimum
    have point (u : V) (hu : u ∈ M) :
        6 + ((outN adj u ∩ M).card - 1) / 3 ≤
          2 * (outN adj u ∩ M).card + 2 * (outN adj u ∩ f.returning).card := by
      have := split u
      have := lCap u
      have := qThree u hu
      omega
    have sums := sum_le_sum point
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mc] at sums
    rw [mc] at count
    omega
  · have mc : M.card = 6 := by omega
    have positive : ∀ u ∈ M, 1 ≤ (outN adj u ∩ M).card := by
      intro u hu
      have := split u
      have := lCap u
      have := qThree u hu
      omega
    have rest : f.Z \ M = f.returning := Finset.sdiff_sdiff_eq_self rtZ
    have count := f.frame_subset_count H M MZ positive (fun _ => 3) qThree (fun _ _ => le_rfl)
    rw [rest] at count
    simp only [sum_const, smul_eq_mul, mc] at count
    have each : ∀ y ∈ f.returning, (inN adj y ∩ M).card ≤ (inN adj y ∩ f.Z).card :=
      fun y _ => card_le_card (inter_subset_inter_left MZ)
    have := sum_le_sum each
    omega
  · have mc : M.card = 5 := by omega
    have inner := inner_arcs H M
    have low3 := sum_le_sum qThree
    simp only [sum_const, smul_eq_mul, mc] at low3
    rw [mc] at inner
    have full : M.card * M.card ≤ 2 * ∑ v ∈ M, (outN adj v ∩ M).card + M.card := by
      rw [mc]
      omega
    obtain ⟨v, hv, top⟩ := dense_top H M (card_pos.mp (by omega)) full
    have splitV := add_sum_erase M (fun u => f.zOut u) hv
    have restLow : ∀ u ∈ M.erase v, 3 ≤ f.zOut u := fun u hu => qThree u (mem_of_mem_erase hu)
    have low4 := sum_le_sum restLow
    simp only [sum_const, smul_eq_mul, card_erase_of_mem hv, mc] at low4
    have sv := split v
    rw [mc] at top
    change f.zOut v + ∑ u ∈ M.erase v, f.zOut u = ∑ u ∈ M, f.zOut u at splitV
    omega

/-- **Three exceptional columns pay the full charge.** -/
theorem three_exception_charge (H : Ambient adj) (f : Frame adj)
    (three : f.exceptional.card = 3) : 10 ≤ ∑ a ∈ f.A, (10 - (inN adj a).card) := by
  by_contra failure
  have under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9 := by omega
  have goods := f.three_goods_three H three under
  have high : ∀ x ∈ f.exceptional, f.aOut x = 0 → 2 ≤ f.zOut x := by
    intro x hx u0
    by_contra small
    exact f.three_low_nonreturn H three under goods x hx u0 (by omega)
  obtain ⟨w, wX, low⟩ := f.three_low_column H three goods
  have wRet : 1 ≤ f.aOut w := by
    by_contra h
    have := high w wX (by omega)
    omega
  have pay : ∀ a ∈ f.A, (inN adj a).card ≤ 9 := by
    intro a ha
    by_contra bad
    by_cases zero : f.extra a = 0
    · exact f.three_zero_pays H three w wX low a ha zero (by omega)
    · exact f.three_positive_pays H three goods high w wX wRet low a ha (by omega) (by omega)
  have := f.all_pay pay
  omega

/-- **Every ten/eight frame pays the full charge.** -/
theorem frame_full_charge (H : Ambient adj) (f : Frame adj) :
    10 ≤ ∑ a ∈ f.A, (10 - (inN adj a).card) := by
  by_contra failure
  have under : (∑ a ∈ f.A, (10 - (inN adj a).card)) ≤ 9 := by omega
  have three := f.undercharged_exactly_three H under
  have := f.three_exception_charge H three
  omega

end CH.CompromiseTenFrame.Frame

/-! ### The degree-ten compromise

With every ten/eight frame paying the full charge, the undercharged root of the earlier
reduction does not exist. -/

namespace CH.CompromiseTen

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- No digraph satisfies the standing hypotheses of the degree-ten frame reduction. -/
theorem no_ambient (H : CH.CompromiseTenFrame.Ambient adj)
    (seymour : ∃ v, (outN adj v).card ≤ (second adj v).card) : False := by
  obtain ⟨y, _, eight, under⟩ := CH.CompromiseTenUndercharged.root adj H seymour
  let f := CH.CompromiseTenResidual.eightFrame adj H y eight
  have full := f.frame_full_charge H
  change 10 ≤ ∑ a ∈ outN adj y, (10 - (inN adj a).card) at full
  omega

/-- **Unit compromise at degree ten**: in a triangle-free oriented graph with every
out-degree ten, some vertex has second neighbourhood plus in-degree at least twenty, given
the Caccetta–Häggkvist bound at degrees one to nine on every subset, in both orientations,
and one vertex whose second neighbourhood is at least its out-degree. -/
theorem compromise_ten_from_induction
    (loopless : ∀ v, ¬ adj v v)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (ih : ∀ (S : Finset V) (r : ℕ), S.Nonempty → 1 ≤ r → r < 10 →
      (∀ a ∈ S, r ≤ (outN adj a ∩ S).card) → 3 * r < S.card)
    (ihRev : ∀ (S : Finset V) (r : ℕ), S.Nonempty → 1 ≤ r → r < 10 →
      (∀ a ∈ S, r ≤ (inN adj a ∩ S).card) → 3 * r < S.card)
    (regular : ∀ v, (outN adj v).card = 10)
    (seymour : ∃ v, (outN adj v).card ≤ (second adj v).card) :
    ∃ v, 20 ≤ (second adj v).card + (inN adj v).card := by
  by_contra none
  have bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 19 := by
    intro v
    by_contra h
    exact none ⟨v, by omega⟩
  have outFlip (v : V) : outN (fun u w => adj w u) v = inN adj v := by ext x; simp
  have reverse : SmallOut (fun u v => adj v u) := by
    apply CH.CompromiseTenLocal.small_of_induction
    intro S r hn hr hrTen minimum
    apply ihRev S r hn hr hrTen
    intro a ha
    simpa only [outFlip] using minimum a ha
  let H : CH.CompromiseTenFrame.Ambient adj := {
    loopless := loopless
    noDigon := noDigon
    noTri := noTri
    small := CH.CompromiseTenLocal.small_of_induction adj ih
    smallRev := reverse
    regular := regular
    bad := bad }
  exact no_ambient adj H seymour

end CH.CompromiseTen

#print axioms CH.CompromiseTenFrame.Frame.four_exception_charge
#print axioms CH.CompromiseTenFrame.Frame.undercharged_exactly_three

#print axioms CH.CompromiseTenFrame.Frame.subset_count
#print axioms CH.CompromiseTenFrame.Frame.frame_subset_count
#print axioms CH.CompromiseTenFrame.Frame.four_low_nonreturn
#print axioms CH.CompromiseTenFrame.Frame.three_exception_charge
#print axioms CH.CompromiseTenFrame.Frame.frame_full_charge
#print axioms CH.CompromiseTen.compromise_ten_from_induction
