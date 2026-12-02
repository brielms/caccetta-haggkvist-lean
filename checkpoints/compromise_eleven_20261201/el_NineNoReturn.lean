import checkpoints.compromise_eleven_20261201.el_Frame

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {adj : V → V → Prop} [DecidableRel adj]

/-- When the second layer is smaller than the first, a common head of all the
heads of a row cannot return to any row. Two rows must share a head. -/
theorem common_column_no_return (d : ℕ) (regular : ∀ v, (outN adj v).card = d)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    {y a t : V} (ha : a ∈ outN adj y) (short : (second adj y).card < d)
    (allHeads : ∀ w ∈ outN adj a, adj w t) :
    (outN adj t ∩ outN adj y).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have tx := (mem_outN adj t x).mp (mem_inter.mp hx).1
  have disj : Disjoint (outN adj a) (outN adj x) := by
    apply disjoint_left.mpr
    intro w hw hxw
    exact noTri t x w tx ((mem_outN adj x w).mp hxw) (allHeads w hw)
  have bound := card_le_card (union_subset (row_heads adj noDigon y a ha)
    (row_heads adj noDigon y x (mem_inter.mp hx).2))
  rw [card_union_of_disjoint disj, card_union_of_disjoint (frame_disjoint adj y)] at bound
  simp only [regular] at bound
  omega

/-- A zero-paying row whose own column heads do not return forces at least
twelve units of total payment in the eleven/nine frame. -/
theorem frame_nine_of_unreturned_row
    (loopless : ∀ v, ¬ adj v v)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (small : CH.CompromiseTenLocal.SmallOut adj)
    (regular : ∀ v, (outN adj v).card = 11)
    (bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 21)
    (y : V) (nine : (second adj y).card = 9)
    (a : V) (ha : a ∈ outN adj y) (rich : 11 ≤ (inN adj a).card)
    (noReturn : ∀ c ∈ outN adj a ∩ second adj y, (outN adj c ∩ outN adj y).card = 0) :
    12 ≤ ∑ b ∈ outN adj y, (11 - (inN adj b).card) := by
  classical
  let A := outN adj y
  let Z := second adj y
  let W (a : V) := outN adj a ∩ A
  let S (a : V) := outN adj a ∩ Z
  let D (a : V) := 11 - (inN adj a).card
  have nA : A.card = 11 := regular y
  have nZ : Z.card = 9 := nine
  have split (a : V) (ha : a ∈ A) : (W a).card + (S a).card = 11 :=
    (row_split adj noDigon y a ha).trans (regular a)
  have bounds (a : V) (ha : a ∈ A) : 2 ≤ (W a).card ∧ (W a).card ≤ 10 := by
    have hs : (S a).card ≤ Z.card := card_le_card inter_subset_right
    have sub : insert a (W a) ⊆ A := insert_subset ha inter_subset_right
    have hc := card_le_card sub
    rw [card_insert_of_notMem (by simp [W, loopless])] at hc
    have := split a ha
    omega
  have grow (a : V) (ha : a ∈ A) :
      (W a).card ≤ (second adj a ∩ (A ∪ Z)).card + ((W a).card - 1) / 3 := by
    obtain ⟨b, hb, low⟩ := small (W a) (card_pos.mp (by have := bounds a ha; omega))
      (bounds a ha).2
    exact CH.CompromiseFrameGrowth.selected adj noDigon A Z (frame_disjoint adj y)
      (fun v hv => row_heads adj noDigon y v hv) 11 (fun v _ => regular v) a ha b hb _ low
  have cap (a c : V) (ha : a ∈ A) (hc : c ∈ S a) (no : (outN adj c ∩ A).card = 0) :
      (inN adj a).card + (second adj a ∩ (A ∪ Z)).card ≤ 10 + (outN adj c ∩ Z).card := by
    have h := capture adj noDigon 11 regular bad y a ha c
      ((mem_outN adj a c).mp (mem_inter.mp hc).1)
    rw [no] at h
    simpa using h
  change 12 ≤ ∑ b ∈ A, D b
  let k := ((W a).card - 1) / 3
  let j := ((S a).card - 1) / 3
  have sz := split a ha
  have wb := bounds a ha
  obtain ⟨b₀, hb₀, blo⟩ := small (W a) (card_pos.mp (by omega)) wb.2
  obtain ⟨c₀, hc₀, clo⟩ := small (S a) (card_pos.mp (by omega)) (by omega)
  have row (b c : V) (hb : b ∈ W a) (hc : c ∈ S a) :
      (W b).card + 1 ≤ (outN adj b ∩ W a).card + (outN adj c ∩ S a).card := by
    have h := row_inequality adj noDigon 11 regular bad y a ha b hb _ le_rfl c hc _ le_rfl
    rw [noReturn c hc] at h
    change (inN adj a).card + (W b).card ≤ 11 - 1 + (outN adj b ∩ W a).card +
      (outN adj c ∩ S a).card + 0 at h
    omega
  change (outN adj b₀ ∩ W a).card ≤ k at blo
  change (outN adj c₀ ∩ S a).card ≤ j at clo
  have sizes : (W a).card = 3*k + 1 ∧ (S a).card = 3*j + 1 ∧ k+j=3 := by
    have := row b₀ c₀ hb₀ hc₀
    have := bounds b₀ (mem_inter.mp hb₀).2
    dsimp [k, j] at *
    omega
  have wr (b : V) (hb : b ∈ W a) : (outN adj b ∩ W a).card = k := by
    apply (CH.CompromiseTenLocal.rigid_small adj loopless noDigon noTri small (W a) k
      (by omega) (by omega) sizes.1 ?_ b hb).1
    intro x hx
    have := row x c₀ hx hc₀
    have := bounds x (mem_inter.mp hx).2
    omega
  have full (b : V) (hb : b ∈ W a) : (W b).card = 2 ∧ S b = Z := by
    have := row b c₀ hb hc₀
    have := wr b hb
    have := bounds b (mem_inter.mp hb).2
    have := split b (mem_inter.mp hb).2
    exact ⟨by omega, eq_of_subset_of_card_le inter_subset_right (by omega)⟩
  have kbound : k ≤ 2 := by
    have sub : outN adj b₀ ∩ W a ⊆ W b₀ :=
      fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).2⟩
    have := card_le_card sub
    have := wr b₀ hb₀
    have := (full b₀ hb₀).1
    omega
  have sr (c : V) (hc : c ∈ S a) : (outN adj c ∩ S a).card = j := by
    apply (CH.CompromiseTenLocal.rigid_small adj loopless noDigon noTri small (S a) j
      (by omega) (by omega) sizes.2.1 ?_ c hc).1
    intro x hx
    have := row b₀ x hb₀ hx
    have := bounds b₀ (mem_inter.mp hb₀).2
    omega
  let M := Z \ S a
  have mcard : M.card = 9 - (S a).card := by
    rw [card_sdiff_of_subset (inter_subset_right : S a ⊆ Z), nZ]
  have dominates (c : V) (hc : c ∈ S a) : M ⊆ outN adj c := by
    have hcap := cap a c ha hc (noReturn c hc)
    have hg := grow a ha
    change (W a).card ≤ _ + k at hg
    have hr := sr c hc
    have dec := card_sdiff_add_card_inter (outN adj c ∩ Z) (S a)
    have heq : (outN adj c ∩ Z) ∩ S a = outN adj c ∩ S a := by
      rw [inter_assoc, inter_eq_right.mpr (inter_subset_right : S a ⊆ Z)]
    rw [heq, hr] at dec
    have sub : (outN adj c ∩ Z) \ S a ⊆ M :=
      sdiff_subset_sdiff_left _ inter_subset_right
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact fun x hx => (mem_inter.mp (mem_sdiff.mp (eq.symm ▸ hx)).1).1
  obtain ⟨t, ht, low⟩ := small M (card_pos.mp (by omega)) (by omega)
  have noT : (outN adj t ∩ A).card = 0 := by
    apply common_column_no_return 11 regular noDigon noTri ha (by omega)
    intro w hw
    rcases mem_union.mp (row_heads adj noDigon y a ha hw) with hA | hZ
    · have bs := (full w (mem_inter.mpr ⟨hw, hA⟩)).2
      have ts : t ∈ S w := bs.symm ▸ (mem_sdiff.mp ht).1
      exact (mem_outN adj w t).mp (mem_inter.mp ts).1
    · exact (mem_outN adj w t).mp (dominates w (mem_inter.mpr ⟨hw, hZ⟩) ht)
  have cheap : (outN adj t ∩ Z).card ≤ (M.card - 1) / 3 := by
    refine (card_le_card (?_ : outN adj t ∩ Z ⊆ outN adj t ∩ M)).trans low
    intro c hc
    refine mem_inter.mpr ⟨(mem_inter.mp hc).1, mem_sdiff.mpr ⟨(mem_inter.mp hc).2, ?_⟩⟩
    intro cs
    exact noDigon t c ((mem_outN adj t c).mp (mem_inter.mp hc).1)
      ((mem_outN adj c t).mp (dominates c cs ht))
  have payments (b : V) (hb : b ∈ W a) : 3 - (M.card - 1) / 3 ≤ D b := by
    obtain ⟨bw, bs⟩ := full b hb
    have bt : t ∈ S b := bs.symm ▸ (mem_sdiff.mp ht).1
    have g := grow b (mem_inter.mp hb).2
    rw [bw] at g
    have := cap b t (mem_inter.mp hb).2 bt noT
    dsimp [D]
    omega
  have total := sum_le_sum payments
  rw [sum_const, smul_eq_mul] at total
  have sub : ∑ b ∈ W a, D b ≤ ∑ b ∈ A, D b :=
    sum_le_sum_of_subset (inter_subset_right : W a ⊆ A)
  have cases : (k = 1 ∧ (W a).card = 4 ∧ M.card = 2) ∨
      (k = 2 ∧ (W a).card = 7 ∧ M.card = 5) := by omega
  rcases cases with ⟨_, w, m⟩ | ⟨_, w, m⟩ <;> rw [w, m] at total <;> omega

/-- With no returning column, the eleven rows pay at least eleven. -/
theorem frame_nine_no_return
    (loopless : ∀ v, ¬ adj v v) (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (small : CH.CompromiseTenLocal.SmallOut adj) (regular : ∀ v, (outN adj v).card = 11)
    (bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 21)
    (y : V) (nine : (second adj y).card = 9)
    (noReturn : ∀ c ∈ second adj y, (outN adj c ∩ outN adj y).card = 0) :
    11 ≤ ∑ a ∈ outN adj y, (11 - (inN adj a).card) := by
  by_cases allPay : ∀ a ∈ outN adj y, 1 ≤ 11 - (inN adj a).card
  · simpa [regular] using sum_le_sum allPay
  push Not at allPay
  obtain ⟨a, ha, low⟩ := allPay
  have := frame_nine_of_unreturned_row loopless noDigon noTri small regular bad y nine a ha
    (by omega) (fun c hc => noReturn c (mem_inter.mp hc).2)
  omega

end CH.CompromiseEleven

/-- info: 'CH.CompromiseEleven.frame_nine_no_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CH.CompromiseEleven.frame_nine_no_return
