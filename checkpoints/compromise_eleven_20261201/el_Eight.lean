import checkpoints.compromise_eleven_20261201.el_Frame
import checkpoints.compromise_eleven_20261201.el_FourCore

/-!
# The eleven/eight frame pays twenty (compromise lane, degree eleven, 1 Dec 2026)

Degree eleven, a root `y` with `|N⁺⁺(y)| = 8`: rows `A = N⁺(y)` (11), columns `Z = N⁺⁺(y)` (8).
Every row has `3 + e(a)` heads in `A` (`e(a)` = columns it misses).  Main result
`frame_eight_charge`: `Σ_{a ∈ A} (11 - in(a)) ≥ 20`.  It covers both in-degree-13 roots (which have
`|N⁺⁺| = 8`, payment 20 needed) and in-degree-12 roots with `|N⁺⁺| = 8` (payment 10 needed).

Paper proof:
* `cheap8`: some column has no head in `A` and at most two heads in `Z`;
* rows pointing to it pay `2`; *weak* rows (`in ≥ 10`) miss it, and there are at least two;
* one returning column `r` (`one_return8`): column in-degree budget
  `Σ_c q(c) = Σ_c p(c) ≤ Σ_c (2 + δ(c)) − (6 + u(r) − ⌊(u(r)−1)/3⌋)`, against the heads of a weak row;
* no returning column: row inequality ⇒ weak rows have `e ≡ 1 (mod 3)`; `e = 1` forces the cheap
  column to be a sink of `Z` (rigidity on seven columns), `e ≥ 4` breaks the arc budget.
-/

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Hypotheses of a degree-eleven compromise counterexample used in the frame analysis. -/
structure Amb11 : Prop where
  loopless : ∀ v, ¬ adj v v
  noDigon : ∀ u v, adj u v → ¬ adj v u
  noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u
  small : CH.CompromiseTenLocal.SmallOut adj
  chFour : ∀ S : Finset V, S.Nonempty → (∀ a ∈ S, 4 ≤ (outN adj a ∩ S).card) → 12 < S.card
  regular : ∀ v, (outN adj v).card = 11
  bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 21

/-- Columns missed by the row `a`. -/
abbrev ex (y a : V) : ℕ := (second adj y \ outN adj a).card
/-- Rows missing the column `c`. -/
abbrev dl (y c : V) : ℕ := (outN adj y \ inN adj c).card
/-- Heads of `c` among the rows. -/
abbrev uu (y c : V) : ℕ := (outN adj c ∩ outN adj y).card
/-- Heads of `c` among the columns. -/
abbrev qq (y c : V) : ℕ := (outN adj c ∩ second adj y).card
/-- Parents of `c` among the columns. -/
abbrev pp (y c : V) : ℕ := (inN adj c ∩ second adj y).card

variable {adj}

theorem Amb11.second_ge_eight (H : Amb11 adj) (v : V) : 8 ≤ (second adj v).card := by
  have hsome : ∃ a ∈ outN adj v, (outN adj a ∩ outN adj v).card ≤ 3 := by
    by_contra none
    push Not at none
    have big := H.chFour (outN adj v) (card_pos.mp (by rw [H.regular]; omega))
      (fun a ha => by have := none a ha; omega)
    rw [H.regular] at big
    omega
  obtain ⟨a, ha, low⟩ := hsome
  have count := degree_bound (outN adj a) (outN adj v) (second adj v)
    (heads_two_steps adj H.noDigon ha)
  rw [H.regular] at count
  omega

theorem Amb11.in_le_thirteen (H : Amb11 adj) (v : V) : (inN adj v).card ≤ 13 := by
  have := H.second_ge_eight v
  have := H.bad v
  omega

section Frame

variable (H : Amb11 adj) (y : V) (h8 : (second adj y).card = 8)
include H h8

theorem row_A (a : V) (ha : a ∈ outN adj y) :
    (outN adj a ∩ outN adj y).card = 3 + ex adj y a := by
  have split := row_split adj H.noDigon y a ha
  rw [H.regular a] at split
  have miss := card_sdiff_add_card_inter (second adj y) (outN adj a)
  rw [inter_comm (second adj y), h8] at miss
  unfold ex
  omega

omit H in
theorem row_Z (a : V) :
    (outN adj a ∩ second adj y).card + ex adj y a = 8 := by
  have miss := card_sdiff_add_card_inter (second adj y) (outN adj a)
  rw [inter_comm (second adj y), h8] at miss
  unfold ex
  omega

omit h8 in
theorem row_A_le_ten (a : V) (ha : a ∈ outN adj y) : (outN adj a ∩ outN adj y).card ≤ 10 := by
  have sub : insert a (outN adj a ∩ outN adj y) ⊆ outN adj y := insert_subset ha inter_subset_right
  have count := card_le_card sub
  rw [card_insert_of_notMem (by simp [H.loopless]), H.regular] at count
  omega

theorem ex_le_seven (a : V) (ha : a ∈ outN adj y) : ex adj y a ≤ 7 := by
  have := row_A H y h8 a ha
  have := row_A_le_ten H y a ha
  omega

omit h8 in
/-- Inside growth: `|W(a)| ≤ |N⁺⁺(a) ∩ (A ∪ Z)| + ⌊(|W(a)| - 1)/3⌋`. -/
theorem inside_growth (a : V) (ha : a ∈ outN adj y) (hpos : 0 < (outN adj a ∩ outN adj y).card) :
    (outN adj a ∩ outN adj y).card ≤ (second adj a ∩ (outN adj y ∪ second adj y)).card +
      ((outN adj a ∩ outN adj y).card - 1) / 3 := by
  obtain ⟨b, hb, low⟩ := H.small (outN adj a ∩ outN adj y) (card_pos.mp hpos)
    (row_A_le_ten H y a ha)
  exact CH.CompromiseFrameGrowth.selected adj H.noDigon (outN adj y) (second adj y)
    (frame_disjoint adj y) (fun a ha => row_heads adj H.noDigon y a ha) 11
    (fun a _ => H.regular a) a ha b hb _ low

/-- Head capture in the eleven/eight frame, with the inside count of `inside_growth`. -/
theorem pay_head8 (a : V) (ha : a ∈ outN adj y) (c : V) (edge : adj a c) :
    (inN adj a).card + 3 + ex adj y a ≤ 10 + uu adj y c + qq adj y c + (2 + ex adj y a) / 3 := by
  have cap := capture adj H.noDigon 11 H.regular H.bad y a ha c edge
  have row := row_A H y h8 a ha
  have grow := inside_growth H y a ha (by omega)
  rw [row] at grow
  have e1 : 3 + ex adj y a - 1 = 2 + ex adj y a := by omega
  rw [e1] at grow
  unfold uu qq
  omega

/-- A row pointing to a column `c` with `u(c) + q(c) ≤ 2` pays at least two. -/
theorem pay_cheap8 (a : V) (ha : a ∈ outN adj y) (c : V) (edge : adj a c) :
    (inN adj a).card + 3 ≤ 10 + uu adj y c + qq adj y c := by
  have h := pay_head8 H y h8 a ha c edge
  have : (2 + ex adj y a) / 3 ≤ ex adj y a := by omega
  omega

theorem omission_sum :
    ∑ a ∈ outN adj y, ex adj y a = ∑ c ∈ second adj y, dl adj y c := by
  have row (a : V) : ex adj y a + (outN adj a ∩ second adj y).card = 8 := by
    have h := card_sdiff_add_card_inter (second adj y) (outN adj a)
    rw [inter_comm (second adj y), h8] at h
    exact h
  have col (c : V) : dl adj y c + (inN adj c ∩ outN adj y).card = 11 := by
    have h := card_sdiff_add_card_inter (outN adj y) (inN adj c)
    rw [inter_comm (outN adj y), H.regular y] at h
    exact h
  have rows := sum_congr rfl (fun a (_ : a ∈ outN adj y) => row a)
  have cols := sum_congr rfl (fun c (_ : c ∈ second adj y) => col c)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, H.regular y, h8] at rows cols
  have dc := double_count adj (outN adj y) (second adj y)
  omega

omit h8 in
theorem dl_le_ten (c : V) (hc : c ∈ second adj y) : dl adj y c ≤ 10 := by
  obtain ⟨_, _, a, ya, ac⟩ := (mem_second adj y c).mp hc
  have mem : a ∈ outN adj y ∩ inN adj c :=
    mem_inter.mpr ⟨(mem_outN adj y a).mpr ya, (mem_inN adj c a).mpr ac⟩
  have pos := card_pos.mpr ⟨a, mem⟩
  have h := card_sdiff_add_card_inter (outN adj y) (inN adj c)
  rw [H.regular y] at h
  unfold dl
  omega

/-- Arc budget on the rows: `2 Σ e ≤ 11 + Σ ⌊(2 + e)/3⌋`. -/
theorem arc_budget8 :
    ∑ a ∈ outN adj y, 2 * ex adj y a ≤ 11 + ∑ a ∈ outN adj y, (2 + ex adj y a) / 3 := by
  have minimum (a : V) (ha : a ∈ outN adj y) : 3 ≤ (outN adj a ∩ outN adj y).card := by
    rw [row_A H y h8 a ha]; omega
  have point (a : V) (ha : a ∈ outN adj y) :
      (inN adj a ∩ outN adj y).card + ex adj y a + 7 ≤ 11 + (2 + ex adj y a) / 3 := by
    have h := CH.CompromiseTenLocal.local_degree_bound adj H.loopless H.noDigon H.noTri H.small
      (outN adj y) 3 (by omega) minimum a ha (row_A_le_ten H y a ha)
    rw [row_A H y h8 a ha, H.regular y] at h
    have e1 : 3 + ex adj y a - 1 = 2 + ex adj y a := by omega
    rw [e1] at h
    omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, sum_const, smul_eq_mul, H.regular y] at total
  have dc := double_count adj (outN adj y) (outN adj y)
  have outs : ∑ a ∈ outN adj y, (outN adj a ∩ outN adj y).card =
      ∑ a ∈ outN adj y, (3 + ex adj y a) := sum_congr rfl (fun a ha => row_A H y h8 a ha)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, H.regular y] at outs
  have twice : ∑ a ∈ outN adj y, 2 * ex adj y a = 2 * ∑ a ∈ outN adj y, ex adj y a := by
    rw [mul_sum]
  omega

/-- At least four rows miss no column (the 4-core lemma at `t = 3`). -/
theorem zero_rows8 : 4 ≤ ((outN adj y).filter (fun a => ex adj y a = 0)).card := by
  have core := four_core_three adj H.loopless H.noDigon H.noTri H.small H.chFour (outN adj y)
    (H.regular y) (fun a ha => by rw [row_A H y h8 a ha]; omega)
  have same : lowSet adj (outN adj y) 3 = (outN adj y).filter (fun a => ex adj y a = 0) := by
    apply filter_congr
    intro a ha
    rw [row_A H y h8 a ha]
    omega
  rw [same] at core
  exact core

/-- Total omission at most nine. -/
theorem omission_le_nine : ∑ a ∈ outN adj y, ex adj y a ≤ 9 := by
  have budget := arc_budget8 H y h8
  have zero := zero_rows8 H y h8
  let P := (outN adj y).filter (fun a => ¬ ex adj y a = 0)
  have split := (outN adj y).card_filter_add_card_filter_not
    (fun a => ex adj y a = 0)
  rw [H.regular y] at split
  have point (a : V) (_ : a ∈ outN adj y) :
      3 * ((2 + ex adj y a) / 3) ≤ 2 * (if ex adj y a = 0 then 0 else 1) + ex adj y a := by
    split_ifs with h
    · rw [h]
    · omega
  have total := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at total
  have ind : ∑ a ∈ outN adj y, (if ex adj y a = 0 then 0 else 1 : ℕ) = P.card := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  rw [ind] at total
  have twice : ∑ a ∈ outN adj y, 2 * ex adj y a = 2 * ∑ a ∈ outN adj y, ex adj y a := by
    rw [mul_sum]
  change _ + P.card = 11 at split
  omega

/-- Return cost: a column with heads among the rows is missed by many rows. -/
theorem return_cost8 (c : V) (hc : c ∈ second adj y) (hu : 1 ≤ uu adj y c) :
    4 + pp adj y c + uu adj y c ≤ dl adj y c + (uu adj y c - 1) / 3 := by
  let A := outN adj y
  let Z := second adj y
  let Q := outN adj c ∩ A
  let S := A \ inN adj c
  have qS : Q ⊆ S := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h =>
      H.noDigon c x ((mem_outN adj c x).mp (mem_inter.mp hx).1) ((mem_inN adj c x).mp h)⟩
  have qle : Q.card ≤ 10 := (card_le_card qS).trans (dl_le_ten H y c hc)
  obtain ⟨b, hb, low⟩ := H.small Q (card_pos.mp hu) qle
  have cb : adj c b := (mem_outN adj c b).mp (mem_inter.mp hb).1
  have bA : b ∈ A := (mem_inter.mp hb).2
  have sub : outN adj b ∩ A ⊆ Q ∪ (S \ Q) := by
    intro x hx
    have bx := (mem_outN adj b x).mp (mem_inter.mp hx).1
    have xS : x ∈ S := mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h =>
      H.noTri c b x cb bx ((mem_inN adj c x).mp h)⟩
    by_cases xQ : x ∈ Q
    · exact mem_union_left _ xQ
    · exact mem_union_right _ (mem_sdiff.mpr ⟨xS, xQ⟩)
  have bound := degree_bound (outN adj b ∩ A) Q (S \ Q) sub
  have eq : (outN adj b ∩ A) ∩ Q = outN adj b ∩ Q := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_inter.mp h.2).2⟩, h.2⟩⟩
  rw [eq, card_sdiff_of_subset qS] at bound
  have missSub : insert c (inN adj c ∩ Z) ⊆ Z \ outN adj b := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨hc, fun h => H.noDigon x b cb ((mem_outN adj b x).mp h)⟩
    · refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h => ?_⟩
      exact H.noTri c b x cb ((mem_outN adj b x).mp h) ((mem_inN adj c x).mp (mem_inter.mp hx).1)
  have missCard := card_le_card missSub
  rw [card_insert_of_notMem (by simp [H.loopless])] at missCard
  have row := row_A H y h8 b bA
  change (outN adj b ∩ Q).card ≤ (Q.card - 1) / 3 at low
  change (outN adj b ∩ A).card ≤ (outN adj b ∩ Q).card + (S.card - Q.card) at bound
  have sq := card_le_card qS
  change 4 + (inN adj c ∩ Z).card + Q.card ≤ S.card + (Q.card - 1) / 3
  change (outN adj b ∩ A).card = 3 + (Z \ outN adj b).card at row
  omega

/-- At most one column has heads among the rows. -/
theorem one_return8 (c₁ c₂ : V) (h₁ : c₁ ∈ second adj y) (h₂ : c₂ ∈ second adj y) (ne : c₁ ≠ c₂)
    (u₁ : 1 ≤ uu adj y c₁) (u₂ : 1 ≤ uu adj y c₂) : False := by
  have r₁ := return_cost8 H y h8 c₁ h₁ u₁
  have r₂ := return_cost8 H y h8 c₂ h₂ u₂
  have pair : dl adj y c₁ + dl adj y c₂ ≤ ∑ c ∈ second adj y, dl adj y c := by
    have sub : ({c₁, c₂} : Finset V) ⊆ second adj y := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact h₁
      · rw [mem_singleton.mp hx]; exact h₂
    have := sum_le_sum_of_subset (f := fun c => dl adj y c) sub
    rw [sum_pair ne] at this
    exact this
  have total := omission_sum H y h8
  have nine := omission_le_nine H y h8
  have f₁ : (uu adj y c₁ - 1) / 3 < uu adj y c₁ := by omega
  have f₂ : (uu adj y c₂ - 1) / 3 < uu adj y c₂ := by omega
  omega

omit h8 in
/-- Column in-degree cap: `p(c) ≤ 2 + δ(c)`. -/
theorem col_cap8 (c : V) : pp adj y c + 11 ≤ 13 + dl adj y c := by
  have disj : Disjoint (inN adj c ∩ outN adj y) (inN adj c ∩ second adj y) :=
    (frame_disjoint adj y).mono inter_subset_right inter_subset_right
  have sub : (inN adj c ∩ outN adj y) ∪ (inN adj c ∩ second adj y) ⊆ inN adj c :=
    union_subset inter_subset_left inter_subset_left
  have count := card_le_card sub
  rw [card_union_of_disjoint disj] at count
  have split := card_sdiff_add_card_inter (outN adj y) (inN adj c)
  rw [inter_comm (outN adj y), H.regular y] at split
  have cap := H.in_le_thirteen c
  unfold pp dl
  omega

omit H h8 in
theorem sum_pq : ∑ c ∈ second adj y, pp adj y c = ∑ c ∈ second adj y, qq adj y c :=
  (double_count adj (second adj y) (second adj y)).symm

/-- A column with no head among the rows and at most two among the columns. -/
theorem cheap8 : ∃ c ∈ second adj y, uu adj y c = 0 ∧ qq adj y c ≤ 2 := by
  obtain ⟨c0, hc0, low0⟩ := H.small (second adj y) (card_pos.mp (by rw [h8]; omega))
    (by rw [h8]; omega)
  rw [h8] at low0
  by_cases u0 : uu adj y c0 = 0
  · exact ⟨c0, hc0, u0, by simpa using low0⟩
  by_contra none
  push Not at none
  have others (c : V) (hc : c ∈ second adj y) (ne : c ≠ c0) : uu adj y c = 0 := by
    by_contra pos
    exact one_return8 H y h8 c c0 hc hc0 ne (by omega) (by omega)
  have big (c : V) (hc : c ∈ second adj y) (ne : c ≠ c0) : 3 ≤ qq adj y c := by
    have := none c hc (others c hc ne)
    omega
  let S := (second adj y).erase c0
  have sizeS : S.card = 7 := by rw [card_erase_of_mem hc0, h8]
  have inS (c : V) (hc : c ∈ S) : 2 ≤ (outN adj c ∩ S).card := by
    have hcZ := (mem_erase.mp hc).2
    have ne := (mem_erase.mp hc).1
    have sub : outN adj c ∩ second adj y ⊆ (outN adj c ∩ S) ∪ {c0} := by
      intro x hx
      by_cases h : x = c0
      · exact mem_union_right _ (mem_singleton.mpr h)
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨h, (mem_inter.mp hx).2⟩⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le (outN adj c ∩ S) {c0}
    rw [card_singleton] at c2
    have hh := big c hcZ ne
    unfold qq at hh
    omega
  have rigid := CH.CompromiseTenLocal.rigid_small adj H.loopless H.noDigon H.noTri H.small S 2
    (by omega) (by omega) sizeS inS
  have toC0 (c : V) (hc : c ∈ S) : adj c c0 := by
    by_contra no
    have sub : outN adj c ∩ second adj y ⊆ outN adj c ∩ S := by
      intro x hx
      refine mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨?_, (mem_inter.mp hx).2⟩⟩
      intro h
      subst h
      exact no ((mem_outN adj c x).mp (mem_inter.mp hx).1)
    have := card_le_card sub
    have := (rigid c hc).1
    have hh := big c (mem_erase.mp hc).2 (mem_erase.mp hc).1
    unfold qq at hh
    omega
  have preds : S ⊆ inN adj c0 ∩ second adj y := by
    intro c hc
    exact mem_inter.mpr ⟨(mem_inN adj c0 c).mpr (toC0 c hc), (mem_erase.mp hc).2⟩
  have pbig := card_le_card preds
  rw [sizeS] at pbig
  have rc := return_cost8 H y h8 c0 hc0 (by omega)
  have dle := dl_le_ten H y c0 hc0
  have fl : (uu adj y c0 - 1) / 3 < uu adj y c0 := by omega
  change 7 ≤ pp adj y c0 at pbig
  omega

/-- Row inequality in the eleven/eight frame (degree-specific instance of `row_inequality`). -/
theorem row_ineq8 (a : V) (ha : a ∈ outN adj y) :
    ∃ b ∈ outN adj a ∩ outN adj y, ∃ c ∈ outN adj a ∩ second adj y,
      (inN adj a).card + 3 + ex adj y b ≤
        10 + (2 + ex adj y a) / 3 + (7 - ex adj y a) / 3 + uu adj y c := by
  have rowA := row_A H y h8 a ha
  have rowZ := row_Z y h8 a
  have e7 := ex_le_seven H y h8 a ha
  obtain ⟨b, hb, lowb⟩ := H.small (outN adj a ∩ outN adj y) (card_pos.mp (by omega))
    (row_A_le_ten H y a ha)
  obtain ⟨c, hc, lowc⟩ := H.small (outN adj a ∩ second adj y) (card_pos.mp (by omega))
    (by omega)
  have ri := row_inequality adj H.noDigon 11 H.regular H.bad y a ha b hb _ lowb c hc _ lowc
  rw [row_A H y h8 b (mem_inter.mp hb).2, rowA] at ri
  have e1 : 3 + ex adj y a - 1 = 2 + ex adj y a := by omega
  have e2 : (outN adj a ∩ second adj y).card - 1 = 7 - ex adj y a := by omega
  rw [e1, e2] at ri
  exact ⟨b, hb, c, hc, by unfold uu; omega⟩

/-- Weak rows (`in ≥ 10`) all missing at least four columns: at most one of them. -/
theorem weak_budget (Wk : Finset V) (sub : Wk ⊆ outN adj y)
    (four : ∀ a ∈ Wk, 4 ≤ ex adj y a) : Wk.card ≤ 1 := by
  have budget := arc_budget8 H y h8
  have point (a : V) (_ : a ∈ outN adj y) :
      (2 + ex adj y a) / 3 + (if a ∈ Wk then 6 else 0) ≤ 2 * ex adj y a := by
    split_ifs with h
    · have := four a h; omega
    · omega
  have total := sum_le_sum point
  rw [sum_add_distrib] at total
  have ind : ∑ a ∈ outN adj y, (if a ∈ Wk then 6 else 0 : ℕ) = 6 * Wk.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
    congr 2
    ext a
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
  rw [ind] at total
  omega

/-- **The eleven/eight frame pays twenty.** -/
theorem frame_eight_charge : 20 ≤ ∑ a ∈ outN adj y, (11 - (inN adj a).card) := by
  classical
  by_contra hlow
  push Not at hlow
  have T9 := omission_le_nine H y h8
  have Tsum := omission_sum H y h8
  obtain ⟨cs, hcs, ucs, qcs⟩ := cheap8 H y h8
  -- weak rows
  let Wk := (outN adj y).filter (fun a => 10 ≤ (inN adj a).card)
  let Nw := (outN adj y).filter (fun a => ¬ 10 ≤ (inN adj a).card)
  have split := (outN adj y).card_filter_add_card_filter_not
    (fun a => 10 ≤ (inN adj a).card)
  rw [H.regular y] at split
  change Wk.card + Nw.card = 11 at split
  have payNw : 2 * Nw.card ≤ ∑ a ∈ outN adj y, (11 - (inN adj a).card) := by
    have point (a : V) (_ : a ∈ outN adj y) :
        (if ¬ 10 ≤ (inN adj a).card then 2 else 0) ≤ 11 - (inN adj a).card := by
      split_ifs <;> omega
    have total := sum_le_sum point
    rw [← sum_filter, sum_const, smul_eq_mul] at total
    change Nw.card * 2 ≤ _ at total
    omega
  have wk2 : 2 ≤ Wk.card := by omega
  have wkA (a : V) (ha : a ∈ Wk) : a ∈ outN adj y := (mem_filter.mp ha).1
  have wkIn (a : V) (ha : a ∈ Wk) : 10 ≤ (inN adj a).card := (mem_filter.mp ha).2
  have weakMiss (a : V) (ha : a ∈ Wk) : ¬ adj a cs := by
    intro edge
    have := pay_cheap8 H y h8 a (wkA a ha) cs edge
    have := wkIn a ha
    omega
  have weakEx (a : V) (ha : a ∈ Wk) : 1 ≤ ex adj y a :=
    card_pos.mpr ⟨cs, mem_sdiff.mpr ⟨hcs, fun h => weakMiss a ha ((mem_outN adj a cs).mp h)⟩⟩
  -- rows pointing to a sink column pay four
  have sinkPay (c : V) (u0 : uu adj y c = 0) (q0 : qq adj y c = 0) (a : V)
      (ha : a ∈ outN adj y) (edge : adj a c) : 4 ≤ 11 - (inN adj a).card := by
    have := pay_cheap8 H y h8 a ha c edge
    omega
  -- the parents of `cs` among the rows
  let Pc := (outN adj y).filter (fun a => adj a cs)
  have pcCard : Pc.card + dl adj y cs = 11 := by
    have h := card_sdiff_add_card_inter (outN adj y) (inN adj cs)
    rw [H.regular y] at h
    have same : outN adj y ∩ inN adj cs = Pc := by
      ext a; simp [Pc]
    rw [same] at h
    unfold dl
    omega
  by_cases hret : ∃ r ∈ second adj y, 1 ≤ uu adj y r
  · obtain ⟨r, hr, ur⟩ := hret
    have uniq (c : V) (hc : c ∈ second adj y) (ne : c ≠ r) : uu adj y c = 0 := by
      by_contra pos
      exact one_return8 H y h8 c r hc hr ne (by omega) ur
    have rc := return_cost8 H y h8 r hr ur
    have rcs : r ≠ cs := by intro h; subst h; omega
    -- column budget
    have colbudget : ∑ c ∈ second adj y, pp adj y c + 6 + uu adj y r ≤
        16 + ∑ c ∈ second adj y, dl adj y c + (uu adj y r - 1) / 3 := by
      have point (c : V) (_ : c ∈ second adj y) :
          pp adj y c + (if c = r then 6 + uu adj y r else 0) ≤
            2 + dl adj y c + (if c = r then (uu adj y r - 1) / 3 else 0) := by
        split_ifs with h
        · subst h; omega
        · have := col_cap8 H y c; omega
      have total := sum_le_sum point
      simp only [sum_add_distrib, sum_ite_eq', hr, ite_true, sum_const, smul_eq_mul, h8] at total
      omega
    have pq := sum_pq y (adj := adj)
    have sumU (s : Finset V) (hs : s ⊆ second adj y) :
        ∑ c ∈ s, uu adj y c ≤ uu adj y r := by
      calc ∑ c ∈ s, uu adj y c ≤ ∑ c ∈ s, (if c = r then uu adj y r else 0) := by
            apply sum_le_sum
            intro c hc
            split_ifs with h
            · rw [h]
            · rw [uniq c (hs hc) h]
        _ ≤ uu adj y r := by
            rw [sum_ite_eq']
            split_ifs <;> omega
    have dlPair : dl adj y cs + dl adj y r ≤ ∑ c ∈ second adj y, dl adj y c := by
      have sub : ({cs, r} : Finset V) ⊆ second adj y := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hcs
        · rw [mem_singleton.mp hx]; exact hr
      have := sum_le_sum_of_subset (f := fun c => dl adj y c) sub
      rw [sum_pair (Ne.symm rcs)] at this
      exact this
    have flr : (uu adj y r - 1) / 3 ≤ 3 := by
      have := card_le_card (inter_subset_right : outN adj r ∩ outN adj y ⊆ outN adj y)
      rw [H.regular y] at this
      change uu adj y r ≤ 11 at this
      omega
    by_cases h1 : ∃ a ∈ Wk, ex adj y a = 1
    · obtain ⟨a, ha, e1⟩ := h1
      have aA := wkA a ha
      have missOnly : second adj y \ outN adj a = {cs} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨mem_sdiff.mpr ⟨hcs, fun h => weakMiss a ha ((mem_outN adj a cs).mp h)⟩, ?_⟩
        intro x hx
        have one : (second adj y \ outN adj a).card = 1 := e1
        obtain ⟨z, hz⟩ := card_eq_one.mp one
        have xz : x = z := by rw [hz] at hx; exact mem_singleton.mp hx
        have csz : cs = z := by
          have : cs ∈ second adj y \ outN adj a :=
            mem_sdiff.mpr ⟨hcs, fun h => weakMiss a ha ((mem_outN adj a cs).mp h)⟩
          rw [hz] at this; exact mem_singleton.mp this
        rw [xz, csz]
      have headOf (c : V) (hc : c ∈ second adj y) (ne : c ≠ cs) : adj a c := by
        by_contra no
        have : c ∈ second adj y \ outN adj a := mem_sdiff.mpr ⟨hc, fun h => no ((mem_outN adj a c).mp h)⟩
        rw [missOnly] at this
        exact ne (mem_singleton.mp this)
      have big (c : V) (hc : c ∈ second adj y) (ne : c ≠ cs) :
          3 ≤ uu adj y c + qq adj y c := by
        have := pay_head8 H y h8 a aA c (headOf c hc ne)
        have := wkIn a ha
        rw [e1] at *
        omega
      -- Σ_c q(c) ≥ 18 + q(cs)
      have sumq : 18 + qq adj y cs ≤ ∑ c ∈ second adj y, qq adj y c := by
        have point (c : V) (hc : c ∈ second adj y) :
            (if c = cs then qq adj y cs else 3) ≤ qq adj y c + (if c = r then 3 else 0) := by
          by_cases h : c = cs
          · subst c; simp [Ne.symm rcs]
          · by_cases hr' : c = r
            · simp [hr', rcs]
            · have high := big c hc h
              rw [uniq c hc hr'] at high
              simpa [h, hr'] using high
        have total := sum_le_sum point
        rw [sum_add_distrib, sum_ite_eq' (second adj y) r, ite_eq_left hr] at total
        have lhs : ∑ c ∈ second adj y, (if c = cs then qq adj y cs else 3) = qq adj y cs + 3 * 7 := by
          rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
          have f1 : (second adj y).filter (fun c => c = cs) = {cs} := by
            ext x; simp only [mem_filter, mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hcs, h⟩⟩
          have f2 := (second adj y).card_filter_add_card_filter_not (fun c => c = cs)
          rw [f1, card_singleton, h8] at f2
          rw [f1, card_singleton]
          omega
        rw [lhs] at total
        omega
      have q0 : qq adj y cs = 0 := by omega
      have many : 7 ≤ Pc.card := by omega
      have pay : 4 * Pc.card ≤ ∑ a ∈ outN adj y, (11 - (inN adj a).card) := by
        have point (a : V) (_ : a ∈ outN adj y) :
            (if adj a cs then 4 else 0) ≤ 11 - (inN adj a).card := by
          split_ifs with h
          · exact sinkPay cs ucs q0 a (by assumption) h
          · omega
        have total := sum_le_sum point
        rw [← sum_filter, sum_const, smul_eq_mul] at total
        change Pc.card * 4 ≤ _ at total
        omega
      omega
    · push Not at h1
      have h23 : ∃ a ∈ Wk, 2 ≤ ex adj y a ∧ ex adj y a ≤ 3 := by
        by_contra none
        push Not at none
        have four (a : V) (ha : a ∈ Wk) : 4 ≤ ex adj y a := by
          have := weakEx a ha
          have := h1 a ha
          by_contra lt
          have := none a ha (by omega)
          omega
        have := weak_budget H y h8 Wk (filter_subset _ _) four
        omega
      obtain ⟨a, ha, e2, e3⟩ := h23
      have aA := wkA a ha
      let Sa := outN adj a ∩ second adj y
      have saCard : Sa.card + ex adj y a = 8 := row_Z y h8 a
      have each (c : V) (hc : c ∈ Sa) :
          (3 + ex adj y a - (2 + ex adj y a) / 3) ≤ uu adj y c + qq adj y c := by
        have := pay_head8 H y h8 a aA c ((mem_outN adj a c).mp (mem_inter.mp hc).1)
        have := wkIn a ha
        omega
      have sumBound := card_nsmul_le_sum Sa (fun c => uu adj y c + qq adj y c) _ each
      rw [smul_eq_mul, sum_add_distrib] at sumBound
      have uSa := sumU Sa inter_subset_right
      have qSa : ∑ c ∈ Sa, qq adj y c ≤ ∑ c ∈ second adj y, qq adj y c :=
        sum_le_sum_of_subset inter_subset_right
      rcases (by omega : ex adj y a = 2 ∨ ex adj y a = 3) with h | h
      · rw [h] at sumBound saCard
        have : Sa.card = 6 := by omega
        rw [this] at sumBound
        omega
      · rw [h] at sumBound saCard
        have : Sa.card = 5 := by omega
        rw [this] at sumBound
        omega
  · push Not at hret
    have u0 (c : V) (hc : c ∈ second adj y) : uu adj y c = 0 := by
      have := hret c hc; omega
    -- every row pays at least one
    have payOne (a : V) (ha : a ∈ outN adj y) : (inN adj a).card ≤ 10 := by
      obtain ⟨b, hb, c, hc, ri⟩ := row_ineq8 H y h8 a ha
      rw [u0 c (mem_inter.mp hc).2] at ri
      have := ex_le_seven H y h8 a ha
      omega
    -- weak rows have `e ≡ 1 (mod 3)`
    have weakMod (a : V) (ha : a ∈ Wk) : ex adj y a % 3 = 1 := by
      obtain ⟨b, hb, c, hc, ri⟩ := row_ineq8 H y h8 a (wkA a ha)
      rw [u0 c (mem_inter.mp hc).2] at ri
      have := ex_le_seven H y h8 a (wkA a ha)
      have := wkIn a ha
      omega
    by_cases h1 : ∃ a ∈ Wk, ex adj y a = 1
    · obtain ⟨a, ha, e1⟩ := h1
      have aA := wkA a ha
      have missOnly : second adj y \ outN adj a = {cs} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨mem_sdiff.mpr ⟨hcs, fun h => weakMiss a ha ((mem_outN adj a cs).mp h)⟩, ?_⟩
        intro x hx
        have one : (second adj y \ outN adj a).card = 1 := e1
        obtain ⟨z, hz⟩ := card_eq_one.mp one
        have xz : x = z := by rw [hz] at hx; exact mem_singleton.mp hx
        have csz : cs = z := by
          have : cs ∈ second adj y \ outN adj a :=
            mem_sdiff.mpr ⟨hcs, fun h => weakMiss a ha ((mem_outN adj a cs).mp h)⟩
          rw [hz] at this; exact mem_singleton.mp this
        rw [xz, csz]
      have big (c : V) (hc : c ∈ second adj y) (ne : c ≠ cs) : 3 ≤ qq adj y c := by
        have edge : adj a c := by
          by_contra no
          have : c ∈ second adj y \ outN adj a :=
            mem_sdiff.mpr ⟨hc, fun h => no ((mem_outN adj a c).mp h)⟩
          rw [missOnly] at this
          exact ne (mem_singleton.mp this)
        have := pay_head8 H y h8 a aA c edge
        have := wkIn a ha
        rw [u0 c hc, e1] at *
        omega
      let S := (second adj y).erase cs
      have sizeS : S.card = 7 := by rw [card_erase_of_mem hcs, h8]
      have inS (c : V) (hc : c ∈ S) : 2 ≤ (outN adj c ∩ S).card := by
        have hcZ := (mem_erase.mp hc).2
        have ne := (mem_erase.mp hc).1
        have sub : outN adj c ∩ second adj y ⊆ (outN adj c ∩ S) ∪ {cs} := by
          intro x hx
          by_cases h : x = cs
          · exact mem_union_right _ (mem_singleton.mpr h)
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,
              mem_erase.mpr ⟨h, (mem_inter.mp hx).2⟩⟩)
        have c1 := card_le_card sub
        have c2 := card_union_le (outN adj c ∩ S) {cs}
        rw [card_singleton] at c2
        have hh := big c hcZ ne
        unfold qq at hh
        omega
      have rigid := CH.CompromiseTenLocal.rigid_small adj H.loopless H.noDigon H.noTri H.small S 2
        (by omega) (by omega) sizeS inS
      have toCs (c : V) (hc : c ∈ S) : adj c cs := by
        by_contra no
        have sub : outN adj c ∩ second adj y ⊆ outN adj c ∩ S := by
          intro x hx
          refine mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨?_, (mem_inter.mp hx).2⟩⟩
          intro h
          subst h
          exact no ((mem_outN adj c x).mp (mem_inter.mp hx).1)
        have := card_le_card sub
        have := (rigid c hc).1
        have hh := big c (mem_erase.mp hc).2 (mem_erase.mp hc).1
        unfold qq at hh
        omega
      have q0 : qq adj y cs = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have xZ := (mem_inter.mp hx).2
        have csx := (mem_outN adj cs x).mp (mem_inter.mp hx).1
        have ne : x ≠ cs := by intro h; subst h; exact H.loopless x csx
        exact H.noDigon cs x csx (toCs x (mem_erase.mpr ⟨ne, xZ⟩))
      have zeroRows := zero_rows8 H y h8
      have zeroSub : (outN adj y).filter (fun a => ex adj y a = 0) ⊆ Pc := by
        intro a ha
        refine mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩
        by_contra no
        have : cs ∈ second adj y \ outN adj a :=
          mem_sdiff.mpr ⟨hcs, fun h => no ((mem_outN adj a cs).mp h)⟩
        have pos := card_pos.mpr ⟨cs, this⟩
        have zero : (second adj y \ outN adj a).card = 0 := (mem_filter.mp ha).2
        omega
      have many := card_le_card zeroSub
      have pay : 11 + 3 * Pc.card ≤ ∑ a ∈ outN adj y, (11 - (inN adj a).card) := by
        have point (a : V) (ha : a ∈ outN adj y) :
            1 + (if adj a cs then 3 else 0) ≤ 11 - (inN adj a).card := by
          split_ifs with h
          · have := sinkPay cs (u0 cs hcs) q0 a ha h; omega
          · have := payOne a ha; omega
        have total := sum_le_sum point
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
          H.regular y] at total
        change 11 * 1 + Pc.card * 3 ≤ _ at total
        omega
      omega
    · push Not at h1
      have four (a : V) (ha : a ∈ Wk) : 4 ≤ ex adj y a := by
        have := weakMod a ha
        have := weakEx a ha
        have := h1 a ha
        omega
      have := weak_budget H y h8 Wk (filter_subset _ _) four
      omega

end Frame

end CH.CompromiseEleven

#print axioms CH.CompromiseEleven.Amb11.second_ge_eight
#print axioms CH.CompromiseEleven.omission_le_nine
#print axioms CH.CompromiseEleven.cheap8
/-- info: 'CH.CompromiseEleven.frame_eight_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CH.CompromiseEleven.frame_eight_charge
