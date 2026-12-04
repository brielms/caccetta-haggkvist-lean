import checkpoints.gate6.DegreeSevenSixHost
import LeanCH.BR.BRWideFirstFunnel

namespace LeanCH.BR.DegreeSevenShell

open Finset BRq2 BRq3 BR45

variable {D : CH.Digraph} {W : Finset ℕ}

/-- Through radius three, the root-erased ball consists exactly of positive
walk endpoints under the short-cycle exclusion. -/
theorem mem_positiveBall_iff {v x k : ℕ} (free : QFree D W 3) (small : k ≤ 3) :
    x ∈ positiveBall D W v k ↔ x ∈ W ∧ ∃ m, 1 ≤ m ∧ m ≤ k ∧ Walk D W v x m := by
  constructor
  · intro hx
    obtain ⟨ne, hit⟩ := mem_erase.mp hx
    obtain ⟨mem, m, bound, walk⟩ := mem_ball.mp hit
    refine ⟨mem, m, ?_, bound, walk⟩
    by_contra! bad
    obtain rfl : m = 0 := by omega
    cases walk with | refl => exact ne rfl
  · rintro ⟨mem, m, pos, bound, walk⟩
    exact mem_erase.mpr ⟨fun eq => free v m pos (bound.trans small) (eq ▸ walk),
      mem_ball.mpr ⟨mem, m, bound, walk⟩⟩

/-- With five exact second neighbors at a degree-seven root, every first
successor has outdegree seven and satisfies the singleton bound itself. -/
theorem five_second_successor {v a : ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (minimum : ∀ z ∈ W, 7 ≤ (outN D W z).card) (atRoot : (outN D W v).card = 7)
    (five : (secondShell D W v).card = 5) (arc : a ∈ outN D W v) :
    (outN D W a).card = 7 ∧ 19 ≤ (positiveBall D W a 3).card := by
  classical
  let A := outN D W v
  let B := secondShell D W v
  let C := ball D W v 3 \ ball D W v 2
  change B.card = 5 at five
  change A.card = 7 at atRoot
  have aW := outN_subset arc
  have av : A ⊆ W := outN_subset
  have bv : B ⊆ W := fun _ hx => ball_subset (mem_of_mem_erase (mem_sdiff.mp hx).1)
  have cv : C ⊆ W := fun _ hx => ball_subset (mem_sdiff.mp hx).1
  have keep : A ⊆ positiveBall D W v 2 := fun x hx => mem_erase.mpr
    ⟨fun eq => loopfree free (by decide) mem (eq ▸ (mem_outN.mp hx).2),
      ball_mono_radius (by decide : 1 ≤ 2) ((mem_ball_one mem).mpr (Or.inr hx))⟩
  have ab : A ∪ B = positiveBall D W v 2 := union_sdiff_of_subset keep
  have abc : (A ∪ B) ∪ C = positiveBall D W v 3 := by
    rw [ab]
    exact (erase_ball_succ_eq_union (D := D) (k := 2) mem).symm
  have outsideA (x) (hx : x ∈ A) : outN D W x ⊆ outN D (A ∪ B) x := by
    rw [ab]
    exact outN_prefix_erase_root free mem (by decide : 1+1 ≤ 3) ((mem_ball_one mem).mpr (Or.inr hx))
  have budgetA (x) (hx : x ∈ A) : (outN D W x).card ≤ (outN D A x).card + (outN D B x).card := by
    have h := card_le_card (outsideA x hx)
    rw [outN_union] at h
    exact h.trans (card_union_le ..)
  have minA (x) (hx : x ∈ A) : 2 ≤ (outN D A x).card := by
    have h := budgetA x hx
    have k := minimum x (av hx)
    have b := card_le_card (outN_subset (D := D) (W := B) (y := x))
    omega
  have two : Ball 3 2 := fun G T clean rows z hz =>
    ball_growth 3 (by decide) G T clean (fun x hx => (rows x hx).ge) z hz 2 (by decide)
  have regular := (dt_reg (by decide : 1 ≤ 3) two (free.mono_set av) minA atRoot).1
  have complete (x) (hx : x ∈ A) : outN D B x = B := by
    apply eq_of_subset_of_card_le outN_subset
    have h := budgetA x hx
    have enough := minimum x (av hx)
    rw [regular x hx] at h
    omega
  have allB {x y} (hx : x ∈ A) (hy : y ∈ B) : D x y = true :=
    (mem_outN.mp (show y ∈ outN D B x from (complete x hx).symm ▸ hy)).2
  have count := budgetA a arc
  rw [regular a arc, complete a arc, five] at count
  refine ⟨le_antisymm (by omega) (minimum a aW), ?_⟩
  by_contra! small
  have pred (x) (hx : x ∈ C) : ∃ y ∈ B, D y x = true := by
    obtain ⟨hy3, hy2⟩ := mem_sdiff.mp hx
    obtain ⟨y, h2, edge⟩ := ball_succ_pred mem hy3 hy2
    have no1 : y ∉ ball D W v 1 := fun h => hy2 (ball_step h (cv hx) edge)
    refine ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => no1 (eq.symm ▸ self_mem_ball mem), h2⟩, ?_⟩, edge⟩
    exact fun h => no1 ((mem_ball_one mem).mpr (Or.inr h))
  have noBA {x y} (hx : x ∈ B) (hy : y ∈ A) : ¬D x y = true :=
    digonfree free (by decide) (av hy) (bv hx) (allB hy hx)
  have noCA {x y} (hx : x ∈ C) (hy : y ∈ A) : ¬D x y = true := by
    intro edge
    obtain ⟨z, hz, zx⟩ := pred x hx
    exact free y 3 (by decide) (by decide) (.step (bv hz) (allB hy hz) (.step (cv hx) zx (.step (av hy) edge (.refl y))))
  have Bkeep (x) (hx : x ∈ B) : outN D W x ⊆ outN D (B ∪ C) x := by
    intro z hz
    have rows := outN_prefix_erase_root free mem (by decide : 2+1 ≤ 3) (mem_of_mem_erase (mem_sdiff.mp hx).1)
    have h : z ∈ (A ∪ B) ∪ C := abc ▸ outN_subset (rows hz)
    rcases mem_union.mp h with abHit | third
    · rcases mem_union.mp abHit with ha | hb
      · exact (noBA hx ha (mem_outN.mp hz).2).elim
      · exact mem_outN.mpr ⟨mem_union_left _ hb, (mem_outN.mp hz).2⟩
    · exact mem_outN.mpr ⟨mem_union_right _ third, (mem_outN.mp hz).2⟩
  have Bquota (x) (hx : x ∈ B) : 7 ≤ (outN D (B ∪ C) x).card :=
    (minimum x (bv hx)).trans (card_le_card (Bkeep x hx))
  obtain ⟨z, hz, low⟩ := low_induced_row (free.mono_set bv) (card_pos.mp (by omega)) (by omega)
  have many := Bquota z hz
  rw [outN_union] at many
  have sum := card_union_le (outN D B z) (outN D C z)
  have ext := card_le_card (outN_subset (D := D) (W := C) (y := z))
  have six : 6 ≤ C.card := by omega
  let P := (ball D A a 3).erase a
  let U := (P ∪ B) ∪ C
  let R := positiveBall D W a 3
  have PA : P ⊆ A := fun _ hx => ball_subset (mem_of_mem_erase hx)
  have Psize : 6 ≤ P.card := by
    have growth := ball_growth 3 (by decide) D A (free.mono_set av) minA a arc 3 (by decide)
    change 6 ≤ ((ball D A a 3).erase a).card
    rw [card_erase_of_mem (self_mem_ball (W := A) (u := a) (k := 3) arc)]
    omega
  have PR : P ⊆ R := by
    intro x hx
    obtain ⟨ne, h⟩ := mem_erase.mp hx
    obtain ⟨_, k, time, walk⟩ := mem_ball.mp h
    exact mem_erase.mpr ⟨ne, mem_ball.mpr ⟨av (PA hx), k, time, walk.mono av⟩⟩
  have B1 {x} (hx : x ∈ B) : x ∈ ball D W a 1 := ball_of_adj (bv hx) (allB arc hx)
  have C2 {x} (hx : x ∈ C) : x ∈ ball D W a 2 := by
    obtain ⟨y, hy, edge⟩ := pred x hx
    exact ball_step (B1 hy) (cv hx) edge
  have BnotA {x} (hx : x ∈ B) : x ∉ A := (mem_sdiff.mp hx).2
  have CnotAB {x} (hx : x ∈ C) : x ∉ A ∪ B := by
    intro h
    exact (mem_sdiff.mp hx).2 (mem_of_mem_erase (ab ▸ h : x ∈ positiveBall D W v 2))
  have UR : U ⊆ R := by
    refine union_subset (union_subset PR (fun x hx => mem_erase.mpr ⟨?_, ball_mono_radius (by decide : 1 ≤ 3) (B1 hx)⟩))
      (fun x hx => mem_erase.mpr ⟨?_, ball_mono_radius (by decide : 2 ≤ 3) (C2 hx)⟩)
    · exact fun eq => BnotA hx (eq ▸ arc)
    · exact fun eq => CnotAB hx (mem_union_left _ (eq ▸ arc))
  have PB : Disjoint P B := disjoint_left.mpr fun _ hp hb => BnotA hb (PA hp)
  have PC : Disjoint (P ∪ B) C := disjoint_left.mpr fun _ h hc =>
    CnotAB hc (union_subset_union PA (Subset.rfl : B ⊆ B) h)
  have Usize : U.card = P.card + B.card + C.card := by
    change ((P ∪ B) ∪ C).card = _
    rw [card_union_of_disjoint PC, card_union_of_disjoint PB]
  have room := card_le_card UR
  have gap := card_sdiff_add_card_eq_card UR
  change R.card < 19 at small
  have Cquota (x) (hx : x ∈ C) : 6 ≤ (outN D (B ∪ C) x).card := by
    have spill : outN D W x ⊆ outN D (B ∪ C) x ∪ (R \ U) := by
      intro y hy
      by_cases inside : y ∈ B ∪ C
      · exact mem_union_left _ (mem_outN.mpr ⟨inside, (mem_outN.mp hy).2⟩)
      have hit := outN_subset (outN_prefix_erase_root free aW (by decide : 2+1 ≤ 3) (C2 hx) hy)
      refine mem_union_right _ (mem_sdiff.mpr ⟨hit, ?_⟩)
      intro h
      rcases mem_union.mp h with h | hc
      · rcases mem_union.mp h with hp | hb
        · exact noCA hx (PA hp) (mem_outN.mp hy).2
        · exact inside (mem_union_left _ hb)
      · exact inside (mem_union_right _ hc)
    have hl := (card_le_card spill).trans (card_union_le _ _)
    have mh := minimum x (cv hx)
    omega
  have live : (B ∪ C).Nonempty := (card_pos.mp (show 0 < B.card by omega)).mono subset_union_left
  have contradiction := induced_size (free.mono_set (union_subset bv cv)) live (by decide : 0 < 6) (by decide)
    (fun x hx => (mem_union.mp hx).elim (fun h => (by decide : 6 ≤ 7).trans (Bquota x h)) (Cquota x))
  have bound := card_union_le B C
  omega

/-- From every minimum-degree root of degree at most seven, a minimum-degree
witness lies at the root or one outgoing step away. -/
theorem minimum_seven_nearby {v d : ℕ} (free : QFree D W 3) (mem : v ∈ W)
    (minimum : ∀ x ∈ W, d ≤ (outN D W x).card) (degree : (outN D W v).card = d)
    (small : d ≤ 7) : ∃ z ∈ insert v (outN D W v), (outN D W z).card = d ∧
      3 * d ≤ (positiveBall D W z 3).card + 2 := by
  by_cases good : 3*d ≤ (positiveBall D W v 3).card + 2
  · exact ⟨v, mem_insert_self .., degree, good⟩
  have result := strict_root_profiles free mem minimum degree small (by omega)
  obtain ⟨rfl, five | six⟩ := result
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (outN D W v).card by omega)
    obtain ⟨deg, ball⟩ := five_second_successor free mem minimum degree five ha
    exact ⟨a, mem_insert_of_mem ha, deg, by omega⟩
  · have h := six_second_root free mem minimum degree six
    omega

/-- In every finite triangle-free oriented digraph with minimum outdegree at
most seven, a minimum-degree vertex satisfies `|B₃⁺(v)| ≥ 3d⁺(v)−2`. -/
theorem exists_seven_ball (free : QFree D W 3) (small : ∃ w ∈ W, (outN D W w).card ≤ 7) :
    ∃ v ∈ W, (∀ x ∈ W, (outN D W v).card ≤ (outN D W x).card) ∧
      3 * (outN D W v).card - 2 ≤ (positiveBall D W v 3).card := by
  obtain ⟨w, hw, small⟩ := small
  obtain ⟨v, hv, least⟩ := W.exists_min_image (fun z => (outN D W z).card) ⟨w, hw⟩
  obtain ⟨z, hz, degree, large⟩ := minimum_seven_nearby free hv least rfl ((least w hw).trans small)
  refine ⟨z, (insert_subset hv outN_subset) hz, fun x hx => degree ▸ least x hx, ?_⟩
  omega

/-- The singleton inequality holds throughout orders one to twenty-four. -/
theorem order_twenty_four_ball (free : QFree D W 3) (live : W.Nonempty) (small : W.card ≤ 24) :
    ∃ v ∈ W, (∀ x ∈ W, (outN D W v).card ≤ (outN D W x).card) ∧
      3 * (outN D W v).card - 2 ≤ (positiveBall D W v 3).card := by
  obtain ⟨w, hw, few⟩ := low_induced_row free live (by omega)
  exact exists_seven_ball free ⟨w, hw, by omega⟩

/-- info: 'LeanCH.BR.DegreeSevenShell.five_second_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_second_successor
/-- info: 'LeanCH.BR.DegreeSevenShell.minimum_seven_nearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimum_seven_nearby
/-- info: 'LeanCH.BR.DegreeSevenShell.exists_seven_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_seven_ball
/-- info: 'LeanCH.BR.DegreeSevenShell.mem_positiveBall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_positiveBall_iff
/-- info: 'LeanCH.BR.DegreeSevenShell.order_twenty_four_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_twenty_four_ball

end LeanCH.BR.DegreeSevenShell
