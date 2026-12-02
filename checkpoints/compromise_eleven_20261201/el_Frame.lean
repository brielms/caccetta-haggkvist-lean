import LeanCH.CompromiseTenLocal
import LeanCH.CompromiseFrameGrowth

/-!
# Generic frame lemmas (compromise lane, degree eleven, 1 Dec 2026)

Root `y`, rows `A = N⁺(y)`, columns `Z = N⁺⁺(y)`.  Everything here is stated for a free degree `d`
and an arbitrary frame size; only out-regularity on the rows and the compromise failure
`|N⁺⁺(a)| + in(a) ≤ 2d - 1` at the rows are used.

* `row_heads`, `frame_disjoint`, `row_split` — the frame.
* `capture` — a row `a` pointing to a column `c` has
  `in(a) + |N⁺⁺(a) ∩ (A ∪ Z)| ≤ d - 1 + |N⁺(c) ∩ A| + |N⁺(c) ∩ Z|`.
* `row_inequality` — with a head `b ∈ A` of `a` having at most `k` heads among the `A`-heads of
  `a`, and a column head `c` of `a` having at most `j` heads among the `Z`-heads of `a`:
  `in(a) + |N⁺(b) ∩ A| ≤ d - 1 + k + j + |N⁺(c) ∩ A|`.
-/

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

theorem frame_disjoint (y : V) : Disjoint (outN adj y) (second adj y) := by
  apply disjoint_left.mpr
  intro a ha hz
  exact ((mem_second adj y a).mp hz).2.1 ((mem_outN adj y a).mp ha)

theorem row_heads (noDigon : ∀ u v, adj u v → ¬ adj v u) (y a : V) (ha : a ∈ outN adj y) :
    outN adj a ⊆ outN adj y ∪ second adj y :=
  heads_two_steps adj noDigon ha

theorem row_split (noDigon : ∀ u v, adj u v → ¬ adj v u) (y a : V) (ha : a ∈ outN adj y) :
    (outN adj a ∩ outN adj y).card + (outN adj a ∩ second adj y).card = (outN adj a).card := by
  have union : (outN adj a ∩ outN adj y) ∪ (outN adj a ∩ second adj y) = outN adj a := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr (row_heads adj noDigon y a ha)]
  have count := card_union_of_disjoint ((frame_disjoint adj y).mono
    (inter_subset_right : outN adj a ∩ outN adj y ⊆ outN adj y)
    (inter_subset_right : outN adj a ∩ second adj y ⊆ second adj y))
  rw [union] at count
  omega

/-- Head capture: the heads of `c` outside the frame are second neighbours of the row `a`. -/
theorem capture (noDigon : ∀ u v, adj u v → ¬ adj v u) (d : ℕ)
    (regular : ∀ v, (outN adj v).card = d)
    (bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 2 * d - 1)
    (y a : V) (ha : a ∈ outN adj y) (c : V) (edge : adj a c) :
    (inN adj a).card + (second adj a ∩ (outN adj y ∪ second adj y)).card ≤
      d - 1 + (outN adj c ∩ outN adj y).card + (outN adj c ∩ second adj y).card := by
  let F := outN adj y ∪ second adj y
  let O := outN adj c \ F
  have sub : O ⊆ second adj a := by
    intro x hx
    have notIn := (mem_sdiff.mp hx).2
    refine (mem_second adj a x).mpr ⟨?_, ?_, c, edge, (mem_outN adj c x).mp (mem_sdiff.mp hx).1⟩
    · intro equal
      subst x
      exact notIn (mem_union_left _ ha)
    · intro incoming
      exact notIn (row_heads adj noDigon y a ha ((mem_outN adj a x).mpr incoming))
  have disj : Disjoint (second adj a ∩ F) O :=
    disjoint_left.mpr (fun _ hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).2)
  have bound := card_le_card (union_subset (inter_subset_left : second adj a ∩ F ⊆ second adj a) sub)
  rw [card_union_of_disjoint disj] at bound
  have split := card_sdiff_add_card_inter (outN adj c) F
  have inter : outN adj c ∩ F = (outN adj c ∩ outN adj y) ∪ (outN adj c ∩ second adj y) :=
    inter_union_distrib_left _ _ _
  have dsj := card_union_of_disjoint ((frame_disjoint adj y).mono
    (inter_subset_right : outN adj c ∩ outN adj y ⊆ outN adj y)
    (inter_subset_right : outN adj c ∩ second adj y ⊆ second adj y))
  rw [inter, dsj, regular c] at split
  have b := bad a
  change O.card + _ = d at split
  change (second adj a ∩ F).card + O.card ≤ (second adj a).card at bound
  change (inN adj a).card + (second adj a ∩ F).card ≤ _
  omega

/-- **Row inequality.**  `b` is a head of `a` in `A` with at most `k` heads among the `A`-heads of
`a`; `c` is a column head of `a` with at most `j` heads among the `Z`-heads of `a`.  Then
`in(a) + |N⁺(b) ∩ A| ≤ d - 1 + k + j + |N⁺(c) ∩ A|`. -/
theorem row_inequality (noDigon : ∀ u v, adj u v → ¬ adj v u) (d : ℕ)
    (regular : ∀ v, (outN adj v).card = d)
    (bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 2 * d - 1)
    (y a : V) (ha : a ∈ outN adj y)
    (b : V) (hb : b ∈ outN adj a ∩ outN adj y) (k : ℕ)
    (hk : (outN adj b ∩ (outN adj a ∩ outN adj y)).card ≤ k)
    (c : V) (hc : c ∈ outN adj a ∩ second adj y) (j : ℕ)
    (hj : (outN adj c ∩ (outN adj a ∩ second adj y)).card ≤ j) :
    (inN adj a).card + (outN adj b ∩ outN adj y).card ≤
      d - 1 + k + j + (outN adj c ∩ outN adj y).card := by
  let A := outN adj y
  let Z := second adj y
  let W := outN adj a ∩ A
  let S := outN adj a ∩ Z
  let M := Z \ outN adj a
  have ab : adj a b := (mem_outN adj a b).mp (mem_inter.mp hb).1
  have bA : b ∈ A := (mem_inter.mp hb).2
  have ac : adj a c := (mem_outN adj a c).mp (mem_inter.mp hc).1
  have cZ : c ∈ Z := (mem_inter.mp hc).2
  -- second neighbours of `a` in `A` through `b`, and in `M` through `c`
  let P := (outN adj b ∩ A) \ W
  let Q := outN adj c ∩ M
  have pSub : P ⊆ second adj a ∩ (A ∪ Z) := by
    intro x hx
    have xb := (mem_inter.mp (mem_sdiff.mp hx).1)
    have notW := (mem_sdiff.mp hx).2
    refine mem_inter.mpr ⟨(mem_second adj a x).mpr ⟨?_, ?_, b, ab, (mem_outN adj b x).mp xb.1⟩,
      mem_union_left _ xb.2⟩
    · intro equal
      subst x
      exact noDigon a b ab ((mem_outN adj b a).mp xb.1)
    · intro edge
      exact notW (mem_inter.mpr ⟨(mem_outN adj a x).mpr edge, xb.2⟩)
  have qSub : Q ⊆ second adj a ∩ (A ∪ Z) := by
    intro x hx
    have xc := (mem_inter.mp hx).1
    have xM := (mem_inter.mp hx).2
    refine mem_inter.mpr ⟨(mem_second adj a x).mpr ⟨?_, ?_, c, ac, (mem_outN adj c x).mp xc⟩,
      mem_union_right _ (mem_sdiff.mp xM).1⟩
    · intro equal
      subst x
      exact disjoint_left.mp (frame_disjoint adj y) ha (mem_sdiff.mp xM).1
    · intro edge
      exact (mem_sdiff.mp xM).2 ((mem_outN adj a x).mpr edge)
  have pq : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact disjoint_left.mp (frame_disjoint adj y) (mem_inter.mp (mem_sdiff.mp hx).1).2
      (mem_sdiff.mp (mem_inter.mp hx').2).1
  have inside := card_le_card (union_subset pSub qSub)
  rw [card_union_of_disjoint pq] at inside
  have cap := capture adj noDigon d regular bad y a ha c ac
  -- |P| ≥ |N⁺(b) ∩ A| - k
  have pBound : (outN adj b ∩ A).card ≤ P.card + k := by
    have split := card_sdiff_add_card_inter (outN adj b ∩ A) W
    have eq : (outN adj b ∩ A) ∩ W = outN adj b ∩ W := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_inter.mp h.2).2⟩, h.2⟩⟩
    rw [eq] at split
    change P.card + _ = _ at split
    change (outN adj b ∩ W).card ≤ k at hk
    omega
  -- |N⁺(c) ∩ Z| ≤ j + |Q|
  have zBound : (outN adj c ∩ Z).card ≤ j + Q.card := by
    have sub : outN adj c ∩ Z ⊆ (outN adj c ∩ S) ∪ Q := by
      intro x hx
      by_cases edge : adj a x
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,
          mem_inter.mpr ⟨(mem_outN adj a x).mpr edge, (mem_inter.mp hx).2⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,
          mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h => edge ((mem_outN adj a x).mp h)⟩⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le (outN adj c ∩ S) Q
    change (outN adj c ∩ S).card ≤ j at hj
    omega
  change (inN adj a).card + (second adj a ∩ (A ∪ Z)).card ≤
    d - 1 + (outN adj c ∩ A).card + (outN adj c ∩ Z).card at cap
  change (inN adj a).card + (outN adj b ∩ A).card ≤ d - 1 + k + j + (outN adj c ∩ A).card
  omega

end CH.CompromiseEleven

#print axioms CH.CompromiseEleven.capture
#print axioms CH.CompromiseEleven.row_inequality
