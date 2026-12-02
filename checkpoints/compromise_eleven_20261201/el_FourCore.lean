import LeanCH.CompromiseTenLocal

/-!
# The 4-core lemma in the abstract setting (compromise lane, degree eleven, 1 Dec 2026)

Port of `checkpoints/squeeze_20261201/sq_FourCore.lean` (`four_core`) from `CH.Digraph` on
`range n` to an arbitrary relation `adj` on a finite type, generic in `t`, with the two boundary
facts it uses as hypotheses:

* `rigid`: in a set of `3t + 1` labels where every member has `≥ t` heads, every member has
  exactly `t` heads (boundary regularity, BR(3, t));
* `noDense`: no set of `3t + 2` labels has every member with `≥ t + 1` heads (CH at `t + 1`).

Conclusion: a set `X` of `3t + 2` labels where every member has `≥ t` heads in `X` has at least four
members with exactly `t` heads in `X`.

`four_core_three` instantiates `t = 3` from `SmallOut` (sets of size ≤ 10) and CH at degree four.
-/

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Members of `X` with exactly `t` heads in `X`. -/
abbrev lowSet (X : Finset V) (t : ℕ) : Finset V := X.filter (fun x => (outN adj x ∩ X).card = t)

/-- A member of `L` with no parent in `L` forces `|L| ≥ t + 3`. -/
theorem no_parent_large (loopless : ∀ v, ¬ adj v v)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (t : ℕ) (ht : 2 ≤ t)
    (rigid : ∀ S : Finset V, S.card = 3 * t + 1 → (∀ a ∈ S, t ≤ (outN adj a ∩ S).card) →
      ∀ a ∈ S, (outN adj a ∩ S).card = t)
    (X : Finset V) (hcard : X.card = 3 * t + 2) (keep : ∀ x ∈ X, t ≤ (outN adj x ∩ X).card)
    (x : V) (hx : x ∈ lowSet adj X t) (hnp : ∀ y ∈ lowSet adj X t, ¬ adj y x) :
    t + 3 ≤ (lowSet adj X t).card := by
  classical
  set L := lowSet adj X t with hL
  have hxX : x ∈ X := (mem_filter.mp hx).1
  have hxt : (outN adj x ∩ X).card = t := (mem_filter.mp hx).2
  have memL (v : V) : v ∈ L ↔ v ∈ X ∧ (outN adj v ∩ X).card = t := mem_filter
  let X' := X.erase x
  have herase (v : V) : outN adj v ∩ X' = (outN adj v ∩ X).erase x := by
    ext w; simp [X', and_left_comm]
  have keep' (v : V) (hv : v ∈ X') : t ≤ (outN adj v ∩ X').card := by
    have hvX := (mem_erase.mp hv).2
    rw [herase]
    by_cases hvx : adj v x
    · have hvL : v ∉ L := fun h => hnp v h hvx
      have hne : (outN adj v ∩ X).card ≠ t := fun h => hvL ((memL v).mpr ⟨hvX, h⟩)
      have hk := keep v hvX
      have hmem : x ∈ outN adj v ∩ X := mem_inter.mpr ⟨(mem_outN adj v x).mpr hvx, hxX⟩
      rw [card_erase_of_mem hmem]
      omega
    · have hnm : x ∉ outN adj v ∩ X := fun h => hvx ((mem_outN adj v x).mp (mem_inter.mp h).1)
      rw [erase_eq_of_notMem hnm]
      exact keep v hvX
  have hcard' : X'.card = 3 * t + 1 := by rw [card_erase_of_mem hxX, hcard]; omega
  have reg := rigid X' hcard' keep'
  -- every member of `X` outside `L`, other than `x`, heads `x`
  have outside (v : V) (hvX : v ∈ X) (hvL : v ∉ L) (hvx : v ≠ x) : adj v x := by
    by_contra hno
    have h1 := reg v (mem_erase.mpr ⟨hvx, hvX⟩)
    rw [herase] at h1
    have hnm : x ∉ outN adj v ∩ X := fun h => hno ((mem_outN adj v x).mp (mem_inter.mp h).1)
    rw [erase_eq_of_notMem hnm] at h1
    exact hvL ((memL v).mpr ⟨hvX, h1⟩)
  -- heads of `x` lie in `L`
  have hzL (z : V) (hz : z ∈ outN adj x ∩ X) : z ∈ L := by
    have hxz := (mem_outN adj x z).mp (mem_inter.mp hz).1
    have hzX := (mem_inter.mp hz).2
    by_contra hzL
    have hzx : z ≠ x := by rintro rfl; exact loopless z hxz
    exact noDigon x z hxz (outside z hzX hzL hzx)
  -- heads of a head of `x` lie in `L ∖ {x, z}`
  have hoh (z : V) (hz : z ∈ outN adj x ∩ X) : outN adj z ∩ X ⊆ (L.erase x).erase z := by
    intro w hw
    have hxz := (mem_outN adj x z).mp (mem_inter.mp hz).1
    have hzw := (mem_outN adj z w).mp (mem_inter.mp hw).1
    have hwX := (mem_inter.mp hw).2
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, ?_⟩⟩
    · rintro rfl; exact loopless w hzw
    · rintro rfl; exact noDigon w z hxz hzw
    · by_contra hwL
      have hwx : w ≠ x := by
        intro h
        rw [h] at hzw
        exact noDigon x z hxz hzw
      exact noTri x z w hxz hzw (outside w hwX hwL hwx)
  have h2 : 1 < (outN adj x ∩ X).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  have haL := hzL a ha
  have hbL := hzL b hb
  have hax : a ≠ x := by rintro rfl; exact loopless a ((mem_outN adj a a).mp (mem_inter.mp ha).1)
  have hbx : b ≠ x := by rintro rfl; exact loopless b ((mem_outN adj b b).mp (mem_inter.mp hb).1)
  have hcardE (z : V) (hzL' : z ∈ L) (hzx : z ≠ x) : ((L.erase x).erase z).card + 2 = L.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hzx, hzL'⟩), card_erase_of_mem hx]
    have two : 2 ≤ L.card := by
      have sub : ({x, z} : Finset V) ⊆ L := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hx
        · rw [mem_singleton.mp hw]; exact hzL'
      have := card_le_card sub
      rw [card_pair (Ne.symm hzx)] at this
      exact this
    omega
  have hat : (outN adj a ∩ X).card = t := ((memL a).mp haL).2
  have hbt : (outN adj b ∩ X).card = t := ((memL b).mp hbL).2
  have la := card_le_card (hoh a ha)
  have ea := hcardE a haL hax
  by_contra hsmall
  have hLc : L.card = t + 2 := by omega
  have eqa : outN adj a ∩ X = (L.erase x).erase a :=
    eq_of_subset_of_card_le (hoh a ha) (by omega)
  have eqb : outN adj b ∩ X = (L.erase x).erase b :=
    eq_of_subset_of_card_le (hoh b hb) (by have := hcardE b hbL hbx; omega)
  have hab' : b ∈ outN adj a ∩ X := by
    rw [eqa]; exact mem_erase.mpr ⟨Ne.symm hab, mem_erase.mpr ⟨hbx, hbL⟩⟩
  have hba' : a ∈ outN adj b ∩ X := by
    rw [eqb]; exact mem_erase.mpr ⟨hab, mem_erase.mpr ⟨hax, haL⟩⟩
  exact noDigon a b ((mem_outN adj a b).mp (mem_inter.mp hab').1)
    ((mem_outN adj b a).mp (mem_inter.mp hba').1)

/-- **4-core lemma** (abstract, generic in `t`): at least four members with exactly `t` heads. -/
theorem four_core (loopless : ∀ v, ¬ adj v v)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (t : ℕ) (ht : 2 ≤ t)
    (rigid : ∀ S : Finset V, S.card = 3 * t + 1 → (∀ a ∈ S, t ≤ (outN adj a ∩ S).card) →
      ∀ a ∈ S, (outN adj a ∩ S).card = t)
    (noDense : ∀ S : Finset V, S.card = 3 * t + 2 → ¬ ∀ a ∈ S, t + 1 ≤ (outN adj a ∩ S).card)
    (X : Finset V) (hcard : X.card = 3 * t + 2) (keep : ∀ x ∈ X, t ≤ (outN adj x ∩ X).card) :
    4 ≤ (lowSet adj X t).card := by
  classical
  set L := lowSet adj X t with hL
  have memL (v : V) : v ∈ L ↔ v ∈ X ∧ (outN adj v ∩ X).card = t := mem_filter
  have hne : L.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply noDense X hcard
    intro a ha
    have hk := keep a ha
    have hne : (outN adj a ∩ X).card ≠ t := by
      intro h
      have : a ∈ L := (memL a).mpr ⟨ha, h⟩
      rw [hemp] at this
      exact notMem_empty a this
    omega
  by_cases hall : ∀ x ∈ L, ∃ y ∈ L, adj y x
  · obtain ⟨x0, h0⟩ := hne
    obtain ⟨x1, h1, a10⟩ := hall x0 h0
    obtain ⟨x2, h2, a21⟩ := hall x1 h1
    obtain ⟨x3, h3, a32⟩ := hall x2 h2
    have d01 : x0 ≠ x1 := by rintro rfl; exact loopless x0 a10
    have d12 : x1 ≠ x2 := by rintro rfl; exact loopless x1 a21
    have d23 : x2 ≠ x3 := by rintro rfl; exact loopless x2 a32
    have d02 : x0 ≠ x2 := by rintro rfl; exact noDigon x1 x0 a10 a21
    have d13 : x1 ≠ x3 := by rintro rfl; exact noDigon x2 x1 a21 a32
    have d03 : x0 ≠ x3 := by rintro rfl; exact noTri x0 x2 x1 a32 a21 a10
    have sub : ({x0, x1, x2, x3} : Finset V) ⊆ L := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have c4 : ({x0, x1, x2, x3} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [d01, d02, d03]),
        card_insert_of_notMem (by simp [d12, d13]), card_pair d23]
    have := card_le_card sub
    omega
  · push Not at hall
    obtain ⟨x, hx, hnp⟩ := hall
    have h := no_parent_large adj loopless noDigon noTri t ht rigid X hcard keep x hx hnp
    rw [← hL] at h
    omega

/-- The 4-core at `t = 3`: eleven labels, each with at least three heads among them. -/
theorem four_core_three (loopless : ∀ v, ¬ adj v v)
    (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (noTri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (small : CH.CompromiseTenLocal.SmallOut adj)
    (chFour : ∀ S : Finset V, S.Nonempty → (∀ a ∈ S, 4 ≤ (outN adj a ∩ S).card) → 12 < S.card)
    (X : Finset V) (hcard : X.card = 11) (keep : ∀ x ∈ X, 3 ≤ (outN adj x ∩ X).card) :
    4 ≤ (lowSet adj X 3).card := by
  apply four_core adj loopless noDigon noTri 3 (by omega)
  · intro S hS hmin a ha
    exact (CH.CompromiseTenLocal.rigid_small adj loopless noDigon noTri small S 3 (by omega)
      (by omega) hS hmin a ha).1
  · intro S hS hmin
    have hn : S.Nonempty := card_pos.mp (by omega)
    have := chFour S hn hmin
    omega
  · exact hcard
  · exact keep

end CH.CompromiseEleven

#print axioms CH.CompromiseEleven.no_parent_large
#print axioms CH.CompromiseEleven.four_core
#print axioms CH.CompromiseEleven.four_core_three
