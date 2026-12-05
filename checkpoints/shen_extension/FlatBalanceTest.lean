import checkpoints.shen_extension.FlatParentColumns

/-!
# The balance test on the erased carrier

`U` is a balanced one-short carrier at cutoff three: a triangle-free digraph on at most `3t`
labels, in-degree equal to out-degree everywhere, every out-degree at least `t` except the
marked label `x`. Erase `x`. By the weighted second-neighbourhood theorem
(`ShenSeymour.weighted_tie`) every weight `g` on the labels has a witness, and the only possible
witnesses are tight parents of `x` whose second neighbourhood in `U.erase x` is the whole second
layer.

* `parent_balance_test`: for every `g` there is such a tight parent `p` with
  `g (N⁺ p \ x) ≤ g (N⁺⁺ p)`.
* `parent_at_most_half`, `parent_at_least_half`: for every set `A` of heads of `x` some tight
  parent points to at most half of `A`, and some tight parent to at least half of `A`.

These are the tests behind the exact half balance: by linear duality there is a distribution on
the tight parents under which every head of `x` receives mass exactly one half.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- **Balance test.** Every weight on the labels is balanced by a tight parent of the marked
label: its first neighbourhood after the erasure weighs at most its second. -/
theorem parent_balance_test {D U q t x} (carrier : OneShortCarrier D U q t x)
    (cut : 3 ≤ q) (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card)
    (room : U.card ≤ 3*t) (g : ℕ → ℕ) :
    ∃ p ∈ inN D U x, (outN D U p).card = t ∧
      (second D (U.erase x) p).card = (outN D (U.erase x) p).card ∧
      second D (U.erase x) p = ball D U p 2 \ ball D U p 1 ∧
      ∑ i ∈ outN D (U.erase x) p, g i ≤ ∑ i ∈ second D (U.erase x) p, g i := by
  classical
  let W := U.erase x
  let layer (v : ℕ) := ball D U v 2 \ ball D U v 1
  have inside (v : ℕ) (vm : v ∈ W) : second D W v ⊆ layer v := by
    intro z hz
    obtain ⟨zm, ne, off, j, jm, vj, jz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨ball_step (ball_of_adj (mem_of_mem_erase jm) vj)
      (mem_of_mem_erase zm) jz, ?_⟩
    intro early
    exact ((mem_ball_one (mem_of_mem_erase vm)).mp early).elim ne (fun e => off (mem_outN.mp e).2)
  have account (v : ℕ) (vm : v ∈ W) :
      (layer v).card + 2*(outN D U v).card + 1 ≤ U.card := by
    have vu := mem_of_mem_erase vm
    have sizes := card_sdiff_add_card_eq_card (ball_mono_radius (D := D) (W := U)
      (u := v) (by decide : 1 ≤ 2))
    have cap := ReachLedger.parent_cap (i := 2) carrier.free (by omega) vu
    rw [ReachLedger.ball_one carrier.free (by omega) vu] at sizes
    rw [balanced v vu] at cap
    dsimp only [layer]
    omega
  have loss (v : ℕ) : (outN D U v).card ≤ (outN D W v).card + 1 := by
    dsimp only [W]
    rw [outN_erase]
    by_cases hit : x ∈ outN D U v
    · exact (card_erase_add_one hit).symm.le
    · rw [erase_eq_of_notMem hit]
      omega
  have bounded (v : ℕ) (vm : v ∈ W) : (second D W v).card ≤ (outN D W v).card := by
    have d := carrier.other v (mem_of_mem_erase vm) (mem_erase.mp vm).1
    have lim := account v vm
    have sub := card_le_card (inside v vm)
    have lost := loss v
    omega
  have row (v : ℕ) (vm : v ∈ W) (tie : (second D W v).card = (outN D W v).card) :
      v ∈ inN D U x ∧ (outN D U v).card = t ∧ second D W v = layer v := by
    have d := carrier.other v (mem_of_mem_erase vm) (mem_erase.mp vm).1
    have lim := account v vm
    have sub := card_le_card (inside v vm)
    have lost := loss v
    have hit : x ∈ outN D U v := by
      by_contra off
      have same : outN D W v = outN D U v := by
        dsimp only [W]
        rw [outN_erase, erase_eq_of_notMem off]
      rw [same] at tie
      omega
    exact ⟨mem_inN.mpr ⟨mem_of_mem_erase vm, (mem_outN.mp hit).2⟩,
      by omega, eq_of_subset_of_card_le (inside v vm) (by omega)⟩
  obtain ⟨y, ym⟩ := carrier.remaining
  have live : W.Nonempty := ⟨y, mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp ym).2 (mem_singleton.mpr eq), (mem_sdiff.mp ym).1⟩⟩
  obtain ⟨p, pm, tie, test⟩ :=
    weighted_tie (carrier.free.mono_set (erase_subset x U)) (by omega) live bounded g
  obtain ⟨parent, deg, same⟩ := row p pm tie
  exact ⟨p, parent, deg, tie, same, test⟩

/-- A head of the marked label is at distance one or two from every parent after the erasure,
when the parent's second neighbourhood is its whole second layer. -/
theorem head_covered {D U q t x p h} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (parent : p ∈ inN D U x) (hm : h ∈ outN D U x)
    (same : second D (U.erase x) p = ball D U p 2 \ ball D U p 1) :
    h ∈ outN D (U.erase x) p ∨ h ∈ second D (U.erase x) p := by
  have hx := carrier.marked
  have pu := (mem_inN.mp parent).1
  have hw : h ∈ U.erase x := mem_erase.mpr ⟨fun eq =>
    loopfree carrier.free (by omega) hx (eq ▸ (mem_outN.mp hm).2), outN_subset hm⟩
  by_cases hit : D p h = true
  · exact Or.inl (mem_outN.mpr ⟨hw, hit⟩)
  right
  rw [same]
  refine mem_sdiff.mpr ⟨ball_step (ball_of_adj hx (mem_inN.mp parent).2)
    (outN_subset hm) (mem_outN.mp hm).2, ?_⟩
  intro short
  rcases (mem_ball_one pu).mp short with eq | edge
  · exact digonfree carrier.free (by omega) hx (outN_subset hm) (mem_outN.mp hm).2
      (eq.symm ▸ (mem_inN.mp parent).2)
  · exact hit (mem_outN.mp edge).2

/-- **At most half.** Every set of heads of the marked label has a tight parent pointing to at
most half of it. -/
theorem parent_at_most_half {D U q t x} (carrier : OneShortCarrier D U q t x)
    (cut : 3 ≤ q) (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card)
    (room : U.card ≤ 3*t) {A : Finset ℕ} (sub : A ⊆ outN D U x) :
    ∃ p ∈ inN D U x, (outN D U p).card = t ∧
      2 * (A.filter (fun h => D p h = true)).card ≤ A.card := by
  classical
  obtain ⟨p, parent, deg, _, same, test⟩ :=
    parent_balance_test carrier cut balanced room (fun i => if i ∈ A then 1 else 0)
  refine ⟨p, parent, deg, ?_⟩
  have count (B : Finset ℕ) : ∑ i ∈ B, (if i ∈ A then 1 else 0 : ℕ) = (A ∩ B).card := by
    rw [← sum_filter, card_eq_sum_ones]
    congr 1
    ext i
    simp [and_comm]
  rw [count, count] at test
  have left : A.filter (fun h => D p h = true) ⊆ A ∩ outN D (U.erase x) p := by
    intro h hh
    obtain ⟨ha, arc⟩ := mem_filter.mp hh
    rcases head_covered carrier cut parent (sub ha) same with o | s
    · exact mem_inter.mpr ⟨ha, o⟩
    · exact ((mem_filter.mp s).2.2.1 arc).elim
  have split : A ⊆ A.filter (fun h => D p h = true) ∪ (A ∩ second D (U.erase x) p) := by
    intro h ha
    by_cases arc : D p h = true
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, arc⟩)
    · rcases head_covered carrier cut parent (sub ha) same with o | s
      · exact (arc (mem_outN.mp o).2).elim
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, s⟩)
  have a := card_le_card left
  have dis : Disjoint (A ∩ outN D (U.erase x) p) (A ∩ second D (U.erase x) p) :=
    disjoint_left.mpr (fun h ho hs => (mem_filter.mp (mem_inter.mp hs).2).2.2.1
      (mem_outN.mp (mem_inter.mp ho).2).2)
  have tot := card_le_card (union_subset inter_subset_left inter_subset_left :
    (A ∩ outN D (U.erase x) p) ∪ (A ∩ second D (U.erase x) p) ⊆ A)
  rw [card_union_of_disjoint dis] at tot
  omega

/-- **At least half.** Every set of heads of the marked label has a tight parent pointing to at
least half of it. -/
theorem parent_at_least_half {D U q t x} (carrier : OneShortCarrier D U q t x)
    (cut : 3 ≤ q) (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card)
    (room : U.card ≤ 3*t) {A : Finset ℕ} (sub : A ⊆ outN D U x) :
    ∃ p ∈ inN D U x, (outN D U p).card = t ∧
      A.card ≤ 2 * (A.filter (fun h => D p h = true)).card := by
  classical
  obtain ⟨p, parent, deg, tie, same, test⟩ :=
    parent_balance_test carrier cut balanced room (fun i => if i ∈ A then 0 else 1)
  refine ⟨p, parent, deg, ?_⟩
  have count (B : Finset ℕ) : (∑ i ∈ B, (if i ∈ A then 0 else 1 : ℕ)) + (A ∩ B).card = B.card := by
    have one : (A ∩ B).card = ∑ i ∈ B, (if i ∈ A then 1 else 0 : ℕ) := by
      rw [← sum_filter, card_eq_sum_ones]
      congr 1
      ext i
      simp [and_comm]
    rw [one, ← sum_add_distrib, card_eq_sum_ones]
    exact sum_congr rfl (fun i _ => by by_cases h : i ∈ A <;> simp [h])
  have a := count (outN D (U.erase x) p)
  have b := count (second D (U.erase x) p)
  have right : A ∩ outN D (U.erase x) p ⊆ A.filter (fun h => D p h = true) := fun h hh =>
    mem_filter.mpr ⟨(mem_inter.mp hh).1, (mem_outN.mp (mem_inter.mp hh).2).2⟩
  have c := card_le_card right
  have split : A ⊆ A.filter (fun h => D p h = true) ∪ (A ∩ second D (U.erase x) p) := by
    intro h ha
    by_cases arc : D p h = true
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, arc⟩)
    · rcases head_covered carrier cut parent (sub ha) same with o | s
      · exact (arc (mem_outN.mp o).2).elim
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, s⟩)
  have d := (card_le_card split).trans (card_union_le _ _)
  omega


/-- **One out-short vertex, two-sided degrees.** There is no triangle-free digraph on at most
`3t` labels in which every in-degree is at least `t` and every out-degree is at least `t` except
that one label `x` has out-degree at least `t - 1`. In the reversed digraph `x` is the only label
whose second neighbourhood can be as large as its first, with no room, and the weight that
counts the in-neighbours of `x` twice leaves no witness (`ShenSeymour.weighted_tie`). -/
theorem no_out_short {D U q t x} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (pos : 1 ≤ t) (xm : x ∈ U) (ins : ∀ v ∈ U, t ≤ (inN D U v).card)
    (outs : ∀ v ∈ U, v ≠ x → t ≤ (outN D U v).card)
    (short : t ≤ (outN D U x).card + 1) : False := by
  classical
  let E : CH.Digraph := fun i j => D j i
  have rev : QFree E U q := free.reverse
  have inside (v : ℕ) (vm : v ∈ U) : second E U v ⊆ ball E U v 2 \ ball E U v 1 := by
    intro z hz
    obtain ⟨zm, ne, off, j, jm, vj, jz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨ball_step (ball_of_adj jm vj) zm jz, ?_⟩
    intro early
    exact ((mem_ball_one vm).mp early).elim ne (fun e => off (mem_outN.mp e).2)
  have account (v : ℕ) (vm : v ∈ U) :
      (second E U v).card + (outN E U v).card + 1 + (inN E U v).card ≤ U.card := by
    have sizes := card_sdiff_add_card_eq_card (ball_mono_radius (D := E) (W := U)
      (u := v) (by decide : 1 ≤ 2))
    have cap := ReachLedger.parent_cap (i := 2) rev (by omega) vm
    rw [ReachLedger.ball_one rev (by omega) vm] at sizes
    have sub := card_le_card (inside v vm)
    omega
  have bounded (v : ℕ) (vm : v ∈ U) : (second E U v).card ≤ (outN E U v).card := by
    have acc := account v vm
    have a : t ≤ (outN E U v).card := ins v vm
    by_cases same : v = x
    · have b : t ≤ (inN E U v).card + 1 := by rw [same]; exact short
      omega
    · have b : t ≤ (inN E U v).card := outs v vm same
      omega
  obtain ⟨v, vm, tie, test⟩ := weighted_tie rev (by omega) ⟨x, xm⟩ bounded
    (fun i => if i ∈ outN E U x then 1 else 0)
  have vx : v = x := by
    by_contra ne
    have acc := account v vm
    have a : t ≤ (outN E U v).card := ins v vm
    have b : t ≤ (inN E U v).card := outs v vm ne
    omega
  rw [vx] at test
  have left : ∑ i ∈ outN E U x, (if i ∈ outN E U x then 1 else 0 : ℕ) = (outN E U x).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl (fun i hi => by simp [hi])
  have right : ∑ i ∈ second E U x, (if i ∈ outN E U x then 1 else 0 : ℕ) = 0 := by
    apply sum_eq_zero
    intro i hi
    have off := (mem_filter.mp hi).2.2.1
    rw [ite_eq_right (fun h => off (mem_outN.mp h).2)]
  have a : t ≤ (outN E U x).card := ins x xm
  rw [left, right] at test
  omega

#print axioms parent_balance_test
#print axioms parent_at_most_half
#print axioms parent_at_least_half
#print axioms no_out_short

end LeanCH.BR.FragmentScoreEquality
