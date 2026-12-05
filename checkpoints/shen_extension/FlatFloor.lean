import checkpoints.shen_extension.FlatAllDefective

/-!
# The flat one-short object needs `t² ≥ 9t + 8`

Balanced one-short carrier at cutoff three on at most `3t` labels, the marked label `x` with
`t - 1` heads (hence `t - 1` parents). A label not adjacent to `x` is outside.

* `sink_of_three`: at most three labels of a triangle-free digraph contain a label with no head
  among them.
* `outside_four`: **every** outside label is pointed to by at least four parents of `x` and
  points to at least four heads of `x`. If it pointed to no head, `backward_parents` and
  `outside_from_parent` leave it no in-neighbour among heads or parents, and its two
  neighbourhoods, the heads of `x` and the two labels `e`, `x` would need `3t + 1` labels. With one
  such arc the counts of `FlatDefective` give three of each kind, and three of one kind would
  make the three heads a directed triangle.
* `arcs_inside`: a set `S` of labels carries at most `|S|(|S| - 1)/2` arcs.
* `flat_floor`: `9t + 8 ≤ t²`. The heads of `x` have out-degree at least `t` into the heads and
  the outside class; inside the heads there are at most `(t - 1)(t - 2)/2` arcs, and every outside
  label is the head of at most `t - 5` of them.

So the object does not exist for `t ≤ 9`.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- At most three labels of a triangle-free digraph contain a sink of the set. -/
theorem sink_of_three {D U q} {S : Finset ℕ} (free : QFree D U q) (cut : 3 ≤ q) (sub : S ⊆ U)
    (small : S.card ≤ 3) (live : S.Nonempty) : ∃ v ∈ S, ∀ z ∈ S, D v z ≠ true := by
  classical
  by_contra none
  push Not at none
  obtain ⟨a, am⟩ := live
  obtain ⟨b, bm, ab⟩ := none a am
  obtain ⟨c, cm, bc⟩ := none b bm
  obtain ⟨d, dm, cd⟩ := none c cm
  have aU := sub am
  have bU := sub bm
  have cU := sub cm
  have nab : a ≠ b := by
    intro e
    rw [← e] at ab
    exact loopfree free (by omega) aU ab
  have nbc : b ≠ c := by
    intro e
    rw [← e] at bc
    exact loopfree free (by omega) bU bc
  have nac : a ≠ c := by
    intro e
    rw [← e] at bc
    exact digonfree free (by omega) aU bU ab bc
  have ncd : c ≠ d := by
    intro e
    rw [← e] at cd
    exact loopfree free (by omega) cU cd
  have nbd : b ≠ d := by
    intro e
    rw [← e] at cd
    exact digonfree free (by omega) bU cU bc cd
  have three : ({a, b, c} : Finset ℕ) = S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact am
      · rcases mem_insert.mp hz with rfl | hz
        · exact bm
        · rw [mem_singleton.mp hz]
          exact cm
    · rw [card_insert_of_notMem (by simp [nab, nac]), card_insert_of_notMem (by simp [nbc]),
        card_singleton]
      exact small
  have dS : d ∈ ({a, b, c} : Finset ℕ) := by
    rw [three]
    exact dm
  rcases mem_insert.mp dS with da | dS
  · rw [da] at cd
    exact no_triangle free cut aU bU cU ab bc cd
  · rcases mem_insert.mp dS with db | dc
    · exact nbd db.symm
    · exact ncd (mem_singleton.mp dc).symm

/-- **Every outside label has four backward arcs of each kind.** -/
theorem outside_four {D U q t x e} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t)
    (em : e ∈ U) (ex : e ≠ x) (xe : D x e ≠ true) (e_x : D e x ≠ true) :
    4 ≤ (inN D U x ∩ inN D U e).card ∧ 4 ≤ (outN D U x ∩ outN D U e).card := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  have outs := carrier.other
  have ins : ∀ v ∈ U, v ≠ x → t ≤ (inN D U v).card :=
    fun v hv ne => (carrier.other v hv ne).trans_eq (balanced v hv).symm
  have parents : (inN D U x).card + 1 = t := by
    rw [balanced x xm]
    exact heads
  let A := outN D U x ∩ outN D U e
  let G := inN D U x ∩ inN D U e
  have subA : A ⊆ U := inter_subset_left.trans outN_subset
  -- some head is pointed to by `e`
  have liveA : A.Nonempty := by
    by_contra dead
    rw [not_nonempty_iff_eq_empty] at dead
    have deadG : G = ∅ := by
      by_contra liveG
      have c := backward_parents free cut room xm em ex xe e_x heads (outs e em ex) ins
        (nonempty_iff_ne_empty.mpr liveG)
      change G.card + 3 ≤ 2 * A.card at c
      rw [dead, card_empty] at c
      omega
    have noHead : ∀ h ∈ outN D U x, D h e ≠ true := by
      intro h hm he
      obtain ⟨p, pm, pe⟩ := outside_from_parent carrier cut balanced room em ex xe e_x hm he
      have : p ∈ G := mem_inter.mpr ⟨pm, mem_inN.mpr ⟨(mem_inN.mp pm).1, pe⟩⟩
      rw [deadG] at this
      exact notMem_empty _ this
    let T : Finset ℕ := {e, x}
    have cardT : T.card = 2 := by
      dsimp only [T]
      rw [card_insert_of_notMem (by simp [ex]), card_singleton]
    have memT {z} (hz : z ∈ T) : z = e ∨ z = x := by simpa [T] using hz
    have d1 : Disjoint (outN D U e) (inN D U e) := disjoint_left.mpr (fun z zo zi =>
      digonfree free (by omega) em (outN_subset zo) (mem_outN.mp zo).2 (mem_inN.mp zi).2)
    have d2 : Disjoint (outN D U e ∪ inN D U e) (outN D U x) := disjoint_left.mpr (fun z zl zh => by
      rcases mem_union.mp zl with zo | zi
      · have : z ∈ A := mem_inter.mpr ⟨zh, zo⟩
        rw [dead] at this
        exact notMem_empty _ this
      · exact noHead z zh (mem_inN.mp zi).2)
    have d3 : Disjoint (outN D U e ∪ inN D U e ∪ outN D U x) T :=
      disjoint_left.mpr (fun z zl zt => by
        rcases mem_union.mp zl with zl | zh
        · rcases mem_union.mp zl with zo | zi
          · rcases memT zt with rfl | rfl
            · exact loopfree free (by omega) em (mem_outN.mp zo).2
            · exact e_x (mem_outN.mp zo).2
          · rcases memT zt with rfl | rfl
            · exact loopfree free (by omega) em (mem_inN.mp zi).2
            · exact xe (mem_inN.mp zi).2
        · rcases memT zt with rfl | rfl
          · exact xe (mem_outN.mp zh).2
          · exact loopfree free (by omega) xm (mem_outN.mp zh).2)
    have sub : outN D U e ∪ inN D U e ∪ outN D U x ∪ T ⊆ U := by
      intro z hz
      rcases mem_union.mp hz with zl | zt
      · rcases mem_union.mp zl with zl | zh
        · rcases mem_union.mp zl with zo | zi
          · exact outN_subset zo
          · exact (mem_inN.mp zi).1
        · exact outN_subset zh
      · rcases memT zt with rfl | rfl
        · exact em
        · exact xm
    have total := card_le_card sub
    rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1, cardT]
      at total
    have o := outs e em ex
    have i := ins e em ex
    omega
  -- hence at least two parents point to `e`, and then three of each kind
  obtain ⟨h, hA⟩ := liveA
  obtain ⟨hx, he⟩ := mem_inter.mp hA
  have hU := subA hA
  have hne : h ≠ x := fun eq => loopfree free (by omega) xm (eq ▸ (mem_outN.mp hx).2)
  have pair := backward_pair free cut room xm em hU ex (mem_outN.mp hx).2 (mem_outN.mp he).2
    xe e_x (ins e em ex) (outs h hU hne)
  change (inN D U x).card + 3 ≤ t + G.card at pair
  have liveG : G.Nonempty := card_pos.mp (by omega)
  have bh := backward_heads free cut room xm em ex xe e_x parents (ins e em ex) outs ⟨h, hA⟩
  have bp := backward_parents free cut room xm em ex xe e_x heads (outs e em ex) ins liveG
  change A.card + 3 ≤ 2 * G.card at bh
  change G.card + 3 ≤ 2 * A.card at bp
  -- three of each kind is a directed triangle among the heads
  have notThree : ¬ (A.card = 3 ∧ G.card = 3) := by
    rintro ⟨a3, g3⟩
    obtain ⟨v, vA, sink⟩ := sink_of_three free cut subA a3.le ⟨h, hA⟩
    obtain ⟨vx, ve⟩ := mem_inter.mp vA
    have vU := subA vA
    have vne : v ≠ x := fun eq => loopfree free (by omega) xm (eq ▸ (mem_outN.mp vx).2)
    have count := backward_room free cut room xm em vU ex (mem_outN.mp vx).2 (mem_outN.mp ve).2
      xe e_x (ins e em ex) (outs v vU vne)
    change (inN D U x).card + 3 + ((A.erase v) \ outN D U v).card ≤ t + G.card at count
    have same : (A.erase v) \ outN D U v = A.erase v := by
      apply sdiff_eq_self_of_disjoint
      exact disjoint_left.mpr (fun z zA zo => sink z (mem_of_mem_erase zA) (mem_outN.mp zo).2)
    rw [same, card_erase_of_mem vA] at count
    omega
  change 4 ≤ G.card ∧ 4 ≤ A.card
  constructor <;> by_contra low <;> exact notThree (by omega)

/-- A set of labels of an oriented graph carries at most `|S|(|S| - 1)/2` arcs. -/
theorem arcs_inside {D U q} {S : Finset ℕ} (free : QFree D U q) (cut : 3 ≤ q) (sub : S ⊆ U) :
    2 * ∑ v ∈ S, (outN D S v).card + S.card ≤ S.card * S.card := by
  classical
  have swap : ∑ v ∈ S, (outN D S v).card = ∑ v ∈ S, (inN D S v).card := by
    have l : ∀ v, (outN D S v).card = ∑ z ∈ S, if D v z = true then 1 else 0 :=
      fun v => card_filter _ _
    have r : ∀ z, (inN D S z).card = ∑ v ∈ S, if D v z = true then 1 else 0 :=
      fun z => card_filter _ _
    simp only [l, r]
    exact sum_comm
  have each : ∀ v ∈ S, (outN D S v).card + (inN D S v).card + 1 ≤ S.card := by
    intro v vS
    have vU := sub vS
    have d : Disjoint (outN D S v) (inN D S v) := disjoint_left.mpr (fun z zo zi =>
      digonfree free (by omega) vU (sub (outN_subset zo)) (mem_outN.mp zo).2 (mem_inN.mp zi).2)
    have nv : v ∉ outN D S v ∪ inN D S v := by
      intro hv
      rcases mem_union.mp hv with a | b
      · exact loopfree free (by omega) vU (mem_outN.mp a).2
      · exact loopfree free (by omega) vU (mem_inN.mp b).2
    have inS : insert v (outN D S v ∪ inN D S v) ⊆ S := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact vS
      · rcases mem_union.mp hz with a | b
        · exact outN_subset a
        · exact (mem_inN.mp b).1
    have c := card_le_card inS
    rw [card_insert_of_notMem nv, card_union_of_disjoint d] at c
    exact c
  have total := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    ← swap] at total
  omega

/-- **The floor.** The flat one-short object forces `9t + 8 ≤ t²`. -/
theorem flat_floor {D U q t x} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (two : 2 ≤ t) (heads : (outN D U x).card + 1 = t) : 9*t + 8 ≤ t*t := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  have parents : (inN D U x).card + 1 = t := by
    rw [balanced x xm]
    exact heads
  let Hs := outN D U x
  let Ps := inN D U x
  let Es := U.filter (fun e => e ≠ x ∧ D x e ≠ true ∧ D e x ≠ true)
  have memE {z} : z ∈ Es ↔ z ∈ U ∧ z ≠ x ∧ D x z ≠ true ∧ D z x ≠ true := mem_filter
  have subH : Hs ⊆ U := outN_subset
  have classify {z} (zm : z ∈ U) : z = x ∨ z ∈ Hs ∨ z ∈ Ps ∨ z ∈ Es := by
    by_cases a : z = x
    · exact Or.inl a
    by_cases b : D x z = true
    · exact Or.inr (Or.inl (mem_outN.mpr ⟨zm, b⟩))
    by_cases c : D z x = true
    · exact Or.inr (Or.inr (Or.inl (mem_inN.mpr ⟨zm, c⟩)))
    · exact Or.inr (Or.inr (Or.inr (memE.mpr ⟨zm, a, b, c⟩)))
  have xH : x ∉ Hs := fun h => loopfree free (by omega) xm (mem_outN.mp h).2
  have xP : x ∉ Ps := fun h => loopfree free (by omega) xm (mem_inN.mp h).2
  have HP : Disjoint Hs Ps := disjoint_left.mpr (fun z zh zp =>
    digonfree free (by omega) xm (outN_subset zh) (mem_outN.mp zh).2 (mem_inN.mp zp).2)
  -- the outside class has at most `t + 1` labels
  have sizeE : Es.card ≤ t + 1 := by
    have dE : Disjoint Es (insert x (Hs ∪ Ps)) := disjoint_left.mpr (fun z ze zr => by
      obtain ⟨_, a, b, c⟩ := memE.mp ze
      rcases mem_insert.mp zr with e | zr
      · exact a e
      · rcases mem_union.mp zr with h | p
        · exact b (mem_outN.mp h).2
        · exact c (mem_inN.mp p).2)
    have sub : Es ∪ insert x (Hs ∪ Ps) ⊆ U := by
      intro z hz
      rcases mem_union.mp hz with ze | zr
      · exact (memE.mp ze).1
      · rcases mem_insert.mp zr with rfl | zr
        · exact xm
        · rcases mem_union.mp zr with h | p
          · exact outN_subset h
          · exact (mem_inN.mp p).1
    have c := card_le_card sub
    rw [card_union_of_disjoint dE, card_insert_of_notMem (by simp [xH, xP]),
      card_union_of_disjoint HP] at c
    change Es.card + ((outN D U x).card + (inN D U x).card + 1) ≤ U.card at c
    omega
  -- (1) every head has `t` heads inside the heads and the outside class
  have row : ∀ h ∈ Hs, t ≤ (outN D Hs h).card + (outN D Es h).card := by
    intro h hh
    have hu := subH hh
    have hne : h ≠ x := fun e => xH (e ▸ hh)
    have sub : outN D U h ⊆ outN D Hs h ∪ outN D Es h := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_outN.mp hz
      rcases classify zm with rfl | zh | zp | ze
      · exact (digonfree free (by omega) hu xm arc (mem_outN.mp hh).2).elim
      · exact mem_union_left _ (mem_outN.mpr ⟨zh, arc⟩)
      · exact (no_triangle free cut xm hu zm (mem_outN.mp hh).2 arc (mem_inN.mp zp).2).elim
      · exact mem_union_right _ (mem_outN.mpr ⟨ze, arc⟩)
    exact (carrier.other h hu hne).trans ((card_le_card sub).trans (card_union_le _ _))
  have rows := sum_le_sum row
  rw [sum_const, smul_eq_mul, sum_add_distrib] at rows
  -- (2) arcs inside the heads
  have inner := arcs_inside free cut subH
  -- (3) arcs from the heads to the outside class, counted at the outside labels
  have swap : ∑ h ∈ Hs, (outN D Es h).card = ∑ e ∈ Es, (inN D Hs e).card := by
    have l : ∀ h, (outN D Es h).card = ∑ e ∈ Es, if D h e = true then 1 else 0 :=
      fun h => card_filter _ _
    have r : ∀ e, (inN D Hs e).card = ∑ h ∈ Hs, if D h e = true then 1 else 0 :=
      fun e => card_filter _ _
    simp only [l, r]
    exact sum_comm
  have column : ∀ e ∈ Es, (inN D Hs e).card + 4 ≤ Hs.card := by
    intro e eE
    obtain ⟨eU, ex, xe, e_x⟩ := memE.mp eE
    have four := (outside_four carrier cut balanced room heads eU ex xe e_x).2
    have d : Disjoint (inN D Hs e) (outN D U x ∩ outN D U e) := disjoint_left.mpr (fun z zi zo =>
      digonfree free (by omega) eU (outN_subset (mem_inter.mp zo).2)
        (mem_outN.mp (mem_inter.mp zo).2).2 (mem_inN.mp zi).2)
    have sub : inN D Hs e ∪ (outN D U x ∩ outN D U e) ⊆ Hs := by
      intro z hz
      rcases mem_union.mp hz with a | b
      · exact (mem_inN.mp a).1
      · exact (mem_inter.mp b).1
    have c := card_le_card sub
    rw [card_union_of_disjoint d] at c
    omega
  have columns := sum_le_sum column
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at columns
  -- arithmetic
  change (outN D U x).card * t ≤ ∑ h ∈ Hs, (outN D Hs h).card + ∑ h ∈ Hs, (outN D Es h).card
    at rows
  change 2 * ∑ h ∈ Hs, (outN D Hs h).card + (outN D U x).card ≤
    (outN D U x).card * (outN D U x).card at inner
  change ∑ e ∈ Es, (inN D Hs e).card + Es.card * 4 ≤ Es.card * (outN D U x).card at columns
  rw [swap] at rows
  generalize ∑ h ∈ Hs, (outN D Hs h).card = SH at rows inner
  generalize ∑ e ∈ Es, (inN D Hs e).card = SE at rows columns
  generalize Es.card = m at sizeE columns
  generalize (outN D U x).card = k at heads rows inner columns
  subst heads
  rcases Nat.lt_or_ge k 5 with small | large
  · have c1 : m * k ≤ m * 4 := Nat.mul_le_mul_left m (by omega)
    have c2 : k * k ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have c1 : m * (j + 1) ≤ (j + 7) * (j + 1) := Nat.mul_le_mul_right (j + 1) (by omega)
    nlinarith [c1, rows, inner, columns]

/-- **On the capstone's flat contexts.** A flat lone cell forces `(r - 1)² ≥ 9(r - 1) + 8`,
that is `r ≥ 11`. -/
theorem floor_on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x) (rank : 3 ≤ r) :
    9*(r-1) + 8 ≤ (r-1)*(r-1) :=
  flat_floor carrier (by rw [flat.cutoff_eq]) flat.balanced
    (room_of_bank cell flat.cutoff_eq) (by omega) cell.deficit

/-- The same as a bound on the degree. -/
theorem eleven_on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x) (rank : 3 ≤ r) : 11 ≤ r := by
  have floor := floor_on_bank cell flat carrier rank
  by_contra small
  have : r - 1 ≤ 9 := by omega
  interval_cases h : r - 1 <;> omega

#print axioms outside_four
#print axioms flat_floor
#print axioms eleven_on_bank

end LeanCH.BR.FragmentScoreEquality
