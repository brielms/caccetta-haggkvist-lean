import checkpoints.shen_extension.FlatSecondLayer

/-!
# A lower bound on backward arcs that grows with `t`

Balanced one-short carrier at cutoff three on at most `3t` labels, `x` with `t - 1` heads.
`outside D U x` is the set of labels not adjacent to `x`.

* `tie_fill`: a tight parent `p` whose second layer in `U - x` is as large as its first has its
  out-neighbours, second out-neighbours and in-neighbours filling `U - x`; and `|U| = 3t`.
* `deep_parent`: some tight parent of `x` points to at least a quarter of the outside labels.
  It is the witness of the balance test for the weight that counts, at every head, the outside
  labels assigned to it (each outside label is assigned one head pointing to it) and counts
  every outside label twice.
* `shallow_few`: at most `8A - 12` outside labels point to `A` or fewer heads of `x`.
* `parent_room`, `parent_spread`: if a parent `p` points to `b` outside labels, one of them points
  to at least `(b + 3)/2` heads of `x`.
* `outside_card`: there are exactly `t + 1` outside labels.
* `deep_outside`: **some outside label points to at least `(t + 13)/8` heads of `x`.**
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- The labels not adjacent to the marked label. -/
def outside (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Finset ℕ :=
  U.filter (fun e => e ≠ x ∧ D x e ≠ true ∧ D e x ≠ true)

theorem mem_outside {D : CH.Digraph} {U : Finset ℕ} {x z : ℕ} :
    z ∈ outside D U x ↔ z ∈ U ∧ z ≠ x ∧ D x z ≠ true ∧ D z x ≠ true := mem_filter

/-- The three layers of a tie parent fill `U - x`. -/
theorem tie_fill {D U q t x p} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (pm : p ∈ inN D U x) (deg : (outN D U p).card = t)
    (tie : (second D (U.erase x) p).card = (outN D (U.erase x) p).card) :
    insert p (outN D (U.erase x) p ∪ second D (U.erase x) p ∪ inN D (U.erase x) p) =
        U.erase x ∧
      Disjoint (outN D (U.erase x) p) (second D (U.erase x) p) ∧
      Disjoint (outN D (U.erase x) p ∪ second D (U.erase x) p) (inN D (U.erase x) p) ∧
      U.card = 3*t := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  let W := U.erase x
  let O := outN D W p
  let S := second D W p
  let I := inN D W p
  have pU := (mem_inN.mp pm).1
  have px : D p x = true := (mem_inN.mp pm).2
  have pne : p ≠ x := by
    intro eq
    rw [eq] at px
    exact loopfree free (by omega) xm px
  have memO {z} : z ∈ O ↔ z ∈ W ∧ D p z = true := mem_outN
  have memI {z} : z ∈ I ↔ z ∈ W ∧ D z p = true := mem_inN
  have memS {z} (hz : z ∈ S) :
      z ∈ W ∧ z ≠ p ∧ D p z ≠ true ∧ ∃ j ∈ W, D p j = true ∧ D j z = true := mem_filter.mp hz
  have cardO : O.card + 1 = t := by
    have hit : x ∈ outN D U p := mem_outN.mpr ⟨xm, px⟩
    have eq : O = (outN D U p).erase x := by
      ext z
      simp only [O, W, mem_outN, mem_erase]
      tauto
    rw [eq, card_erase_of_mem hit]
    have := card_pos.mpr ⟨x, hit⟩
    omega
  have cardI : t ≤ I.card := by
    have sub : inN D U p ⊆ I := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_inN.mp hz
      refine mem_inN.mpr ⟨mem_erase.mpr ⟨fun eq => ?_, zm⟩, arc⟩
      rw [eq] at arc
      exact digonfree free (by omega) xm pU arc px
    have bal := balanced p pU
    exact (bal.trans deg).symm.le.trans (card_le_card sub)
  have d1 : Disjoint O S :=
    disjoint_left.mpr (fun z zo zs => (memS zs).2.2.1 (memO.mp zo).2)
  have d2 : Disjoint (O ∪ S) I := disjoint_left.mpr (fun z zl zi => by
    obtain ⟨zm, zp⟩ := memI.mp zi
    rcases mem_union.mp zl with zo | zs
    · exact digonfree free (by omega) pU (mem_of_mem_erase zm) (memO.mp zo).2 zp
    · obtain ⟨_, _, _, j, jm, pj, jz⟩ := memS zs
      exact no_triangle free cut pU (mem_of_mem_erase jm) (mem_of_mem_erase zm) pj jz zp)
  have nk : p ∉ O ∪ S ∪ I := by
    intro hk
    rcases mem_union.mp hk with hk | hk
    · rcases mem_union.mp hk with hk | hk
      · exact loopfree free (by omega) pU (memO.mp hk).2
      · exact (memS hk).2.1 rfl
    · exact loopfree free (by omega) pU (memI.mp hk).2
  have subW : insert p (O ∪ S ∪ I) ⊆ W := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_erase.mpr ⟨pne, pU⟩
    · rcases mem_union.mp hz with hz | hz
      · rcases mem_union.mp hz with hz | hz
        · exact (memO.mp hz).1
        · exact (memS hz).1
      · exact (memI.mp hz).1
  have cardW : W.card + 1 = U.card := card_erase_add_one xm
  change S.card = O.card at tie
  have c := card_le_card subW
  rw [card_insert_of_notMem nk, card_union_of_disjoint d2, card_union_of_disjoint d1] at c
  have big : W.card ≤ (insert p (O ∪ S ∪ I)).card := by
    rw [card_insert_of_notMem nk, card_union_of_disjoint d2, card_union_of_disjoint d1]
    omega
  exact ⟨eq_of_subset_of_card_le subW big, d1, d2, by omega⟩

/-- **A parent with many backward arcs.** For every set `L` of outside labels some tight parent
of `x` points to at least a quarter of `L`. -/
theorem deep_parent_on {D U q t x} {L : Finset ℕ} (carrier : OneShortCarrier D U q t x)
    (cut : 3 ≤ q) (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card)
    (room : U.card ≤ 3*t) (heads : (outN D U x).card + 1 = t) (sub : L ⊆ outside D U x) :
    ∃ p ∈ inN D U x, (outN D U p).card = t ∧ U.card = 3*t ∧
      L.card ≤ 4 * (outN D L p).card := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  let Es := outside D U x
  let W := U.erase x
  have ex : ∀ e : ℕ, ∃ h, e ∈ Es → (h ∈ outN D U x ∧ D h e = true) := by
    intro e
    by_cases he : e ∈ Es
    · obtain ⟨eU, e1, e2, e3⟩ := mem_outside.mp he
      obtain ⟨h, hm, arc⟩ := outside_has_head carrier cut balanced room heads eU e1 e2 e3
      exact ⟨h, fun _ => ⟨hm, arc⟩⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose φ hφ using ex
  let m := L.card
  let w : ℕ → ℕ := fun z =>
    (∑ e ∈ L, (if φ e = z then 1 else 0 : ℕ)) + (if z ∈ L then 2 else 0 : ℕ)
  have wle : ∀ z, w z ≤ m + 2 := by
    intro z
    have a : (∑ e ∈ L, (if φ e = z then 1 else 0 : ℕ)) ≤ m := by
      have each : ∀ e ∈ L, (if φ e = z then 1 else 0 : ℕ) ≤ 1 := by
        intro e _
        split_ifs <;> omega
      have s := sum_le_sum each
      rw [sum_const, smul_eq_mul, mul_one] at s
      exact s
    have b : (if z ∈ L then 2 else 0 : ℕ) ≤ 2 := by split_ifs <;> omega
    exact Nat.add_le_add a b
  obtain ⟨p, pm, pdeg, tie, _, test⟩ :=
    parent_balance_test carrier cut balanced room (fun z => (m + 2) - w z)
  obtain ⟨full, d1, d2, order⟩ := tie_fill carrier cut balanced room pm pdeg tie
  refine ⟨p, pm, pdeg, order, ?_⟩
  let O := outN D W p
  let S := second D W p
  let I := inN D W p
  have pU := (mem_inN.mp pm).1
  have px : D p x = true := (mem_inN.mp pm).2
  have memO {z} : z ∈ O ↔ z ∈ W ∧ D p z = true := mem_outN
  have memI {z} : z ∈ I ↔ z ∈ W ∧ D z p = true := mem_inN
  have notS {z} (zo : z ∈ O) : z ∉ S := fun zs => (disjoint_left.mp d1) zo zs
  have notI {z} (zl : z ∈ O ∪ S) : z ∉ I := fun zi => (disjoint_left.mp d2) zl zi
  have place {z} (zW : z ∈ W) (zp : z ≠ p) : z ∈ O ∨ z ∈ S ∨ z ∈ I := by
    have : z ∈ insert p (O ∪ S ∪ I) := by
      change z ∈ insert p (outN D (U.erase x) p ∪ second D (U.erase x) p ∪ inN D (U.erase x) p)
      rw [full]
      exact zW
    rcases mem_insert.mp this with h | h
    · exact (zp h).elim
    · rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  -- the assigned head of an outside label lies in `O` or in `S`
  have headPlace : ∀ e ∈ Es, φ e ∈ O ∨ φ e ∈ S := by
    intro e eE
    obtain ⟨hm, _⟩ := hφ e eE
    have hU := outN_subset hm
    have xh := (mem_outN.mp hm).2
    have hx : φ e ≠ x := by
      intro eq
      rw [eq] at xh
      exact loopfree free (by omega) xm xh
    have hp : φ e ≠ p := by
      intro eq
      rw [eq] at xh
      exact digonfree free (by omega) xm pU xh px
    rcases place (mem_erase.mpr ⟨hx, hU⟩) hp with a | b | c
    · exact Or.inl a
    · exact Or.inr b
    · exact (no_triangle free cut xm hU pU xh (memI.mp c).2 px).elim
  have outPlace : ∀ e ∈ Es, e ∈ O ∨ e ∈ S ∨ e ∈ I := by
    intro e eE
    obtain ⟨eU, e1, _, e3⟩ := mem_outside.mp eE
    exact place (mem_erase.mpr ⟨e1, eU⟩) (fun eq => e3 (eq ▸ px))
  -- rewriting the two sides of the test
  have conv : ∀ A : Finset ℕ, ∑ z ∈ A, ((m + 2) - w z) + ∑ z ∈ A, w z = A.card * (m + 2) := by
    intro A
    rw [← sum_add_distrib, sum_congr rfl (fun z _ => Nat.sub_add_cancel (wle z)), sum_const,
      smul_eq_mul]
  have split : ∀ A : Finset ℕ, ∑ z ∈ A, w z =
      (∑ e ∈ L, (if φ e ∈ A then 1 else 0 : ℕ)) + 2 * (A ∩ L).card := by
    intro A
    have l : ∑ z ∈ A, (if z ∈ L then 2 else 0 : ℕ) = 2 * (A ∩ L).card := by
      rw [sum_ite_mem, sum_const, smul_eq_mul, mul_comm]
    have r : ∑ z ∈ A, ∑ e ∈ L, (if φ e = z then 1 else 0 : ℕ) =
        ∑ e ∈ L, (if φ e ∈ A then 1 else 0 : ℕ) := by
      rw [sum_comm]
      exact sum_congr rfl (fun e _ => sum_ite_eq A (φ e) (fun _ => 1))
    change ∑ z ∈ A, ((∑ e ∈ L, (if φ e = z then 1 else 0 : ℕ)) +
      (if z ∈ L then 2 else 0 : ℕ)) = _
    rw [sum_add_distrib, l, r]
  have tO := conv O
  have tS := conv S
  change ∑ z ∈ O, ((m + 2) - w z) ≤ ∑ z ∈ S, ((m + 2) - w z) at test
  change S.card = O.card at tie
  rw [tie] at tS
  have wSO : ∑ z ∈ S, w z ≤ ∑ z ∈ O, w z := by omega
  rw [split S, split O] at wSO
  -- counts
  have headSplit : (∑ e ∈ L, (if φ e ∈ O then 1 else 0 : ℕ)) +
      (∑ e ∈ L, (if φ e ∈ S then 1 else 0 : ℕ)) = m := by
    rw [← sum_add_distrib]
    have each : ∀ e ∈ L, (if φ e ∈ O then 1 else 0 : ℕ) + (if φ e ∈ S then 1 else 0 : ℕ) = 1 := by
      intro e eE
      rcases headPlace e (sub eE) with a | b
      · rw [ite_eq_left a, ite_eq_right (notS a)]
      · rw [ite_eq_left b, ite_eq_right (fun a => notS a b)]
    rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_one]
  have inS : (L ∩ I).card ≤ ∑ e ∈ L, (if φ e ∈ S then 1 else 0 : ℕ) := by
    have e1 : (L ∩ I).card = ∑ e ∈ L, (if e ∈ I then 1 else 0 : ℕ) := by
      rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
    rw [e1]
    apply sum_le_sum
    intro e eE
    by_cases eI : e ∈ I
    · have inSS : φ e ∈ S := by
        rcases headPlace e (sub eE) with a | b
        · obtain ⟨hm, he⟩ := hφ e (sub eE)
          exact (no_triangle free cut pU (outN_subset hm) (mem_outside.mp (sub eE)).1
            (memO.mp a).2 he (memI.mp eI).2).elim
        · exact b
      rw [ite_eq_left eI, ite_eq_left inSS]
    · rw [ite_eq_right eI]
      exact Nat.zero_le _
  have outSplit : (O ∩ L).card + (S ∩ L).card + (L ∩ I).card = m := by
    have e1 : (O ∩ L).card = ∑ e ∈ L, (if e ∈ O then 1 else 0 : ℕ) := by
      rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one, inter_comm]
    have e2 : (S ∩ L).card = ∑ e ∈ L, (if e ∈ S then 1 else 0 : ℕ) := by
      rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one, inter_comm]
    have e3 : (L ∩ I).card = ∑ e ∈ L, (if e ∈ I then 1 else 0 : ℕ) := by
      rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
    rw [e1, e2, e3, ← sum_add_distrib, ← sum_add_distrib]
    have each : ∀ e ∈ L, (if e ∈ O then 1 else 0 : ℕ) + (if e ∈ S then 1 else 0 : ℕ) +
        (if e ∈ I then 1 else 0 : ℕ) = 1 := by
      intro e eE
      rcases outPlace e (sub eE) with a | b | c
      · rw [ite_eq_left a, ite_eq_right (notS a), ite_eq_right (notI (mem_union_left _ a))]
      · rw [ite_eq_right (fun a => notS a b), ite_eq_left b, ite_eq_right (notI (mem_union_right _ b))]
      · rw [ite_eq_right (fun a => notI (mem_union_left _ a) c),
          ite_eq_right (fun b => notI (mem_union_right _ b) c), ite_eq_left c]
    rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_one]
  have same : O ∩ L = outN D L p := by
    ext z
    constructor
    · intro hz
      obtain ⟨zo, ze⟩ := mem_inter.mp hz
      exact mem_outN.mpr ⟨ze, (memO.mp zo).2⟩
    · intro hz
      obtain ⟨ze, arc⟩ := mem_outN.mp hz
      obtain ⟨zU, z1, _, _⟩ := mem_outside.mp (sub ze)
      exact mem_inter.mpr ⟨memO.mpr ⟨mem_erase.mpr ⟨z1, zU⟩, arc⟩, ze⟩
  change m ≤ 4 * (outN D L p).card
  rw [← same]
  omega

/-- Some tight parent of `x` points to at least a quarter of the outside labels. -/
theorem deep_parent {D U q t x} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t) :
    ∃ p ∈ inN D U x, (outN D U p).card = t ∧ U.card = 3*t ∧
      (outside D U x).card ≤ 4 * (outN D (outside D U x) p).card :=
  deep_parent_on carrier cut balanced room heads Subset.rfl

/-- The count for a parent `p` pointing to an outside label `e`: the outside labels that `p`
points to and `e` does not are at most `a - 2`, `a` the number of heads `e` points to. -/
theorem parent_room {D U q t x p e} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (xm : x ∈ U) (em : e ∈ outside D U x) (pm : p ∈ inN D U x) (pe : D p e = true)
    (oute : t ≤ (outN D U e).card) (inp : t ≤ (inN D U p).card) :
    (outN D U x).card + 3 + ((outN D (outside D U x) p).erase e \ outN D U e).card ≤
      t + (outN D U x ∩ outN D U e).card := by
  classical
  obtain ⟨eU, ex, xe, e_x⟩ := mem_outside.mp em
  have pU := (mem_inN.mp pm).1
  have px : D p x = true := (mem_inN.mp pm).2
  let A := outN D U e
  let B := inN D U p
  let T : Finset ℕ := {e, p, x}
  let Q := outN D U x \ outN D U e
  let Y := (outN D (outside D U x) p).erase e \ outN D U e
  have ep : e ≠ p := by
    intro eq
    rw [← eq] at pe
    exact loopfree free (by omega) eU pe
  have pne : p ≠ x := by
    intro eq
    rw [eq] at px
    exact loopfree free (by omega) xm px
  have cardT : T.card = 3 := by
    dsimp only [T]
    rw [card_insert_of_notMem (by simp [ep, ex]), card_insert_of_notMem (by simp [pne]),
      card_singleton]
  have memT {z} (hz : z ∈ T) : z = e ∨ z = p ∨ z = x := by
    simpa [T] using hz
  have memY {z} (hz : z ∈ Y) : z ∈ outside D U x ∧ z ≠ e ∧ D p z = true ∧ z ∉ A := by
    obtain ⟨z1, za⟩ := mem_sdiff.mp hz
    obtain ⟨ze, z2⟩ := mem_erase.mp z1
    exact ⟨(mem_outN.mp z2).1, ze, (mem_outN.mp z2).2, za⟩
  have AB : Disjoint A B := disjoint_left.mpr (fun z za zb =>
    no_triangle free cut pU eU (outN_subset za) pe (mem_outN.mp za).2 (mem_inN.mp zb).2)
  have AT : Disjoint A T := disjoint_left.mpr (fun z za zt => by
    have arc := (mem_outN.mp za).2
    rcases memT zt with h | h | h
    · rw [h] at arc
      exact loopfree free (by omega) eU arc
    · rw [h] at arc
      exact digonfree free (by omega) eU pU arc pe
    · rw [h] at arc
      exact e_x arc)
  have BT : Disjoint B T := disjoint_left.mpr (fun z zb zt => by
    have arc := (mem_inN.mp zb).2
    rcases memT zt with h | h | h
    · rw [h] at arc
      exact digonfree free (by omega) eU pU arc pe
    · rw [h] at arc
      exact loopfree free (by omega) pU arc
    · rw [h] at arc
      exact digonfree free (by omega) xm pU arc px)
  have AQ : Disjoint A Q := disjoint_left.mpr (fun z za zq => (mem_sdiff.mp zq).2 za)
  have BQ : Disjoint B Q := disjoint_left.mpr (fun z zb zq =>
    no_triangle free cut xm (outN_subset (mem_sdiff.mp zq).1) pU
      (mem_outN.mp (mem_sdiff.mp zq).1).2 (mem_inN.mp zb).2 px)
  have TQ : Disjoint T Q := disjoint_left.mpr (fun z zt zq => by
    have arc := (mem_outN.mp (mem_sdiff.mp zq).1).2
    rcases memT zt with h | h | h
    · rw [h] at arc
      exact xe arc
    · rw [h] at arc
      exact digonfree free (by omega) xm pU arc px
    · rw [h] at arc
      exact loopfree free (by omega) xm arc)
  have AY : Disjoint A Y := disjoint_left.mpr (fun z za zy => (memY zy).2.2.2 za)
  have BY : Disjoint B Y := disjoint_left.mpr (fun z zb zy =>
    digonfree free (by omega) pU (mem_inN.mp zb).1 (memY zy).2.2.1 (mem_inN.mp zb).2)
  have TY : Disjoint T Y := disjoint_left.mpr (fun z zt zy => by
    obtain ⟨zo, ze, pz, _⟩ := memY zy
    rcases memT zt with h | h | h
    · exact ze h
    · rw [h] at pz
      exact loopfree free (by omega) pU pz
    · exact (mem_outside.mp zo).2.1 h)
  have QY : Disjoint Q Y := disjoint_left.mpr (fun z zq zy =>
    (mem_outside.mp (memY zy).1).2.2.1 (mem_outN.mp (mem_sdiff.mp zq).1).2)
  have d2 : Disjoint (A ∪ B) T := disjoint_union_left.mpr ⟨AT, BT⟩
  have d3 : Disjoint (A ∪ B ∪ T) Q :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨AQ, BQ⟩, TQ⟩
  have d4 : Disjoint (A ∪ B ∪ T ∪ Q) Y :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨AY, BY⟩, TY⟩, QY⟩
  have sub : A ∪ B ∪ T ∪ Q ∪ Y ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with h0 | zy
    · rcases mem_union.mp h0 with h1 | zq
      · rcases mem_union.mp h1 with h2 | zt
        · rcases mem_union.mp h2 with za | zb
          · exact outN_subset za
          · exact (mem_inN.mp zb).1
        · rcases memT zt with h | h | h
          · rw [h]
            exact eU
          · rw [h]
            exact pU
          · rw [h]
            exact xm
      · exact outN_subset (mem_sdiff.mp zq).1
    · exact (mem_outside.mp (memY zy).1).1
  have total := card_le_card sub
  rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d2,
    card_union_of_disjoint AB, cardT] at total
  have split := card_sdiff_add_card_inter (outN D U x) (outN D U e)
  change (outN D U x).card + 3 + Y.card ≤ t + (outN D U x ∩ outN D U e).card
  change t ≤ A.card at oute
  change t ≤ B.card at inp
  change Q.card + (outN D U x ∩ outN D U e).card = (outN D U x).card at split
  omega

/-- **Backward arcs spread.** If a parent `p` of `x` points to `b ≥ 1` labels of a set `L` of
outside labels, one of them points to at least `(b + 3)/2` heads of `x`. -/
theorem parent_spread_on {D U q t x p} {L : Finset ℕ} (free : QFree D U q) (cut : 3 ≤ q)
    (room : U.card ≤ 3*t) (xm : x ∈ U) (heads : (outN D U x).card + 1 = t)
    (sub : L ⊆ outside D U x)
    (pm : p ∈ inN D U x) (inp : t ≤ (inN D U p).card)
    (outs : ∀ v ∈ U, v ≠ x → t ≤ (outN D U v).card)
    (live : (outN D L p).Nonempty) :
    ∃ e ∈ outN D L p, (outN D L p).card + 3 ≤ 2 * (outN D U x ∩ outN D U e).card := by
  classical
  let Q := outN D L p
  have subQU : Q ⊆ U := fun z hz => (mem_outside.mp (sub (mem_outN.mp hz).1)).1
  obtain ⟨e, eQ, low⟩ := low_in (D := fun i j => D j i) (free.mono_set subQU).reverse cut live
  change 2 * (outN D Q e).card + 1 ≤ Q.card at low
  have em := sub (mem_outN.mp eQ).1
  have pe := (mem_outN.mp eQ).2
  obtain ⟨eU, ex, _, _⟩ := mem_outside.mp em
  have count := parent_room free cut room xm em pm pe (outs e eU ex) inp
  have small : (Q.erase e) \ outN D U e ⊆
      (outN D (outside D U x) p).erase e \ outN D U e := by
    intro z hz
    obtain ⟨z1, z2⟩ := mem_sdiff.mp hz
    obtain ⟨ze, zQ⟩ := mem_erase.mp z1
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ze, mem_outN.mpr
      ⟨sub (mem_outN.mp zQ).1, (mem_outN.mp zQ).2⟩⟩, z2⟩
  have smallCard := card_le_card small
  have cover : Q ⊆ insert e (outN D Q e ∪ ((Q.erase e) \ outN D U e)) := by
    intro z zQ
    by_cases ze : z = e
    · exact ze ▸ mem_insert_self _ _
    by_cases arc : D e z = true
    · exact mem_insert_of_mem (mem_union_left _ (mem_outN.mpr ⟨zQ, arc⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ze, zQ⟩, fun zo => arc (mem_outN.mp zo).2⟩))
  have c := (card_le_card cover).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) 1))
  refine ⟨e, eQ, ?_⟩
  change Q.card + 3 ≤ 2 * (outN D U x ∩ outN D U e).card
  omega

theorem parent_spread {D U q t x p} (free : QFree D U q) (cut : 3 ≤ q) (room : U.card ≤ 3*t)
    (xm : x ∈ U) (heads : (outN D U x).card + 1 = t)
    (pm : p ∈ inN D U x) (inp : t ≤ (inN D U p).card)
    (outs : ∀ v ∈ U, v ≠ x → t ≤ (outN D U v).card)
    (live : (outN D (outside D U x) p).Nonempty) :
    ∃ e ∈ outN D (outside D U x) p,
      (outN D (outside D U x) p).card + 3 ≤ 2 * (outN D U x ∩ outN D U e).card :=
  parent_spread_on free cut room xm heads Subset.rfl pm inp outs live

/-- **Few shallow outside labels.** The outside labels that point to at most `A` heads of `x`
number at most `8A - 12`. -/
theorem shallow_few {D U q t x} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t) (A : ℕ)
    (live : ((outside D U x).filter
      (fun e => (outN D U x ∩ outN D U e).card ≤ A)).Nonempty) :
    ((outside D U x).filter (fun e => (outN D U x ∩ outN D U e).card ≤ A)).card + 12 ≤ 8 * A := by
  classical
  let L := (outside D U x).filter (fun e => (outN D U x ∩ outN D U e).card ≤ A)
  have sub : L ⊆ outside D U x := filter_subset _ _
  obtain ⟨p, pm, pdeg, _, quarter⟩ := deep_parent_on carrier cut balanced room heads sub
  have pU := (mem_inN.mp pm).1
  have inp : t ≤ (inN D U p).card := by
    rw [balanced p pU, pdeg]
  have pos : 0 < L.card := card_pos.mpr live
  have liveQ : (outN D L p).Nonempty := card_pos.mp (by omega)
  obtain ⟨e, eQ, spread⟩ := parent_spread_on carrier.free cut room carrier.marked heads sub pm inp
    carrier.other liveQ
  have shallow := (mem_filter.mp (mem_outN.mp eQ).1).2
  change L.card + 12 ≤ 8 * A
  omega

theorem outside_reverse {D : CH.Digraph} {U : Finset ℕ} {x : ℕ} :
    outside (fun i j => D j i) U x = outside D U x := by
  ext z
  simp only [mem_outside]
  tauto

/-- **Few shallow outside labels, parent side.** The outside labels that are pointed to by at
most `G` parents of `x` number at most `8G - 12`. -/
theorem shallow_few_in {D U q t x} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t) (G : ℕ)
    (live : ((outside D U x).filter
      (fun e => (inN D U x ∩ inN D U e).card ≤ G)).Nonempty) :
    ((outside D U x).filter (fun e => (inN D U x ∩ inN D U e).card ≤ G)).card + 12 ≤ 8 * G := by
  have key := shallow_few (D := fun i j => D j i)
    ⟨carrier.free.reverse, carrier.marked,
      fun v hv ne => (carrier.other v hv ne).trans_eq (balanced v hv).symm, carrier.remaining⟩
    cut (fun v hv => (balanced v hv).symm) room
    (by
      have := balanced x carrier.marked
      change (inN D U x).card + 1 = t
      omega) G
  rw [outside_reverse] at key
  exact key live

/-- There are `|U| + 1 - 2t` outside labels. -/
theorem outside_card {D U q t x} (free : QFree D U q) (cut : 3 ≤ q) (xm : x ∈ U)
    (heads : (outN D U x).card + 1 = t) (parents : (inN D U x).card + 1 = t) :
    (outside D U x).card + 2 * t = U.card + 1 := by
  classical
  let R := insert x (outN D U x ∪ inN D U x)
  have dis : Disjoint (outside D U x) R := disjoint_left.mpr (fun z ze zr => by
    obtain ⟨_, a, b, c⟩ := mem_outside.mp ze
    rcases mem_insert.mp zr with e | zr
    · exact a e
    · rcases mem_union.mp zr with h | p
      · exact b (mem_outN.mp h).2
      · exact c (mem_inN.mp p).2)
  have cover : outside D U x ∪ R = U := by
    ext z
    constructor
    · intro hz
      rcases mem_union.mp hz with ze | zr
      · exact (mem_outside.mp ze).1
      · rcases mem_insert.mp zr with rfl | zr
        · exact xm
        · rcases mem_union.mp zr with h | p
          · exact outN_subset h
          · exact (mem_inN.mp p).1
    · intro zm
      by_cases a : z = x
      · exact mem_union_right _ (mem_insert.mpr (Or.inl a))
      by_cases b : D x z = true
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_outN.mpr ⟨zm, b⟩)))
      by_cases c : D z x = true
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ (mem_inN.mpr ⟨zm, c⟩)))
      · exact mem_union_left _ (mem_outside.mpr ⟨zm, a, b, c⟩)
  have total := card_union_of_disjoint dis
  rw [cover] at total
  have core := core_card free cut xm heads parents
  change U.card = (outside D U x).card + R.card at total
  change R.card + 1 = 2 * t at core
  omega

/-- **Linear growth.** Some outside label points to at least `(t + 13)/8` heads of `x`. -/
theorem deep_outside {D U q t x} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t) :
    ∃ e ∈ outside D U x, t + 13 ≤ 8 * (outN D U x ∩ outN D U e).card := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  have parents : (inN D U x).card + 1 = t := by
    rw [balanced x xm]
    exact heads
  obtain ⟨p, pm, pdeg, order, quarter⟩ := deep_parent carrier cut balanced room heads
  have size := outside_card free cut xm heads parents
  have pU := (mem_inN.mp pm).1
  have inp : t ≤ (inN D U p).card := by
    rw [balanced p pU, pdeg]
  have live : (outN D (outside D U x) p).Nonempty := card_pos.mp (by omega)
  obtain ⟨e, eQ, spread⟩ := parent_spread free cut room xm heads pm inp carrier.other live
  exact ⟨e, (mem_outN.mp eQ).1, by omega⟩

#print axioms deep_parent
#print axioms shallow_few
#print axioms shallow_few_in
#print axioms parent_spread
#print axioms deep_outside

end LeanCH.BR.FragmentScoreEquality
