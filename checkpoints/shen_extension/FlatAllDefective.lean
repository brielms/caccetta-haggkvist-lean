import checkpoints.shen_extension.FlatDefective

/-!
# Every outside label is defective

Balanced one-short carrier at cutoff three (`FlatBalanceTest`): triangle-free on at most `3t`
labels, in-degree = out-degree everywhere, every out-degree at least `t` except the marked label
`x`. Let `e` be a label not adjacent to `x`.

* `outside_to_head`: if `e` points to a parent of `x`, it points to a head of `x`.
* `outside_from_parent`: if a head of `x` points to `e`, a parent of `x` points to `e`.

Proof of the first. In the reversed digraph apply the balance test with weight `0` on `e`, `1`
on the parent `p` and `2` elsewhere. The witness is a tight head `k` whose in-neighbours, second
in-neighbours and out-neighbours fill `U.erase x`. If `e` pointed to no head, then `e` is not an
in-neighbour of `k`; if `e` is a second in-neighbour the test reads `2 ≤ 1`; otherwise `k → e`,
so `p` is neither an in-neighbour (triangle `k → e → p → k`) nor an out-neighbour (triangle
through `x`), hence a second in-neighbour, and the test reads `1 ≤ 0`.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

private theorem marks (S : Finset ℕ) {e p : ℕ} (ne : e ≠ p) :
    (∑ z ∈ S, (if z = e then 0 else if z = p then 1 else 2 : ℕ)) +
        ((if e ∈ S then 2 else 0) + (if p ∈ S then 1 else 0)) = 2 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    by_cases ae : a = e
    · subst ae
      have pS : (p ∈ insert a S) = (p ∈ S) := by simp [Ne.symm ne]
      have eS : a ∉ S := ha
      simp only [mem_insert, true_or, ite_true, ite_eq_right eS] at ih ⊢
      have : (if p = a ∨ p ∈ S then 1 else 0 : ℕ) = if p ∈ S then 1 else 0 := by
        simp [Ne.symm ne]
      rw [this]
      omega
    · by_cases ap : a = p
      · subst ap
        have aS : a ∉ S := ha
        have : (if e = a ∨ e ∈ S then 2 else 0 : ℕ) = if e ∈ S then 2 else 0 := by simp [ne]
        simp only [mem_insert, true_or, ite_true, ite_eq_right ae, ite_eq_right aS] at ih ⊢
        rw [this]
        omega
      · have h1 : (if e = a ∨ e ∈ S then 2 else 0 : ℕ) = if e ∈ S then 2 else 0 := by
          simp [Ne.symm ae]
        have h2 : (if p = a ∨ p ∈ S then 1 else 0 : ℕ) = if p ∈ S then 1 else 0 := by
          simp [Ne.symm ap]
        simp only [mem_insert, ite_eq_right ae, ite_eq_right ap]
        rw [h1, h2]
        omega

/-- **Outside labels point to heads.** -/
theorem outside_to_head {D U q t x e p} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (em : e ∈ U) (ex : e ≠ x) (xe : D x e ≠ true) (e_x : D e x ≠ true)
    (pm : p ∈ inN D U x) (ep : D e p = true) :
    ∃ h ∈ outN D U x, D e h = true := by
  classical
  by_contra none
  push Not at none
  have free := carrier.free
  have xm := carrier.marked
  let R : CH.Digraph := fun i j => D j i
  let W := U.erase x
  have rev : OneShortCarrier R U q t x :=
    ⟨free.reverse, xm, fun v hv ne => (carrier.other v hv ne).trans_eq (balanced v hv).symm,
      carrier.remaining⟩
  have pU := (mem_inN.mp pm).1
  have px := (mem_inN.mp pm).2
  have epne : e ≠ p := fun eq => e_x (eq ▸ px)
  obtain ⟨k, kx, kdeg, tie, _, test⟩ := parent_balance_test rev cut
    (fun v hv => (balanced v hv).symm) room (fun z => if z = e then 0 else if z = p then 1 else 2)
  have kU := (mem_inN.mp kx).1
  have xk : D x k = true := (mem_inN.mp kx).2
  have kne : k ≠ x := fun eq => loopfree free (by omega) xm (eq ▸ xk)
  let IN := outN R W k
  let SEC := second R W k
  let OUT := inN R W k
  have memIN {z} : z ∈ IN ↔ z ∈ W ∧ D z k = true := mem_outN
  have memOUT {z} : z ∈ OUT ↔ z ∈ W ∧ D k z = true := mem_inN
  have memSEC {z} (hz : z ∈ SEC) :
      z ∈ W ∧ z ≠ k ∧ D z k ≠ true ∧ ∃ j ∈ W, D j k = true ∧ D z j = true := mem_filter.mp hz
  -- sizes
  have cardIN : IN.card + 1 = t := by
    have hit : x ∈ outN R U k := mem_outN.mpr ⟨xm, xk⟩
    have eq : IN = (outN R U k).erase x := by
      ext z
      simp only [IN, W, mem_outN, mem_erase]
      tauto
    rw [eq, card_erase_of_mem hit]
    have := card_pos.mpr ⟨x, hit⟩
    omega
  have cardOUT : t ≤ OUT.card := by
    have sub : inN R U k ⊆ OUT := by
      intro z hz
      obtain ⟨zm, arc⟩ := mem_inN.mp hz
      refine mem_inN.mpr ⟨mem_erase.mpr ⟨fun eq => ?_, zm⟩, arc⟩
      exact digonfree free (by omega) xm kU xk (eq ▸ arc)
    have bal : (inN R U k).card = (outN R U k).card := (balanced k kU).symm
    exact (bal.trans kdeg).symm.le.trans (card_le_card sub)
  -- the four pieces fill `W`
  have d1 : Disjoint IN SEC :=
    disjoint_left.mpr (fun z zi zs => (memSEC zs).2.2.1 (memIN.mp zi).2)
  have d2 : Disjoint (IN ∪ SEC) OUT := disjoint_left.mpr (fun z zl zo => by
    obtain ⟨zm, kz⟩ := memOUT.mp zo
    rcases mem_union.mp zl with zi | zs
    · exact digonfree free (by omega) kU (mem_of_mem_erase zm) kz (memIN.mp zi).2
    · obtain ⟨_, _, _, j, jm, jk, zj⟩ := memSEC zs
      exact no_triangle free cut kU (mem_of_mem_erase zm) (mem_of_mem_erase jm) kz zj jk)
  have nk : k ∉ IN ∪ SEC ∪ OUT := by
    intro hk
    rcases mem_union.mp hk with hk | hk
    · rcases mem_union.mp hk with hk | hk
      · exact loopfree free (by omega) kU (memIN.mp hk).2
      · exact (memSEC hk).2.1 rfl
    · exact loopfree free (by omega) kU (memOUT.mp hk).2
  have subW : insert k (IN ∪ SEC ∪ OUT) ⊆ W := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_erase.mpr ⟨kne, kU⟩
    · rcases mem_union.mp hz with hz | hz
      · rcases mem_union.mp hz with hz | hz
        · exact (memIN.mp hz).1
        · exact (memSEC hz).1
      · exact (memOUT.mp hz).1
  have cardW : W.card + 1 = U.card := card_erase_add_one xm
  have full : insert k (IN ∪ SEC ∪ OUT) = W := by
    apply eq_of_subset_of_card_le subW
    rw [card_insert_of_notMem nk, card_union_of_disjoint d2, card_union_of_disjoint d1]
    change SEC.card = IN.card at tie
    omega
  -- `e` is not an in-neighbour of the witness
  have eW : e ∈ W := mem_erase.mpr ⟨ex, em⟩
  have pW : p ∈ W := mem_erase.mpr
    ⟨fun eq => loopfree free (by omega) xm (eq ▸ px), pU⟩
  have eIN : e ∉ IN := fun h => none k (mem_outN.mpr ⟨kU, xk⟩) (memIN.mp h).2
  have ek : e ≠ k := fun eq => xe (eq ▸ xk)
  have pk : p ≠ k := fun eq => digonfree free (by omega) xm kU xk (eq ▸ px)
  have a := marks IN epne
  have b := marks SEC epne
  rw [ite_eq_right eIN] at a
  change (∑ z ∈ IN, (if z = e then 0 else if z = p then 1 else 2 : ℕ)) ≤
    ∑ z ∈ SEC, (if z = e then 0 else if z = p then 1 else 2 : ℕ) at test
  change SEC.card = IN.card at tie
  by_cases eS : e ∈ SEC
  · rw [ite_eq_left eS] at b
    by_cases pI : p ∈ IN <;> by_cases pS : p ∈ SEC <;> simp only [pI, pS, ite_true, ite_false] at a b <;> omega
  · -- then the witness points to `e`
    have eOUT : e ∈ OUT := by
      have := full ▸ eW
      rcases mem_insert.mp this with h | h
      · exact (ek h).elim
      · rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact (eIN h).elim
          · exact (eS h).elim
        · exact h
    have ke : D k e = true := (memOUT.mp eOUT).2
    have pIN : p ∉ IN := fun h => no_triangle free cut kU em pU ke ep (memIN.mp h).2
    have pOUT : p ∉ OUT := fun h => no_triangle free cut xm kU pU xk (memOUT.mp h).2 px
    have pSEC : p ∈ SEC := by
      have := full ▸ pW
      rcases mem_insert.mp this with h | h
      · exact (pk h).elim
      · rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact (pIN h).elim
          · exact h
        · exact (pOUT h).elim
    rw [ite_eq_right eS, ite_eq_left pSEC] at b
    rw [ite_eq_right pIN] at a
    omega

/-- **Outside labels are pointed to by parents**, the mirror. -/
theorem outside_from_parent {D U q t x e h} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (em : e ∈ U) (ex : e ≠ x) (xe : D x e ≠ true) (e_x : D e x ≠ true)
    (hm : h ∈ outN D U x) (he : D h e = true) :
    ∃ p ∈ inN D U x, D p e = true :=
  outside_to_head (D := fun i j => D j i)
    ⟨carrier.free.reverse, carrier.marked,
      fun v hv ne => (carrier.other v hv ne).trans_eq (balanced v hv).symm, carrier.remaining⟩
    cut (fun v hv => (balanced v hv).symm) room em ex e_x xe hm he

#print axioms outside_to_head
#print axioms outside_from_parent

end LeanCH.BR.FragmentScoreEquality
