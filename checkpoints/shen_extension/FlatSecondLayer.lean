import checkpoints.shen_extension.FlatLevels

/-!
# Both second layers of the marked label are full

Balanced one-short carrier at cutoff three on at most `3t` labels, `x` with `t - 1` heads.
For every label `e` not adjacent to `x`:

* `outside_has_head`: some head of `x` points to `e`;
* `outside_has_parent`: `e` points to some parent of `x`.

Proof of the first: otherwise adding the arc `e → x` creates no closed walk of length at most
three, raises the in-degree of `x` to `t`, and `no_out_short` applies to the new digraph.
-/

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

private theorem walk_one {D : CH.Digraph} {W : Finset ℕ} {a : ℕ} (w : Walk D W a a 1) :
    a ∈ W ∧ D a a = true := by
  cases w with
  | step hb hab w1 => cases w1; exact ⟨hb, hab⟩

private theorem walk_two {D : CH.Digraph} {W : Finset ℕ} {a : ℕ} (w : Walk D W a a 2) :
    ∃ b, b ∈ W ∧ a ∈ W ∧ D a b = true ∧ D b a = true := by
  cases w with
  | step hb hab w1 =>
    cases w1 with
    | step ha hba w2 => cases w2; exact ⟨_, hb, ha, hab, hba⟩

private theorem walk_three {D : CH.Digraph} {W : Finset ℕ} {a : ℕ} (w : Walk D W a a 3) :
    ∃ b c, b ∈ W ∧ c ∈ W ∧ a ∈ W ∧ D a b = true ∧ D b c = true ∧ D c a = true := by
  cases w with
  | step hb hab w1 =>
    cases w1 with
    | step hc hbc w2 =>
      cases w2 with
      | step ha hca w3 => cases w3; exact ⟨_, _, hb, hc, ha, hab, hbc, hca⟩

/-- **Every outside label is pointed to by a head.** -/
theorem outside_has_head {D U q t x e} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t)
    (em : e ∈ U) (ex : e ≠ x) (xe : D x e ≠ true) (e_x : D e x ≠ true) :
    ∃ h ∈ outN D U x, D h e = true := by
  classical
  by_contra none
  push Not at none
  have free := carrier.free
  have xm := carrier.marked
  let G : CH.Digraph := fun a b => D a b || (decide (a = e) && decide (b = x))
  have arc {a b : ℕ} : G a b = true ↔ D a b = true ∨ (a = e ∧ b = x) := by
    simp [G]
  have old {a b : ℕ} (h : D a b = true) : G a b = true := arc.mpr (Or.inl h)
  have freeG : QFree G U 3 := by
    intro a ℓ lo hi w
    have cases3 : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
    rcases cases3 with rfl | rfl | rfl
    · obtain ⟨am, aa⟩ := walk_one w
      rcases arc.mp aa with h | ⟨h1, h2⟩
      · exact loopfree free (by omega) am h
      · exact ex (h1.symm.trans h2)
    · obtain ⟨b, bm, am, ab, ba⟩ := walk_two w
      rcases arc.mp ab with ab | ⟨h1, h2⟩
      · rcases arc.mp ba with ba | ⟨h3, h4⟩
        · exact digonfree free (by omega) am bm ab ba
        · rw [h4, h3] at ab
          exact xe ab
      · rcases arc.mp ba with ba | ⟨h3, h4⟩
        · rw [h2, h1] at ba
          exact xe ba
        · exact ex (h3.symm.trans h2)
    · obtain ⟨b, c, bm, cm, am, ab, bc, ca⟩ := walk_three w
      rcases arc.mp ab with ab | ⟨h1, h2⟩
      · rcases arc.mp bc with bc | ⟨h3, h4⟩
        · rcases arc.mp ca with ca | ⟨h5, h6⟩
          · exact no_triangle free cut am bm cm ab bc ca
          · rw [h6] at ab
            rw [h5] at bc
            exact none b (mem_outN.mpr ⟨bm, ab⟩) bc
        · rcases arc.mp ca with ca | ⟨h5, h6⟩
          · rw [h4] at ca
            rw [h3] at ab
            exact none a (mem_outN.mpr ⟨am, ca⟩) ab
          · exact ex (h5.symm.trans h4)
      · rcases arc.mp bc with bc | ⟨h3, h4⟩
        · rw [h2] at bc
          rcases arc.mp ca with ca | ⟨h5, h6⟩
          · rw [h1] at ca
            exact none c (mem_outN.mpr ⟨cm, bc⟩) ca
          · exact ex (h1.symm.trans h6)
        · exact ex (h3.symm.trans h2)
  have outsub (v : ℕ) : outN D U v ⊆ outN G U v := fun z hz =>
    mem_outN.mpr ⟨outN_subset hz, old (mem_outN.mp hz).2⟩
  have insub (v : ℕ) : inN D U v ⊆ inN G U v := fun z hz =>
    mem_inN.mpr ⟨(mem_inN.mp hz).1, old (mem_inN.mp hz).2⟩
  have pos : 1 ≤ t := by omega
  refine no_out_short freeG le_rfl room pos xm ?_ ?_ ?_
  · intro v vm
    by_cases vx : v = x
    · subst vx
      have sub : insert e (inN D U v) ⊆ inN G U v := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inN.mpr ⟨em, arc.mpr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact insub v hz
      have ne : e ∉ inN D U v := fun h => e_x (mem_inN.mp h).2
      have c := card_le_card sub
      rw [card_insert_of_notMem ne, balanced v vm] at c
      omega
    · exact ((carrier.other v vm vx).trans_eq (balanced v vm).symm).trans
        (card_le_card (insub v))
  · intro v vm vx
    exact (carrier.other v vm vx).trans (card_le_card (outsub v))
  · have := card_le_card (outsub x)
    omega

/-- **Every outside label points to a parent**, the mirror. -/
theorem outside_has_parent {D U q t x e} (carrier : OneShortCarrier D U q t x) (cut : 3 ≤ q)
    (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card) (room : U.card ≤ 3*t)
    (heads : (outN D U x).card + 1 = t)
    (em : e ∈ U) (ex : e ≠ x) (xe : D x e ≠ true) (e_x : D e x ≠ true) :
    ∃ p ∈ inN D U x, D e p = true :=
  outside_has_head (D := fun i j => D j i)
    ⟨carrier.free.reverse, carrier.marked,
      fun v hv ne => (carrier.other v hv ne).trans_eq (balanced v hv).symm, carrier.remaining⟩
    cut (fun v hv => (balanced v hv).symm) room
    (by
      have := balanced x carrier.marked
      change (inN D U x).card + 1 = t
      omega) em ex e_x xe

#print axioms outside_has_head
#print axioms outside_has_parent

end LeanCH.BR.FragmentScoreEquality
