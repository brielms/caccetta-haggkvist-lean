import checkpoints.shen_extension.WeightedSeymourWitness
import checkpoints.shen_extension.FlatDeletionBank

namespace LeanCH.BR.FragmentScoreEquality
open Finset BRq2 BRq3 BR45 BRsGen ShenSeymour BypassBankReplay

/-- The two witnesses for a head of the marked vertex are tight parents
on the original carrier and see that same head at different distances
after the marked vertex is erased. -/
structure MixedParentColumns (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop where
  column : ∀ h ∈ outN D U x, ∃ a ∈ inN D U x, ∃ b ∈ inN D U x,
    a ≠ b ∧ (outN D U a).card = t ∧ (outN D U b).card = t ∧
    D a h = true ∧ h ∈ second D (U.erase x) b

theorem mixed_parent_columns {D U q t x} (carrier : OneShortCarrier D U q t x)
    (cut : 3 ≤ q) (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card)
    (room : U.card ≤ 3 * t) : MixedParentColumns D U t x := by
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
  refine ⟨fun h hm => ?_⟩
  have hx := carrier.marked
  have hw : h ∈ W := mem_erase.mpr ⟨fun eq =>
    loopfree carrier.free (by omega) hx (eq ▸ (mem_outN.mp hm).2), outN_subset hm⟩
  have cover (v : ℕ) (vm : v ∈ W) (tie : (second D W v).card = (outN D W v).card) :
      h ∈ outN D W v ∨ h ∈ second D W v := by
    obtain ⟨parent, _, same⟩ := row v vm tie
    by_cases hit : D v h = true
    · exact Or.inl (mem_outN.mpr ⟨hw, hit⟩)
    right
    rw [same]
    refine mem_sdiff.mpr ⟨ball_step (ball_of_adj hx (mem_inN.mp parent).2)
      (outN_subset hm) (mem_outN.mp hm).2, ?_⟩
    intro short
    rcases (mem_ball_one (mem_of_mem_erase vm)).mp short with eq | edge
    · exact digonfree carrier.free (by omega) hx (outN_subset hm) (mem_outN.mp hm).2
        (eq.symm ▸ (mem_inN.mp parent).2)
    · exact hit (mem_outN.mp edge).2
  obtain ⟨⟨a, am, atie, ah⟩, ⟨b, bm, btie, bh⟩⟩ :=
    tie_column (carrier.free.mono_set (erase_subset x U)) (by omega) ⟨h, hw⟩ bounded cover
  obtain ⟨ap, ad, _⟩ := row a am atie
  obtain ⟨bp, bd, _⟩ := row b bm btie
  exact ⟨a, ap, b, bp, fun eq => (mem_filter.mp bh).2.2.1 (eq ▸ (mem_outN.mp ah).2),
    ad, bd, (mem_outN.mp ah).2, bh⟩

@[aesop safe forward (immediate := [cell, flat, carrier]) (rule_sets := [CHGraphFamilies])]
theorem columns_on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x) :
    MixedParentColumns X.D (X.V \ m.bank) (r-1) m.x :=
  mixed_parent_columns carrier (by rw [flat.cutoff_eq]) flat.balanced (room_of_bank cell flat.cutoff_eq)

#print axioms mixed_parent_columns
#print axioms columns_on_bank

/-- Two tight parent rows have incomparable neighborhoods even after restricting
the columns to the marked vertex's tight heads. -/
def CrossedTightParents (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  let P := (inN D U x).filter (fun v => (outN D U v).card = t)
  let H := (outN D U x).filter (fun v => (outN D U v).card = t)
  ∃ a ∈ P, ∃ b ∈ P, ∃ h ∈ H, ∃ k ∈ H,
    D a h = true ∧ D b h ≠ true ∧ D b k = true ∧ D a k ≠ true

theorem crossed_tight_parents {D U q t x} (carrier : OneShortCarrier D U q t x)
    (cut : 3 ≤ q) (balanced : ∀ v ∈ U, (inN D U v).card = (outN D U v).card)
    (room : U.card ≤ 3 * t) (live : (outN D U x).Nonempty) : CrossedTightParents D U t x := by
  classical
  let E : CH.Digraph := fun i j => D j i
  have reverse : OneShortCarrier E U q t x :=
    ⟨carrier.free.reverse, carrier.marked, fun v hv ne =>
      (carrier.other v hv ne).trans_eq (balanced v hv).symm, carrier.remaining⟩
  have back := mixed_parent_columns reverse cut (fun v hv => (balanced v hv).symm) room
  have fwd := mixed_parent_columns carrier cut balanced room
  let P := (inN D U x).filter (fun v => (outN D U v).card = t)
  let H := (outN D U x).filter (fun v => (outN D U v).card = t)
  obtain ⟨z, hz⟩ := live
  obtain ⟨p, pm, _, _, _, pd, _⟩ := fwd.column z hz
  have plive : P.Nonempty := ⟨p, mem_filter.mpr ⟨pm, pd⟩⟩
  obtain ⟨a, am, maximal⟩ := P.exists_max_image (fun p => (outN D H p).card) plive
  obtain ⟨_, _, k, km, _, _, kd, _, miss⟩ := back.column a (mem_filter.mp am).1
  have khead : k ∈ outN D U x := km
  have kh : k ∈ H := mem_filter.mpr ⟨khead, (balanced k (outN_subset khead)).symm.trans kd⟩
  have ak : D a k ≠ true := (mem_filter.mp miss).2.2.1
  obtain ⟨b, bp, _, _, _, bd, _, bk, _⟩ := fwd.column k khead
  have bm : b ∈ P := mem_filter.mpr ⟨bp, bd⟩
  have different : ¬ outN D H a ⊆ outN D H b := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (maximal b bm)
    exact ak (mem_outN.mp (eq ▸ (mem_outN.mpr ⟨kh, bk⟩ : k ∈ outN D H b))).2
  obtain ⟨h, ah, bh⟩ := not_subset.mp different
  have hh := outN_subset ah
  exact ⟨a, am, b, bm, h, hh, k, kh, (mem_outN.mp ah).2,
    fun e => bh (mem_outN.mpr ⟨hh, e⟩), bk, ak⟩

@[aesop safe forward (immediate := [cell, flat, carrier, rank]) (rule_sets := [CHGraphFamilies])]
theorem crossed_on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x) (rank : 3 ≤ r) :
    CrossedTightParents X.D (X.V \ m.bank) (r-1) m.x :=
  crossed_tight_parents carrier (by rw [flat.cutoff_eq]) flat.balanced
    (room_of_bank cell flat.cutoff_eq) (card_pos.mp (by have := cell.deficit; omega))

#print axioms crossed_tight_parents
#print axioms crossed_on_bank

/-- Inclusion-comparability of the tight parent rows on the tight heads. -/
def NestedTightParents (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  let P := (inN D U x).filter (fun v => (outN D U v).card = t)
  let H := (outN D U x).filter (fun v => (outN D U v).card = t)
  ∀ a ∈ P, ∀ b ∈ P, outN D H a ⊆ outN D H b ∨ outN D H b ⊆ outN D H a

@[aesop safe forward (immediate := [cross]) (rule_sets := [CHGraphFamilies])]
theorem excludes_nested {D U t x} (cross : CrossedTightParents D U t x) :
    ¬ NestedTightParents D U t x := by
  obtain ⟨a, am, b, bm, h, hm, k, km, ah, bh, bk, ak⟩ := cross
  intro nested
  rcases nested a am b bm with ab | ba
  · exact bh (mem_outN.mp (ab (mem_outN.mpr ⟨hm, ah⟩))).2
  · exact ak (mem_outN.mp (ba (mem_outN.mpr ⟨km, bk⟩))).2

#print axioms excludes_nested
end LeanCH.BR.FragmentScoreEquality
