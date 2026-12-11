import checkpoints.direct_capstone.DirectCH.SeymourExpansion

/-! # Short walks and two-parent expansion in the direct capstone

An auxiliary edge may represent a walk of variable length. A potential
keeps the total length within the original cutoff on closed walks.
The second part combines the cutoff-three result with proper-child
induction on the original vertices of a least counterexample.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
open SeymourDeletion

noncomputable section

/-- A walk representation of E in D transfers freeness at q to freeness
at m. Steps of length zero are allowed only in increasing potential order,
so a nonempty closed walk always projects to a nonempty closed walk. -/
theorem isQFree_of_walk_projection {V W : Type*} {D : V → V → Prop} {E : W → W → Prop}
    {q m : ℕ} (hm : 0 < m) (hf : IsQFree D q) (f : W → V) (p : W → ℕ)
    (hstep : ∀ x y, E x y → ∃ d : ℕ, hasWalk D d (f x) (f y) ∧
      m * d + p x ≤ q + p y ∧ (d = 0 → p x < p y)) : IsQFree E m := by
  have project (k : ℕ) (x y : W) (w : hasWalk E k x y) :
      ∃ d : ℕ, hasWalk D d (f x) (f y) ∧ m * d + p x ≤ k * q + p y ∧
        (d = 0 → p x ≤ p y) ∧ (d = 0 → 0 < k → p x < p y) := by
    induction k generalizing x with
    | zero =>
      change x = y at w
      subst y
      exact ⟨0, rfl, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨z, hxz, hzy⟩ := w
      obtain ⟨a, ha, hpa, hza⟩ := hstep x z hxz
      obtain ⟨b, hb, hpb, hzb, _⟩ := ih z hzy
      refine ⟨a + b, hasWalk_append ha hb, ?_, ?_, ?_⟩
      · rw [Nat.mul_add, Nat.succ_mul]; omega
      · omega
      · omega
  intro k hk hk' x hx
  obtain ⟨d, hw, hd, _, hpos⟩ := project k x x hx
  have hle : m * d ≤ m * q := (Nat.le_of_add_le_add_right hd).trans (Nat.mul_le_mul_right q hk')
  exact hf d (by omega) (Nat.le_of_mul_le_mul_left hle hm) (f x) hw

/-- A certificate for a short cycle in the original graph. Both the order
and the degree in the hypotheses refer to the auxiliary vertex set W. -/
theorem short_cycle_of_walk_projection {G : CH.Digraph} {n q : ℕ}
    (hloop : CH.Loopless G n) {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (E : W → W → Prop) [DecidableRel E] (f : W → Fin n) (p : W → ℕ)
    (hstep : ∀ x y, E x y → ∃ d : ℕ, hasWalk (chAdj G n) d (f x) (f y) ∧
      3 * d + p x ≤ q + p y ∧ (d = 0 → p x < p y))
    {s : ℕ} (hs : 0 < s) (ho : ∀ i, s ≤ (outN E i).card) (hw : Fintype.card W ≤ 3 * s)
    (hd : (∑ i, (s - (inN E i).card)) < 4 + 2 * (3 * s - Fintype.card W)) : CH.HasDirectedCycleAtMost G n q := by
  by_contra hno
  have he := isQFree_of_walk_projection (by decide : 0 < 3)
    (ch_noCycle_to_isQFree hloop hno) f p hstep
  exact hd.not_ge (total_deficit_bound he hs ho hw)

/-- Literal CH with its original ceiling cutoff whenever n ≤ 3r and
fewer than 4 + 2(3r − n) units of indegree are missing in total. -/
theorem literal_CH3_of_total_deficit {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hd : (∑ i, (r - (inN (chAdj G n) i).card)) < 4 + 2 * (3 * r - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply short_cycle_of_walk_projection hloop (chAdj G n) id (fun _ => 0) _
    hr (ch_minOutdeg_to_finset_card hmin) (by simpa using hnr) (by simpa using hd)
  intro x y hxy
  exact ⟨1, ⟨y, hxy, rfl⟩, by omega, by omega⟩

/-- A positive-radius ball relation at arbitrary cutoff. -/
def reaches {V : Type*} [Fintype V] (D : V → V → Prop) (k : ℕ) (i j : V) : Prop :=
  j ∈ outBall D k i

theorem isQFree_reaches {V : Type*} [Fintype V] {D : V → V → Prop} {q k m : ℕ}
    (hf : IsQFree D q) (hm : 0 < m) (hkm : m * k ≤ q) : IsQFree (reaches D k) m := by
  apply isQFree_of_walk_projection hm hf id (fun _ => 0)
  intro x y hxy
  classical
  obtain ⟨_, d, hd, hdk, hw⟩ := mem_filter.mp (show y ∈ outBall D k x from hxy)
  exact ⟨d, hw, by simpa using (Nat.mul_le_mul_left m hdk).trans hkm, by omega⟩

/-- All cutoffs, all radii with 3k ≤ q. An incoming ball counts its actual
sources, so no assumption about uniform path multiplicity is needed. -/
theorem ball_deficit_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} {q k s : ℕ} (hf : IsQFree D q) (hkm : 3 * k ≤ q)
    (hs : 0 < s) (ho : ∀ i, s ≤ (outBall D k i).card) (hn : Fintype.card V ≤ 3 * s) :
    let _ := Classical.decRel (reaches D k)
    4 + 2 * (3 * s - Fintype.card V) ≤ ∑ i, (s - (inN (reaches D k) i).card) := by
  classical
  dsimp only
  apply total_deficit_bound (isQFree_reaches hf (by decide : 0 < 3) hkm) hs _ hn
  intro i
  have eq : outN (reaches D k) i = outBall D k i := by ext j; simp [mem_outN, reaches]
  rw [eq]
  exact ho i

namespace LeastLiteralCHCounterexample

/-- Apply the reverse smaller-order hypothesis on the complement. The very
same vertex j pays for both the order of K and its excess indegree. -/
theorem incoming_cut {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (K : Finset (Fin n)) (hK : K.Nonempty) (hne : K ≠ univ) :
    ∃ j ∉ K, K.card + q * (inN O.adj j).card <
      n + q * (inN O.adj j ∩ K).card := by
  have ht : K.card + Kᶜ.card = n := by
    simp
  have he : Kᶜ.Nonempty := by
    by_contra h
    exact hne (eq_univ_iff_forall.mpr fun i =>
      Classical.byContradiction fun hi => h ⟨i, mem_compl.mpr hi⟩)
  obtain ⟨j, hj, h⟩ := O.hchild_rev O.adj O.hfree Kᶜ he
    (by have := card_pos.mpr hK; omega)
  have eq : (inN O.adj j ∩ K).card + (inN O.adj j ∩ Kᶜ).card = (inN O.adj j).card := by
    rw [show inN O.adj j ∩ Kᶜ = inN O.adj j \ K by ext; simp]
    exact card_inter_add_card_sdiff _ _
  refine ⟨j, mem_compl.mp hj, ?_⟩
  rw [← eq, Nat.mul_add]
  omega

/-- Expansion starting at any proper set containing the low vertices.
The size condition becomes automatic at cutoff three, even for two seeds. -/
theorem extend_low_set {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (K : Finset (Fin n)) (hsub : low O.adj r ⊆ K) (hne : K ≠ univ)
    (hstart : q = 3 ∨ n ≤ q * (r - 1) + K.card) :
    ∃ j ∉ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ O.adj a j ∧ O.adj b j := by
  rcases hstart with rfl | hstart
  · let : Nonempty (Fin n) := ⟨⟨0, O.hn⟩⟩
    obtain ⟨j, hj, _, h⟩ := extend_from_low O.hfree O.hr O.hdeg
      (by simpa using O.hnq) K hsub hne
    exact ⟨j, hj, h⟩
  have hK : K.Nonempty := card_pos.mp (by have := O.order_pinched.1; omega)
  obtain ⟨j, hj, h⟩ := O.incoming_cut K hK hne
  have hi : r ≤ (inN O.adj j).card := le_of_not_gt fun h => hj (hsub (mem_low.mpr h))
  have hcount : 1 < (inN O.adj j ∩ K).card := by
    by_contra! hle
    have := Nat.mul_le_mul_left q hle
    have := Nat.mul_le_mul_left q hi
    have he : q * (r - 1) + q = q * r := by
      rw [← Nat.mul_succ, show (r - 1).succ = r by have := O.hr; omega]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hcount
  exact ⟨j, hj, a, (mem_inter.mp ha).2, b, (mem_inter.mp hb).2, hab,
    mem_inN.mp (mem_inter.mp ha).1, mem_inN.mp (mem_inter.mp hb).1⟩

/-- Induction on vertices of an obstruction. A property of the seeds that is
preserved at every common successor of two distinct marked vertices propagates
to every vertex. In particular at q = 3 the low vertices themselves suffice. -/
theorem two_parent_induction {q r n : ℕ} (O : LeastLiteralCHCounterexample q r n)
    (K : Finset (Fin n)) (hsub : low O.adj r ⊆ K)
    (hstart : q = 3 ∨ n ≤ q * (r - 1) + K.card)
    (P : Fin n → Prop) (hbase : ∀ i ∈ K, P i)
    (step : ∀ a b j, a ≠ b → O.adj a j → O.adj b j → P a → P b → P j) :
    ∀ j, P j := by
  classical
  let S := univ.filter P
  have mem (j) : j ∈ S ↔ P j := by simp [S]
  have ks : K ⊆ S := fun i hi => (mem i).mpr (hbase i hi)
  intro j
  by_contra bad
  have hne : S ≠ univ := fun h => bad ((mem j).mp (h ▸ mem_univ j))
  obtain ⟨v, hv, a, ha, b, hb, hab, hav, hbv⟩ := O.extend_low_set S (hsub.trans ks) hne
    (by have := card_le_card ks; omega)
  exact hv ((mem v).mpr (step a b v hab hav hbv ((mem a).mp ha) ((mem b).mp hb)))

/-- The obstruction actually extracted by the direct root has the deficit
bound on both the completion and the original out-regular trimming. -/
theorem deficit_q3 {r n : ℕ} (O : LeastLiteralCHCounterexample 3 r n) :
    4 + 2 * (3 * r - n) ≤ ∑ i, (r - (inN O.adj i).card) ∧
    4 + 2 * (3 * r - n) ≤ ∑ i, (r - (inN O.adjTrim i).card) := by
  let : Nonempty (Fin n) := ⟨⟨0, O.hn⟩⟩
  have hn : Fintype.card (Fin n) ≤ 3 * r := by simpa using O.hnq
  constructor
  · simpa only [Fintype.card_fin] using total_deficit_bound O.hfree O.hr O.hdeg hn
  · simpa only [Fintype.card_fin] using total_deficit_bound (isQFree_mono O.hsub O.hfree)
      O.hr (fun i => (O.hreg_trim i).ge) hn

end LeastLiteralCHCounterexample

end

end LeanCH.DirectCapstone
