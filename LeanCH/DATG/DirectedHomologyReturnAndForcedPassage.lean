import LeanCH.DATG.Core

/-! # Shortcut cochains, forced passage, even returns and channel entropy

The score uses the full diagonal and arbitrary nonnegative vertex masses.
-/

open Finset

namespace DATG.Capstone

/-- Weighted binary CH for a fixed graph. -/
def WeightedBinCH (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
    ∃ i, w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j ≤ ∑ j, w j

/-! ## Positive cochains and greedy windows (DATG 1, 6 and 13) -/

section ShortcutFields

variable {n q : ℕ} {D : OrientedDigraph n}

/-- Only values through index `k` matter. -/
def ShortcutWalk (D : OrientedDigraph n) (k : ℕ) (p : ℕ → Fin n) : Prop :=
  ∀ i < k, D.adj (p i) (p (i+1)) = true

/-- A bypass and its one-edge shortcut. -/
def ArcBypass (q : ℕ) (D : OrientedDigraph n) (k : ℕ) (p : ℕ → Fin n) : Prop :=
  2 ≤ k ∧ k ≤ q ∧ ShortcutWalk D k p ∧ D.adj (p 0) (p k) = true

/-- The positive cone with all shortcut inequalities through length `q`. -/
def HasSuperadditiveArcField (q : ℕ) (D : OrientedDigraph n)
    (α : Fin n → Fin n → ℝ) : Prop :=
  (∀ x y, D.adj x y = true → 0 < α x y) ∧
  ∀ k p, ArcBypass q D k p → (∑ i ∈ range k, α (p i) (p (i+1))) ≤ α (p 0) (p k)

/-- Closure on bypasses together with the GLMY diamond equations. -/
def PositiveShortcutCochain (q : ℕ) (D : OrientedDigraph n)
    (α : Fin n → Fin n → ℝ) : Prop :=
  (∀ x y, D.adj x y = true → 0 < α x y) ∧
  (∀ k p, ArcBypass q D k p → (∑ i ∈ range k, α (p i) (p (i+1))) = α (p 0) (p k)) ∧
  ∀ x y z u, D.adj x y = true → D.adj y z = true → D.adj x u = true →
    D.adj u z = true → α x y + α y z = α x u + α u z

/-- Every bypass edge precedes its shortcut. -/
def allArcPrecedence (q : ℕ) (D : OrientedDigraph n) (a e : Fin n × Fin n) : Prop :=
  ∃ k p, ArcBypass q D k p ∧ ∃ i < k, a = (p i, p (i+1)) ∧ e = (p 0, p k)

/-- Exponentiate the topological rank given by counting strict predecessors. -/
theorem acyclicPrecedence_arcField
    (ha : ∀ e, ¬ Relation.TransGen (allArcPrecedence q D) e e) :
    ∃ α, HasSuperadditiveArcField q D α := by
  classical
  let R := allArcPrecedence q D
  let pred (e) := univ.filter fun a => Relation.TransGen R a e
  let r (e) := (pred e).card
  have hr : ∀ a e, R a e → r a < r e := by
    intro a e hae
    apply card_lt_card
    refine ⟨fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.tail hae⟩, ?_⟩
    exact fun h => ha a (mem_filter.mp (h (mem_filter.mpr
      ⟨mem_univ a, Relation.TransGen.single hae⟩))).2
  let b : ℝ := q + 1
  have hb : 1 ≤ b := by unfold b; simp
  refine ⟨fun x y => b ^ r (x,y), fun _ _ _ => pow_pos (by linarith) _, ?_⟩
  intro k p h
  let t := r (p 0, p k) - 1
  have hi (i) (hi : i < k) : r (p i, p (i+1)) < r (p 0, p k) :=
    hr _ _ ⟨k, p, h, i, hi, rfl, rfl⟩
  have h0 := hi 0 (by have := h.1; omega)
  have ht : t + 1 = r (p 0, p k) := by unfold t; omega
  have hk : (k : ℝ) ≤ q := by exact_mod_cast h.2.1
  calc
    _ ≤ ∑ _i ∈ range k, b ^ t := sum_le_sum fun i hi' =>
      pow_le_pow_right₀ hb (by have := hi i (mem_range.mp hi'); omega)
    _ = (k : ℝ) * b ^ t := by simp
    _ ≤ b * b ^ t := mul_le_mul_of_nonneg_right (by unfold b; linarith) (pow_nonneg (by linarith) _)
    _ = _ := by rw [← pow_succ', ht]

/-- A rooted walk window, including disjointness and the omitted column. -/
def GoodQWindow (q : ℕ) (D : OrientedDigraph n) (r : Fin n) (p : ℕ → Fin n) : Prop :=
  p 0 = r ∧ ShortcutWalk D (q-1) p ∧ Set.InjOn p (range q) ∧
  (∀ i < q, r ∉ D.outNbrs (p i)) ∧
  (∀ i j, i < j → j < q → Disjoint (D.outNbrs (p i)) (D.outNbrs (p j)))

private lemma shortcut_segment {p : ℕ → Fin n} {k : ℕ} (hp : ShortcutWalk D k p)
    (i d : ℕ) (h : i + d ≤ k) : D.hasWalk d (p i) (p (i+d)) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [show i + d.succ = i + 1 + d by omega]
    exact ⟨_, hp i (by omega), ih _ (by omega)⟩

private lemma shortcut_distinct {p : ℕ → Fin n} (hp : ShortcutWalk D q p)
    (hf : ¬ D.hasDirectedCycleLe q) : Set.InjOn p (range q) := by
  have hne (i j : ℕ) (hij : i < j) (hj : j < q) (he : p i = p j) : False := by
    have h := shortcut_segment hp i (j-i) (by omega)
    rw [Nat.add_sub_of_le hij.le, ← he] at h
    exact hf ⟨_, by omega, by omega, _, h⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (hne i j h (mem_range.mp hj) he).elim
  · exact h
  · exact (hne j i h (mem_range.mp hi) he.symm).elim

private lemma shortcut_extend {p : ℕ → Fin n} {i j : ℕ} {z : Fin n}
    (hp : ShortcutWalk D q p) (hij : i ≤ j) (hj : j < q) (hz : D.adj (p j) z = true) :
    ∃ u, ShortcutWalk D (j-i+1) u ∧ u (j-i+1) = z ∧ ∀ t ≤ j-i, u t = p (i+t) := by
  refine ⟨fun t => if t ≤ j-i then p (i+t) else z, ?_, by simp, fun t ht => ite_eq_left ht⟩
  intro t ht
  by_cases h : t = j-i
  · subst t
    simpa [Nat.add_sub_of_le hij] using hz
  · simp only [ite_eq_left (show t ≤ j-i by omega), ite_eq_left (show t+1 ≤ j-i by omega)]
    exact hp (i+t) (by omega)

private lemma shortcut_avoid {p : ℕ → Fin n} (hp : ShortcutWalk D q p)
    (hf : ¬ D.hasDirectedCycleLe q) {j : ℕ} (hj : j < q) : p 0 ∉ D.outNbrs (p j) := by
  intro h
  obtain ⟨u, hu, he, hu0⟩ := shortcut_extend hp (Nat.zero_le j) hj (mem_filter.mp h).2
  have hw := shortcut_segment hu 0 (j-0+1) (by omega)
  rw [zero_add, he, hu0 0 (by omega), zero_add] at hw
  exact hf ⟨_, by omega, by omega, _, hw⟩

/-- A single maximum-arc selector works at all roots. -/
theorem superadditive_goodQWindow {α : Fin n → Fin n → ℝ}
    (ha : HasSuperadditiveArcField q D α) (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ x, (D.outNbrs x).Nonempty) :
    ∃ s : Fin n → Fin n, (∀ x, s x ∈ D.outNbrs x ∧
      ∀ y ∈ D.outNbrs x, α x y ≤ α x (s x)) ∧
      ∀ r, GoodQWindow q D r (fun i => s^[i] r) := by
  choose s hmem hmax using fun x => exists_max_image _ (α x) (hs x)
  refine ⟨s, fun x => ⟨hmem x, hmax x⟩, fun r => ?_⟩
  let p := fun i : ℕ => s^[i] r
  have step (i : ℕ) : p (i+1) = s (p i) := Function.iterate_succ_apply' s i r
  have hp : ShortcutWalk D q p := fun i _ => by
    rw [step]; exact (mem_filter.mp (hmem _)).2
  refine ⟨rfl, fun i hi => hp i (by omega), shortcut_distinct hp hf,
    fun _ h => shortcut_avoid hp hf h, ?_⟩
  intro i j hij hj
  refine disjoint_left.mpr fun z hi hz => ?_
  obtain ⟨u, hu, he, hpre⟩ := shortcut_extend hp hij.le hj (mem_filter.mp hz).2
  have h0 : u 0 = p i := hpre 0 (by omega)
  have h1 : u 1 = s (p i) := (hpre 1 (by omega)).trans (step i)
  have hle := ha.2 _ u ⟨by omega, by omega, hu, by rw [h0, he]; exact (mem_filter.mp hi).2⟩
  rw [h0, he, sum_range_succ'] at hle
  have hpos : 0 < ∑ k ∈ range (j-i), α (u (k+1)) (u (k+1+1)) :=
    sum_pos (fun k hk => ha.1 _ _ (hu _ (by have := mem_range.mp hk; omega)))
      ⟨0, mem_range.mpr (by omega)⟩
  rw [h0, h1] at hle
  exact (not_lt_of_ge (hmax _ _ hi)) (lt_of_lt_of_le (lt_add_of_pos_left _ hpos) hle)

/-- Strict increase along every precedence edge excludes cyclic chains. -/
theorem HasSuperadditiveArcField.acyclic {α : Fin n → Fin n → ℝ}
    (ha : HasSuperadditiveArcField q D α) (e : Fin n × Fin n) :
    ¬ Relation.TransGen (allArcPrecedence q D) e e := by
  have step {a b} (h : allArcPrecedence q D a b) : α a.1 a.2 < α b.1 b.2 := by
    obtain ⟨k, p, hb, i, hi, rfl, rfl⟩ := h
    let f (j : ℕ) := α (p j) (p (j+1))
    have hn : ((range k).erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_range.mpr hi), card_range]
      have := hb.1
      omega
    have hp : 0 < ∑ j ∈ (range k).erase i, f j :=
      sum_pos (fun j hj => ha.1 _ _ (hb.2.2.1 j (mem_range.mp (mem_of_mem_erase hj)))) hn
    rw [sum_erase_eq_sub (mem_range.mpr hi)] at hp
    exact (sub_pos.mp hp).trans_le (ha.2 _ _ hb)
  have inc {a b} (h : Relation.TransGen (allArcPrecedence q D) a b) :
      α a.1 a.2 < α b.1 b.2 := by
    induction h with
    | single h => exact step h
    | tail _ h ih => exact ih.trans (step h)
  exact fun h => (lt_irrefl _) (inc h)

theorem PositiveShortcutCochain.arcField {α : Fin n → Fin n → ℝ}
    (h : PositiveShortcutCochain q D α) : HasSuperadditiveArcField q D α :=
  ⟨h.1, fun k p hp => (h.2.1 k p hp).le⟩

end ShortcutFields

section WindowBounds

variable {n q : ℕ} {D : OrientedDigraph n}

/-- Packing variant with a prescribed omitted column. The first tail may vary. -/
def HasOmittingWindow (q : ℕ) (D : OrientedDigraph n) (S : Finset (Fin n)) (r : Fin n) : Prop :=
  ∃ p : ℕ → Fin n, ShortcutWalk D (q-1) p ∧ Set.InjOn p (range q) ∧
    (∀ i < q, p i ∈ S ∧ r ∉ D.outNbrs (p i)) ∧
    ∀ i j, i < j → j < q → ∀ z ∈ S, z ∈ D.outNbrs (p i) → z ∉ D.outNbrs (p j)

/-- Sum the selected scores at a maximum-mass anchor, with a separate sink case. -/
theorem omittingWindow_weightedBinCH (hn : 0 < n) (hq : 2 ≤ q)
    (h : (∀ x, (D.outNbrs x).Nonempty) → ∀ r, HasOmittingWindow q D univ r) :
    WeightedBinCH q D := by
  intro w hw
  by_cases hs : ∀ x, (D.outNbrs x).Nonempty
  · obtain ⟨r, _, hr⟩ := univ.exists_max_image w ⟨⟨0, hn⟩, mem_univ _⟩
    obtain ⟨p, _, _, hm, hd⟩ := h hs r
    let U := (range q).biUnion fun i => D.outNbrs (p i)
    have hsub : U ⊆ univ.erase r := by
      intro z hz
      obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨fun he => (hm i (mem_range.mp hi)).2 (he ▸ hz), mem_univ _⟩
    have hdis : Set.PairwiseDisjoint (↑(range q) : Set ℕ) (fun i => D.outNbrs (p i)) := by
      intro i hi j hj hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact disjoint_left.mpr fun z => hd i j hij (mem_range.mp hj) z (mem_univ _)
      · exact (disjoint_left.mpr fun z => hd j i hji (mem_range.mp hi) z (mem_univ _)).symm
    have hu := sum_le_sum_of_subset_of_nonneg hsub (f := w) (fun i _ _ => hw i)
    unfold U at hu
    rw [sum_biUnion hdis, sum_erase_eq_sub (mem_univ _)] at hu
    by_contra! bad
    have hlt := sum_lt_sum_of_nonempty (s := range q) ⟨0, mem_range.mpr (by omega)⟩
      fun i _ => (bad (p i)).trans_le (add_le_add (hr (p i) (mem_univ _)) le_rfl)
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul] at hlt
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)]
  · push Not at hs
    obtain ⟨v, hv⟩ := hs
    exact ⟨v, by simpa [hv] using
      (single_le_sum (f := w) (fun i _ => hw i) (mem_univ v))⟩

theorem superadditive_weightedBinCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) {α : Fin n → Fin n → ℝ}
    (ha : HasSuperadditiveArcField q D α) : WeightedBinCH q D := by
  apply omittingWindow_weightedBinCH hn hq
  intro hs r
  obtain ⟨s, _, hw⟩ := superadditive_goodQWindow ha hf hs
  obtain ⟨_, hp, hi, hm, hd⟩ := hw r
  exact ⟨_, hp, hi, fun i h => ⟨mem_univ _, hm i h⟩,
    fun i j hij hj _ _ h => disjoint_left.mp (hd i j hij hj) h⟩

theorem shortcutCochain_weightedBinCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) {α : Fin n → Fin n → ℝ}
    (ha : PositiveShortcutCochain q D α) : WeightedBinCH q D :=
  superadditive_weightedBinCH hn hq hf ha.arcField

theorem acyclicPrecedence_weightedBinCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (ha : ∀ e, ¬ Relation.TransGen (allArcPrecedence q D) e e) :
    WeightedBinCH q D := by
  obtain ⟨_, h⟩ := acyclicPrecedence_arcField ha
  exact superadditive_weightedBinCH hn hq hf h

/-- Unit masses recover the extra vertex in the literal all-cutoff bound. -/
theorem WeightedBinCH.degree_bound (h : WeightedBinCH q D) {d : ℕ}
    (hd : ∀ x, d ≤ D.outDeg x) : q * d + 1 ≤ n := by
  obtain ⟨x, hx⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hx
  have he : 1 + q * D.outDeg x ≤ n := by unfold OrientedDigraph.outDeg; exact_mod_cast hx
  rw [add_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd x)) _).trans he

theorem HasSuperadditiveArcField.degree_bound {α : Fin n → Fin n → ℝ}
    (ha : HasSuperadditiveArcField q D α) (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) {d : ℕ} (hd : ∀ x, d ≤ D.outDeg x) :
    q * d + 1 ≤ n :=
  (superadditive_weightedBinCH hn hq hf ha).degree_bound hd

end WindowBounds

/-! ## Unique local geodesics (DATG 13, Theorem 6.1) -/

section LocalGeodesics

variable {n q : ℕ} {D : OrientedDigraph n}

/-- With no short returns, local geodesicity amounts to the absence
of a chord spanning two steps. Such walks must be shortest and unique. -/
def UniqueLocalGeodesics (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ k ≤ q, ∀ p, ShortcutWalk D k p →
    (∀ i, i + 2 ≤ k → D.adj (p i) (p (i + 2)) ≠ true) →
    (∀ m, D.hasWalk m (p 0) (p k) → k ≤ m) ∧
    ∀ u, ShortcutWalk D k u → u 0 = p 0 → u k = p k → ∀ t ≤ k, u t = p t

private lemma localGeo_middle (hq : 2 ≤ q) (hg : UniqueLocalGeodesics q D)
    {x y u z : Fin n} (hxy : D.adj x y = true) (hyz : D.adj y z = true)
    (hxu : D.adj x u = true) (huz : D.adj u z = true) (h : D.adj x z ≠ true) :
    y = u := by
  let p (v : Fin n) (t : ℕ) := if t = 0 then x else if t = 1 then v else z
  have hw (v) (hv : D.adj x v = true) (hv' : D.adj v z = true) :
      ShortcutWalk D 2 (p v) := by
    intro i hi
    interval_cases i
    · exact hv
    · exact hv'
  have hl : ∀ i, i + 2 ≤ 2 → D.adj (p u i) (p u (i + 2)) ≠ true := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  exact (hg 2 hq (p u) (hw u hxu huz) hl).2 (p y) (hw y hxy hyz) rfl rfl 1 (by omega)

/-- A bypass must already have a common successor of its first two
vertices among its vertices. Delete a later two-step chord and recurse. -/
private lemma localGeo_bypass (hg : UniqueLocalGeodesics q D)
    {S : Finset (Fin n)} {k : ℕ} {p : ℕ → Fin n}
    (hb : ArcBypass q D k p) (hm : ∀ t ≤ k, p t ∈ S) :
    ∃ v ∈ S, D.adj (p 0) v = true ∧ D.adj (p 1) v = true := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    obtain ⟨hk, hq, hw, ha⟩ := hb
    have hex : ∃ i, i + 2 ≤ k ∧ D.adj (p i) (p (i + 2)) = true := by
      by_contra hn
      have hmin := (hg k hq p hw (fun i hi h => hn ⟨i, hi, h⟩)).1
      have := hmin 1 ⟨_, ha, rfl⟩
      omega
    obtain ⟨i, hi, a⟩ := hex
    by_cases h0 : i = 0
    · subst i
      exact ⟨p 2, hm 2 hk, a, hw 1 hk⟩
    let u (t : ℕ) := if t ≤ i then p t else p (t+1)
    have e0 : u 0 = p 0 := ite_eq_left (Nat.zero_le _)
    have e1 : u 1 = p 1 := ite_eq_left (by omega : 1 ≤ i)
    have ek : u (k-1) = p k := by
      simp only [u, ite_eq_right (by omega : ¬k-1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hu : ShortcutWalk D (k-1) u := by
      intro t ht
      rcases lt_trichotomy t i with lt | eq | gt
      · simp only [u, ite_eq_left lt.le, ite_eq_left (by omega : t+1 ≤ i)]
        exact hw t (by omega)
      · subst i
        simp only [u, ite_eq_left (le_refl t), ite_eq_right (by omega : ¬t+1 ≤ t)]
        exact a
      · simp only [u, ite_eq_right gt.not_ge, ite_eq_right (by omega : ¬t+1 ≤ i)]
        exact hw _ (by omega)
    have hm' : ∀ t ≤ k-1, u t ∈ S := by
      intro t ht
      unfold u
      split <;> exact hm _ (by omega)
    have h := ih (k-1) (by omega) (p := u)
      ⟨by omega, by omega, hu, by rw [e0, ek]; exact ha⟩ hm'
    rwa [e0, e1] at h

private lemma localGeo_omit {p : ℕ → Fin n} {i : ℕ} (hp : ShortcutWalk D q p)
    (hf : ¬ D.hasDirectedCycleLe q) (hi : i < q-1)
    {v : Fin n} (a : D.adj (p i) v = true) : p 0 ∉ D.outNbrs v := by
  intro h
  obtain ⟨u, hu, he, hu0⟩ := shortcut_extend hp (Nat.zero_le i) (by omega) a
  have hw := shortcut_segment hu 0 (i-0+1) (by omega)
  rw [zero_add, he, hu0 0 (by omega), zero_add] at hw
  exact hf ⟨i-0+1+1, by omega, by omega, v, _, (mem_filter.mp h).2, hw⟩

private def localGeoSinkless (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, D.adj x y = true

private lemma localGeo_induction (hq : 2 ≤ q) (hg : UniqueLocalGeodesics q D)
    (hf : ¬ D.hasDirectedCycleLe q) (S : Finset (Fin n)) (hs : localGeoSinkless D S)
    (r : Fin n) (hr : r ∈ S) : HasOmittingWindow q D S r := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    let T (x) := S.filter fun y => D.adj x y = true
    have sel : ∀ x, ∃ y, x ∈ S → y ∈ T x ∧
        (¬localGeoSinkless D (T x) → ∀ z ∈ T x, D.adj y z ≠ true) := by
      intro x
      by_cases hx : x ∈ S
      · by_cases ht : localGeoSinkless D (T x)
        · obtain ⟨y, hy, a⟩ := hs x hx
          exact ⟨y, fun _ => ⟨mem_filter.mpr ⟨hy, a⟩, fun h => (h ht).elim⟩⟩
        · by_contra hn
          refine ht (fun y hy => ?_)
          by_contra h
          exact hn ⟨y, fun _ => ⟨hy, fun _ z hz a => h ⟨z, hz, a⟩⟩⟩
      · exact ⟨x, fun h => (hx h).elim⟩
    choose s hsel using sel
    let p := fun i : ℕ => s^[i] r
    have step (i : ℕ) : p (i+1) = s (p i) := Function.iterate_succ_apply' s i r
    have hmem : ∀ i, p i ∈ S := by
      intro i
      induction i with
      | zero => exact hr
      | succ i h => rw [step]; exact (mem_filter.mp (hsel _ h).1).1
    have hp : ShortcutWalk D q p := by
      intro i _
      rw [step]
      exact (mem_filter.mp (hsel _ (hmem i)).1).2
    by_cases hex : ∃ i < q-1, localGeoSinkless D (T (p i))
    · obtain ⟨i, hi, ht⟩ := hex
      have hsub : T (p i) ⊂ S := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        have hloop := (mem_filter.mp (h (hmem i))).2
        rw [D.irrefl] at hloop
        contradiction
      obtain ⟨u, hu, hinj, hm, hd⟩ := ih _ hsub ht _ (hsel _ (hmem i)).1
      refine ⟨u, hu, hinj, ?_, ?_⟩
      · intro j hj
        obtain ⟨a, b⟩ := mem_filter.mp (hm j hj).1
        exact ⟨a, localGeo_omit hp hf hi b⟩
      · intro j k hjk hk z hz a b
        have hj : j < q := by omega
        by_cases ha : D.adj (p i) z = true
        · exact hd j k hjk hk z (mem_filter.mpr ⟨hz, ha⟩) a b
        exact hjk.ne (hinj (mem_range.mpr hj) (mem_range.mpr hk)
          (localGeo_middle hq hg (mem_filter.mp (hm j hj).1).2 (mem_filter.mp a).2
            (mem_filter.mp (hm k hk).1).2 (mem_filter.mp b).2 ha))
    · refine ⟨p, fun i hi => hp i (by omega), shortcut_distinct hp hf,
        fun i hi => ⟨hmem i, shortcut_avoid hp hf hi⟩, ?_⟩
      intro i j hij hj z hz a b
      obtain ⟨u, hu, he, hpre⟩ := shortcut_extend hp hij.le hj (mem_filter.mp b).2
      have h0 : u 0 = p i := hpre 0 (by omega)
      have h1 : u 1 = s (p i) := (hpre 1 (by omega)).trans (step i)
      have hb : ArcBypass q D (j-i+1) u :=
        ⟨by omega, by omega, hu, by rw [h0, he]; exact (mem_filter.mp a).2⟩
      have hm : ∀ t ≤ j-i+1, u t ∈ S := by
        intro t ht
        by_cases h : t = j-i+1
        · rwa [h, he]
        rw [hpre t (by omega)]
        exact hmem _
      obtain ⟨v, hv, ha, hb⟩ := localGeo_bypass hg hb hm
      rw [h0] at ha
      rw [h1] at hb
      exact (hsel _ (hmem i)).2 (fun h => hex ⟨i, by omega, h⟩) v
        (mem_filter.mpr ⟨hv, ha⟩) hb

/-- In a sinkless graph the disjoint rows can avoid any prescribed vertex. -/
theorem uniqueLocalGeodesics_omittingWindow (hq : 2 ≤ q)
    (hg : UniqueLocalGeodesics q D) (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ x, (D.outNbrs x).Nonempty) (r : Fin n) : HasOmittingWindow q D univ r :=
  localGeo_induction hq hg hf univ
    (fun x _ => by obtain ⟨y, hy⟩ := hs x; exact ⟨y, mem_univ _, (mem_filter.mp hy).2⟩)
    r (mem_univ _)

/-- Weighted consequence of DATG 13, Theorem 6.1, including sinks. -/
theorem uniqueLocalGeodesics_weightedBinCH (hn : 0 < n) (hq : 2 ≤ q)
    (hg : UniqueLocalGeodesics q D) (hf : ¬ D.hasDirectedCycleLe q) : WeightedBinCH q D :=
  omittingWindow_weightedBinCH hn hq (uniqueLocalGeodesics_omittingWindow hq hg hf)

end LocalGeodesics

/-! ## Mandatory geodesic vertices and the basins of a shortest cycle

A walk confined to a set is a walk in the induced digraph on that set.
Specifying the allowed set lets us express passage without choosing shortest
paths or assigning a numerical distance to an unreachable pair.
-/

/-- Directed walks of length `k` in the induced digraph on `S`. -/
inductive PassageWalk {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    ℕ → Fin n → Fin n → Prop
  | nil {x} : x ∈ S → PassageWalk D S 0 x x
  | cons {k x y z} : x ∈ S → D.adj x y = true → PassageWalk D S k y z →
      PassageWalk D S (k + 1) x z

section Passage

variable {n q : ℕ} {D : OrientedDigraph n} {S T C : Finset (Fin n)}
  {x y z : Fin n} {i j k g : ℕ}

namespace PassageWalk

theorem start (h : PassageWalk D S k x y) : x ∈ S := by
  cases h with
  | nil hx => exact hx
  | cons hx _ _ => exact hx

theorem finish (h : PassageWalk D S k x y) : y ∈ S := by
  induction h with
  | nil hx => exact hx
  | cons _ _ _ ih => exact ih

theorem mono (h : PassageWalk D S k x y) (hST : S ⊆ T) :
    PassageWalk D T k x y := by
  induction h with
  | nil hx => exact .nil (hST hx)
  | cons hx a _ ih => exact .cons (hST hx) a ih

theorem forget (h : PassageWalk D S k x y) : D.hasWalk k x y := by
  induction h with
  | nil => rfl
  | cons _ a _ ih => exact ⟨_, a, ih⟩

theorem append (h : PassageWalk D S i x y) (h' : PassageWalk D S j y z) :
    PassageWalk D S (i + j) x z := by
  induction h with
  | nil => simpa using h'
  | cons hx a _ ih =>
    rw [Nat.succ_add]
    exact .cons hx a (ih h')

theorem restrictTo (h : PassageWalk D S k x y)
    (hT : ∀ {z i j}, i + j = k → PassageWalk D S i x z → PassageWalk D S j z y →
      z ∈ T) : PassageWalk D T k x y := by
  induction h with
  | nil hx => exact .nil (hT rfl (.nil hx) (.nil hx))
  | cons hx a h ih =>
    refine .cons (hT (Nat.zero_add _) (.nil hx) (.cons hx a h)) a (ih ?_)
    intro z i j hij hi hj
    exact hT (by omega) (.cons hx a hi) hj

/-- Either avoid `z` or split the walk at an occurrence of `z`. -/
theorem splitOrErase (h : PassageWalk D S k x y) (z : Fin n) :
    PassageWalk D (S.erase z) k x y ∨
      ∃ i j, i + j = k ∧ PassageWalk D S i x z ∧ PassageWalk D S j z y := by
  induction h with
  | @nil x hx =>
    by_cases e : x = z
    · subst z
      exact .inr ⟨0, 0, rfl, .nil hx, .nil hx⟩
    · exact .inl (.nil (mem_erase.mpr ⟨e, hx⟩))
  | @cons k x u v hx a h ih =>
    by_cases e : x = z
    · subst z
      exact .inr ⟨0, k + 1, Nat.zero_add _, .nil hx, .cons hx a h⟩
    rcases ih with hn | ⟨i, j, hij, hi, hj⟩
    · exact .inl (.cons (mem_erase.mpr ⟨e, hx⟩) a hn)
    · exact .inr ⟨i + 1, j, by omega, .cons hx a hi, hj⟩

theorem lastStep (h : PassageWalk D S k x y) (hk : 0 < k) :
    ∃ u ∈ S, D.adj u y = true := by
  induction h with
  | nil => omega
  | @cons k x u v hx a h ih =>
    cases k with
    | zero => cases h; exact ⟨_, hx, a⟩
    | succ => exact ih (by omega)

end PassageWalk

/-- Every vertex on a shortest walk is present in every induced subgraph
which still connects the endpoints. Equivalently, it occurs on every path. -/
def HasForcedGeodesicPassageOn (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  ∀ {x z y : Fin n} {i j : ℕ}, PassageWalk D S i x z → PassageWalk D S j z y →
    (∀ k, PassageWalk D S k x y → i + j ≤ k) →
    ∀ {T : Finset (Fin n)}, T ⊆ S → ∀ {m}, PassageWalk D T m x y → z ∈ T

/-- The forced-passage property of DATG 7, §8.2. -/
def HasForcedGeodesicPassage (D : OrientedDigraph n) : Prop :=
  HasForcedGeodesicPassageOn D univ

/-- For a reachable pair, restriction to a vertex set preserves its distance. -/
theorem HasForcedGeodesicPassageOn.distance (h : HasForcedGeodesicPassageOn D S)
    (hTS : T ⊆ S) (hT : PassageWalk D T i x y) (hS : PassageWalk D S j x y) :
    ∃ k ≤ j, PassageWalk D T k x y := by
  obtain ⟨k, hk, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun l => PassageWalk D S l x y) ⟨j, hS⟩
  have hle : ∀ l, PassageWalk D S l x y → k ≤ l := by
    intro l hl
    exact le_of_not_gt fun hlt => hlt.not_ge (hmin hl hlt.le)
  refine ⟨k, hle j hS, hk.restrictTo ?_⟩
  intro z a b hab ha hb
  exact h ha hb (by rw [hab]; exact hle) hTS hT

/-- Heredity under arbitrary induced subgraphs. -/
theorem HasForcedGeodesicPassageOn.induced (h : HasForcedGeodesicPassageOn D S)
    (hTS : T ⊆ S) : HasForcedGeodesicPassageOn D T := by
  intro x z y i j hi hj hmin U hUT m hm
  refine h (hi.mono hTS) (hj.mono hTS) ?_ (hUT.trans hTS) hm
  intro l hl
  obtain ⟨k, hkl, hk⟩ := h.distance hTS (hi.append hj) hl
  exact (hmin k hk).trans hkl

theorem HasForcedGeodesicPassage.induced (h : HasForcedGeodesicPassage D)
    (T : Finset (Fin n)) : HasForcedGeodesicPassageOn D T :=
  HasForcedGeodesicPassageOn.induced h (subset_univ T)

/-- A shortest positive return in `S`, with its minimal vertex support `C`.
The support convention removes the need to choose a cyclic numbering. -/
structure PassageCycle (D : OrientedDigraph n) (S C : Finset (Fin n)) (g : ℕ) : Prop where
  sub : C ⊆ S
  pos : 0 < g
  closed : ∃ x, PassageWalk D C g x x
  least : ∀ {x k}, 0 < k → PassageWalk D S k x x → g ≤ k
  full : ∀ {T x}, T ⊆ C → PassageWalk D T g x x → C ⊆ T

namespace PassageCycle

theorem ofReturn (h : PassageWalk D S k x x) (hk : 0 < k) :
    ∃ C g, PassageCycle D S C g := by
  obtain ⟨g, ⟨hg, hw⟩, hleast⟩ := exists_minimal_of_wellFoundedLT
    (fun l => 0 < l ∧ ∃ u, PassageWalk D S l u u) ⟨k, hk, x, h⟩
  obtain ⟨C, ⟨hsub, hc⟩, hfull⟩ := exists_minimal_of_wellFoundedLT
    (fun T => T ⊆ S ∧ ∃ u, PassageWalk D T g u u) ⟨S, Subset.rfl, hw⟩
  refine ⟨C, g, hsub, hg, hc, ?_, ?_⟩
  · intro u l hl hu
    exact le_of_not_gt fun hlt => hlt.not_ge (hleast ⟨hl, u, hu⟩ hlt.le)
  · intro T u hT hu
    exact hfull ⟨hT.trans hsub, u, hu⟩ hT

theorem rotate (c : PassageCycle D S C g) (hx : x ∈ C) : PassageWalk D C g x x := by
  obtain ⟨u, hu⟩ := c.closed
  rcases hu.splitOrErase x with h | ⟨i, j, hij, hi, hj⟩
  · exact False.elim (notMem_erase _ _ (c.full (erase_subset _ _) h hx))
  · rw [← hij, Nat.add_comm]
    exact hj.append hi

/-- Every other cycle vertex is reached from `x` only through the cycle
successor of `x`. This holds even for walks leaving the cycle. -/
theorem successor (c : PassageCycle D S C g) (hp : HasForcedGeodesicPassageOn D S)
    (hx : x ∈ C) : ∃ y ∈ C, D.adj x y = true ∧
      ∀ {z T k}, z ∈ C → z ≠ x → T ⊆ S → PassageWalk D T k x z → y ∈ T := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  have hc := c.rotate hx
  rw [hk] at hc
  cases hc with
  | @cons _ _ y _ _ a h =>
    refine ⟨y, h.start, a, ?_⟩
    intro z T l hz hzx hT ht
    rcases h.splitOrErase z with hn | ⟨i, j, hij, hi, hj⟩
    · have hall : PassageWalk D (C.erase z) g x x := by
        rw [hk]
        exact .cons (mem_erase.mpr ⟨hzx.symm, hx⟩) a hn
      exact False.elim (notMem_erase _ _ (c.full (erase_subset _ _) hall hz))
    · have he : PassageWalk D S 1 x y := .cons (c.sub hx) a (.nil (c.sub h.start))
      refine hp he (hi.mono c.sub) ?_ hT ht
      intro m hm
      have hmpos : 0 < m := by
        cases m with
        | zero => cases hm; exact (hzx rfl).elim
        | succ => omega
      have := c.least (by omega : 0 < m + j) (hm.append (hj.mono c.sub))
      omega

/-- The successor permutation and its separator property. -/
theorem permutation (c : PassageCycle D S C g) (hp : HasForcedGeodesicPassageOn D S) :
    ∃ s : Fin n → Fin n, Set.MapsTo s C C ∧ Set.InjOn s C ∧
      (∀ x ∈ C, D.adj x (s x) = true) ∧
      (∀ x ∈ C, ∀ z ∈ C, D.adj x z = true → z = s x) ∧
      ∀ x ∈ C, ∀ {z T k}, z ∈ C → z ≠ x → T ⊆ S → PassageWalk D T k x z → s x ∈ T := by
  have out : ∀ x, ∃ y, x ∈ C → y ∈ C ∧ D.adj x y = true ∧
      ∀ {z T k}, z ∈ C → z ≠ x → T ⊆ S → PassageWalk D T k x z → y ∈ T := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨y, hy⟩ := c.successor hp hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose s hs using out
  have hmap : Set.MapsTo s C C := fun x hx => (hs x hx).1
  have uniq : ∀ x ∈ C, ∀ z ∈ C, D.adj x z = true → z = s x := by
    intro x hx z hz a
    have hzx : z ≠ x := by rintro rfl; simp [D.irrefl] at a
    have hw : PassageWalk D {x, z} 1 x z := .cons (by simp) a (.nil (by simp))
    have hsub : ({x, z} : Finset _) ⊆ S := insert_subset (c.sub hx) (singleton_subset_iff.mpr (c.sub hz))
    have hy := (hs x hx).2.2 hz hzx hsub hw
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with e | e
    · have := (hs x hx).2.1
      rw [e, D.irrefl] at this
      contradiction
    · exact e.symm
  have surj : Set.SurjOn s C C := by
    intro x hx
    obtain ⟨u, hu, a⟩ := (c.rotate hx).lastStep c.pos
    exact ⟨u, hu, (uniq u hu x hx a).symm⟩
  exact ⟨s, hmap, injOn_of_surjOn_of_card_le s hmap surj le_rfl,
    fun x hx => (hs x hx).2.1, uniq, fun x hx => (hs x hx).2.2⟩

theorem card_bound (c : PassageCycle D S C g) (s : Fin n → Fin n)
    (hmap : Set.MapsTo s C C) (ha : ∀ x ∈ C, D.adj x (s x) = true) :
    g ≤ C.card := by
  obtain ⟨x, hx⟩ := c.closed
  have hw : ∀ l u, u ∈ C → PassageWalk D C l u (s^[l] u) := by
    intro l
    induction l with
    | zero => exact fun _ hu => .nil hu
    | succ l ih => exact fun u hu => .cons hu (ha u hu) (ih _ (hmap hu))
  let p := fun i : ℕ => s^[i] x
  have hmem : ∀ i, p i ∈ C := fun i => (hw i x hx.start).finish
  have hne : ∀ i j, i < j → j < g → p i ≠ p j := by
    intro i j hij hj he
    have h := hw (j - i) (p i) (hmem i)
    change PassageWalk D C (j - i) (p i) (s^[j - i] (s^[i] x)) at h
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le] at h
    change PassageWalk D C (j - i) (p i) (p j) at h
    rw [← he] at h
    have := c.least (by omega : 0 < j - i) (h.mono c.sub)
    omega
  rw [← card_range g]
  refine card_le_card_of_injOn p (fun i _ => hmem i) ?_
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt fun h => hne j i h (mem_range.mp hi) he.symm)
    (le_of_not_gt fun h => hne i j h (mem_range.mp hj) he)

end PassageCycle

open scoped Classical

/-- A possible first entrance from `r` to `C`. Truncating at the first visit
to `z` gives the usual first-hit interpretation. -/
def PassageEntrance (D : OrientedDigraph n) (S C : Finset (Fin n)) (r z : Fin n) : Prop :=
  z ∈ C ∧ ∃ k, PassageWalk D (insert z (S \ C)) k r z

/-- Outside vertices whose only possible first entrance is `z`.
In a sink component every vertex admits at least one entrance. -/
noncomputable def passageBasin (D : OrientedDigraph n) (S C : Finset (Fin n)) (z : Fin n) :=
  (S \ C).filter fun r => ∀ v, PassageEntrance D S C r v → v = z

theorem passageBasin_closed {r u : Fin n} (hr : r ∈ passageBasin D S C z)
    (hu : u ∈ S) (a : D.adj r u = true) : u ∈ insert z (passageBasin D S C z) := by
  obtain ⟨hr', h⟩ := mem_filter.mp hr
  have hstep : ∀ v, PassageEntrance D S C u v → v = z := by
    rintro v ⟨hv, k, hw⟩
    exact h v ⟨hv, k + 1, .cons (mem_insert_of_mem hr') a hw⟩
  by_cases hc : u ∈ C
  · exact mem_insert.mpr (.inl (hstep u ⟨hc, 0, .nil (mem_insert_self _ _)⟩))
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu, hc⟩, hstep⟩)

private theorem passageEntrance_exists (hw : PassageWalk D S k x y) (hy : y ∈ C) :
    ∃ v, PassageEntrance D S C x v := by
  induction hw with
  | nil => exact ⟨_, hy, 0, .nil (mem_insert_self _ _)⟩
  | @cons k x u v hx a _ ih =>
    by_cases hc : x ∈ C
    · exact ⟨x, hc, 0, .nil (mem_insert_self _ _)⟩
    obtain ⟨z, hz, l, h⟩ := ih hy
    exact ⟨z, hz, l + 1, .cons (mem_insert_of_mem (mem_sdiff.mpr ⟨hx, hc⟩)) a h⟩

/-- Out-neighbors in the induced digraph on `S`. -/
def passageRow (D : OrientedDigraph n) (S : Finset (Fin n)) (x : Fin n) :=
  S.filter fun y => D.adj x y = true

/-- If the basin following a cycle row is occupied, replace that row and
retain only its charge to the following cycle vertex. -/
noncomputable def passageCharge (D : OrientedDigraph n) (S C : Finset (Fin n))
    (s : Fin n → Fin n) (x : Fin n) : Finset (Fin n) :=
  if passageBasin D S C (s x) = ∅ then passageRow D S x else {s x}

/-- Shortest-cycle basin decomposition. The unscaled charges and the
charges multiplied by `q` each form a disjoint family inside the component. -/
theorem PassageCycle.basins (c : PassageCycle D S C g) (hp : HasForcedGeodesicPassageOn D S)
    (hreach : ∀ x ∈ S, ∀ y ∈ S, ∃ k, PassageWalk D S k x y) :
    ∃ s : Fin n → Fin n, g ≤ C.card ∧ Set.MapsTo s C C ∧
      (∀ x ∈ C, passageCharge D S C s x ⊆ S) ∧
      (C : Set (Fin n)).PairwiseDisjoint (fun x => insert x (passageBasin D S C (s x))) ∧
      (C : Set (Fin n)).PairwiseDisjoint (passageCharge D S C s) := by
  obtain ⟨s, hmap, hinj, ha, uniq, must⟩ := c.permutation hp
  have hspec : ∀ x ∈ C, ∀ r ∈ passageCharge D S C s x, r ∈ S ∧ D.adj x r = true ∧
      (r ∉ C → passageBasin D S C (s x) = ∅) := by
    intro x hx r hr
    unfold passageCharge at hr
    split at hr
    · obtain ⟨h, a⟩ := mem_filter.mp hr
      exact ⟨h, a, fun _ => by assumption⟩
    · obtain rfl := mem_singleton.mp hr
      exact ⟨c.sub (hmap hx), ha x hx, fun h => (h (hmap hx)).elim⟩
  have hit : ∀ x ∈ C, ∀ r, D.adj x r = true → ∀ z,
      PassageEntrance D S C r z → z ≠ x → z = s x := by
    rintro x hx r a z ⟨hz, k, h⟩ hzx
    have hsub : insert x (insert z (S \ C)) ⊆ S :=
      insert_subset (c.sub hx) (insert_subset (c.sub hz) sdiff_subset)
    have hw : PassageWalk D (insert x (insert z (S \ C))) (k + 1) x z :=
      .cons (mem_insert_self _ _) a (h.mono (subset_insert _ _))
    have hs := must x hx hz hzx hsub hw
    simp only [mem_insert, mem_sdiff] at hs
    rcases hs with e | e | hn
    · have := ha x hx
      rw [e, D.irrefl] at this
      contradiction
    · exact e.symm
    · exact (hn.2 (hmap hx)).elim
  refine ⟨s, c.card_bound s hmap ha, hmap, fun x hx r hr => (hspec x hx r hr).1, ?_, ?_⟩
  · intro x hx y hy hxy
    refine disjoint_left.mpr ?_
    intro r hr ht
    rcases mem_insert.mp hr with rfl | hr
    · exact (mem_insert.mp ht).elim hxy fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hx
    rcases mem_insert.mp ht with rfl | ht
    · exact (mem_sdiff.mp (mem_filter.mp hr).1).2 hy
    obtain ⟨k, hk⟩ := hreach r (mem_sdiff.mp (mem_filter.mp hr).1).1 x (c.sub hx)
    obtain ⟨z, hz⟩ := passageEntrance_exists hk hx
    exact hxy (hinj hx hy (((mem_filter.mp hr).2 z hz).symm.trans ((mem_filter.mp ht).2 z hz)))
  · intro x hx y hy hxy
    refine disjoint_left.mpr ?_
    intro r hr ht
    obtain ⟨hrS, ax, bx⟩ := hspec x hx r hr
    obtain ⟨_, ay, by'⟩ := hspec y hy r ht
    by_cases hrC : r ∈ C
    · exact hxy (hinj hx hy ((uniq x hx r hrC ax).symm.trans (uniq y hy r hrC ay)))
    have hr' := mem_sdiff.mpr ⟨hrS, hrC⟩
    by_cases hex : PassageEntrance D S C r x
    · have ex := hit y hy r ay x hex hxy
      have hb : r ∈ passageBasin D S C (s y) := by
        refine mem_filter.mpr ⟨hr', ?_⟩
        intro z hz
        by_cases e : z = y
        · subst z
          have ey := hit x hx r ax y hz hxy.symm
          have a1 := ha x hx
          have a2 := ha y hy
          rw [← ey] at a1
          rw [← ex, D.antisymm _ _ a1] at a2
          contradiction
        exact hit y hy r ay z hz e
      rw [by' hrC] at hb
      exact notMem_empty _ hb
    · have hb : r ∈ passageBasin D S C (s x) := by
        refine mem_filter.mpr ⟨hr', ?_⟩
        intro z hz
        exact hit x hx r ax z hz (by rintro rfl; exact hex hz)
      rw [bx hrC] at hb
      exact notMem_empty _ hb

private def passageBad (D : OrientedDigraph n) (q : ℕ) (w : Fin n → ℝ)
    (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, (∑ v ∈ S, w v) < w x + (q : ℝ) * ∑ v ∈ passageRow D S x, w v

variable {w : Fin n → ℝ}

/-- A minimal failure has no proper nonempty successor-closed subset. -/
private theorem passageConnected (hw : ∀ v, 0 ≤ w v) (hb : Minimal (passageBad D q w) S)
    (hx : x ∈ S) (hy : y ∈ S) : ∃ k, PassageWalk D S k x y := by
  by_contra hn
  let T := S.filter (fun u => ¬ ∃ k, PassageWalk D S k u y)
  have hT : T ⊆ S := filter_subset _ _
  have hbad : passageBad D q w T := by
    refine ⟨⟨x, mem_filter.mpr ⟨hx, hn⟩⟩, ?_⟩
    intro u hu
    have hrow : passageRow D S u ⊆ passageRow D T u := by
      intro v hv
      obtain ⟨hvS, a⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hvS, ?_⟩, a⟩
      rintro ⟨k, hk⟩
      exact (mem_filter.mp hu).2 ⟨k + 1, .cons (hT hu) a hk⟩
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hT fun i _ _ => hw i)
      ((hb.1.2 u (hT hu)).trans_le (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hrow fun i _ _ => hw i)
          (Nat.cast_nonneg q))))
  exact (mem_filter.mp (show y ∈ T from hb.2 hbad hT hy)).2 ⟨0, .nil hy⟩

private theorem passageReturn (hw : ∀ v, 0 ≤ w v) (hb : Minimal (passageBad D q w) S) :
    ∃ C g, PassageCycle D S C g := by
  obtain ⟨x, hx⟩ := hb.1.1
  have hne : (passageRow D S x).Nonempty := by
    by_contra hn
    have h := hb.1.2 x hx
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, mul_zero, add_zero] at h
    exact h.not_ge (single_le_sum (fun v _ => hw v) hx)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyS, a⟩ := mem_filter.mp hy
  obtain ⟨k, hk⟩ := passageConnected hw hb hyS hx
  exact PassageCycle.ofReturn (.cons hx a hk) (Nat.succ_pos k)

private theorem passageBudget (hw : ∀ v, 0 ≤ w v) (hb : Minimal (passageBad D q w) S)
    (hCS : C ⊆ S) (s : Fin n → Fin n) (hmap : Set.MapsTo s C C) (hx : x ∈ C) :
    (∑ v ∈ S, w v) < (∑ v ∈ insert x (passageBasin D S C (s x)), w v) +
      (q : ℝ) * ∑ v ∈ passageCharge D S C s x, w v := by
  let B := passageBasin D S C (s x)
  have hBS : B ⊆ S := (filter_subset _ _).trans sdiff_subset
  have hnot : ∀ u ∈ C, u ∉ B := fun u hu h => (mem_sdiff.mp (mem_filter.mp h).1).2 hu
  change (∑ v ∈ S, w v) < (∑ v ∈ insert x B, w v) +
    (q : ℝ) * ∑ v ∈ (if B = ∅ then passageRow D S x else {s x}), w v
  rw [sum_insert (hnot _ hx)]
  by_cases hB : B = ∅
  · rw [ite_eq_left hB, hB, sum_empty, add_zero]
    exact hb.1.2 x (hCS hx)
  rw [ite_eq_right hB, sum_singleton]
  have hgood : ∃ u ∈ B, w u + (q : ℝ) * ∑ v ∈ passageRow D B u, w v ≤ ∑ v ∈ B, w v := by
    by_contra! hn
    exact hnot x hx (hb.2 ⟨nonempty_iff_ne_empty.mpr hB, hn⟩ hBS (hCS hx))
  obtain ⟨u, hu, hgood⟩ := hgood
  have hrow : passageRow D S u ⊆ insert (s x) (passageRow D B u) := by
    intro v hv
    obtain ⟨hvS, a⟩ := mem_filter.mp hv
    rcases mem_insert.mp (passageBasin_closed hu hvS a) with he | h
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨h, a⟩)
  have hno : s x ∉ passageRow D B u := fun h => hnot _ (hmap hx) (mem_filter.mp h).1
  have hle := sum_le_sum_of_subset_of_nonneg hrow (fun i _ _ => hw i)
  rw [sum_insert hno] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q)
  linarith only [hb.1.2 u (hBS hu), hgood, hmul, hw x]

private theorem passageSum (hw : ∀ v, 0 ≤ w v) {F : Fin n → Finset (Fin n)}
    (hF : ∀ x ∈ C, F x ⊆ S) (hd : (C : Set (Fin n)).PairwiseDisjoint F) :
    (∑ x ∈ C, ∑ v ∈ F x, w v) ≤ ∑ v ∈ S, w v := by
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hF) fun i _ _ => hw i

/-- DATG 7, Theorem 8.3. A minimal counterexample is strongly connected.
Following a shortest cycle, replace each tail with an occupied next basin
by a row from that basin. Sum the two families of charges separately. -/
theorem forcedGeodesicPassage_implies_weightedCH (hn : 0 < n)
    (hfree : ¬ D.hasDirectedCycleLe q) (hp : HasForcedGeodesicPassage D) :
    WeightedBinCH q D := by
  intro w hw
  by_contra! h
  have hbad : passageBad D q w univ :=
    ⟨⟨⟨0, hn⟩, mem_univ _⟩, fun i _ => h i⟩
  obtain ⟨S, hb⟩ := exists_minimal_of_wellFoundedLT (passageBad D q w) ⟨univ, hbad⟩
  obtain ⟨C, g, c⟩ := passageReturn hw hb
  obtain ⟨s, hcard, hmap, hsub, hF, hG⟩ := c.basins (hp.induced S)
    (fun _ hx _ hy => passageConnected hw hb hx hy)
  obtain ⟨x, hx⟩ := c.closed
  have hgt : q < g := lt_of_not_ge fun hle => hfree ⟨g, c.pos, hle, x, hx.forget⟩
  have hcost := sum_lt_sum_of_nonempty (show C.Nonempty from ⟨x, hx.start⟩)
    (fun _ h => passageBudget hw hb c.sub s hmap h)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hcost
  have hsubF : ∀ u ∈ C, insert u (passageBasin D S C (s u)) ⊆ S := by
    intro u hu
    exact insert_subset (c.sub hu) fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hbound := passageSum hw hsubF hF
  have hbound' := mul_le_mul_of_nonneg_left (passageSum hw hsub hG) (Nat.cast_nonneg q)
  have hsize : (q : ℝ) + 1 ≤ C.card := by exact_mod_cast (show q + 1 ≤ C.card by omega)
  have hlow := mul_le_mul_of_nonneg_right hsize (sum_nonneg (s := S) fun i _ => hw i)
  linarith only [hcost, hbound, hbound', hlow]

end Passage

/-! ## Even returns and regular voltage covers (DATG 8)

The base relation may have loops and opposite edges. For real vertex masses
we use a successor kernel biased by the masses, avoiding a rational approximation.
-/

section EvenReturns

open scoped Classical

variable {V : Type*}

/-- A walk in a relation, including the zero-length identity. -/
def voltageWalk (B : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, B x z ∧ voltageWalk B k z y

private lemma voltageWalk_add {B : V → V → Prop} {k l : ℕ} {x y z : V}
    (u : voltageWalk B k x y) (v : voltageWalk B l y z) : voltageWalk B (k+l) x z := by
  induction k generalizing x with
  | zero => change x = y at u; subst x; simpa using v
  | succ k ih =>
    obtain ⟨a, ha, u⟩ := u
    rw [Nat.succ_add]
    exact ⟨a, ha, ih u⟩

/-- No positive even return strictly below the given cutoff. -/
def noEvenClosedWalkLt (L : ℕ) (B : V → V → Prop) : Prop :=
  ∀ j : ℕ, 0 < j → 2*j < L → ∀ x, ¬ voltageWalk B (2*j) x x

private def oddReturnBall (B : V → V → Prop) (k : ℕ) (x y : V) : Prop :=
  ∃ j, j < k ∧ voltageWalk B (2*j+1) x y

variable [Fintype V]

/-- Separate the compact convex image of the simplex under the drift map
from zero. A point mass at a maximum rules out a strict separator. -/
private lemma returnStationary [Nonempty V] (P : V → V → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) :
    ∃ μ : V → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ j, ∑ i, μ i * P i j = μ j := by
  let F (p : V → ℝ) (j : V) := (∑ i, p i * P i j) - p j
  let Δ : Set (V → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have hΔ : Convex ℝ Δ := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hu.2, hv.2, mul_one, hab]
  have hcomp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1 := fun p hp i _ =>
      ⟨hp.1 i, by rw [← hp.2]; exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    rw [show Δ = (⋂ i : V, {p | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} by ext p; simp [Δ]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum univ fun i _ => continuous_apply i) continuous_const)
  have hc : Convex ℝ (F '' Δ) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨_, hΔ hu hv ha hb hab, ?_⟩
    ext j
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
    ring
  have hk : IsClosed (F '' Δ) :=
    (hcomp.image (show Continuous F by unfold F; fun_prop)).isClosed
  suffices 0 ∈ F '' Δ by
    obtain ⟨μ, hμ, h⟩ := this
    exact ⟨μ, hμ.1, hμ.2, fun j => sub_eq_zero.mp (congrFun h j)⟩
  by_contra hn
  obtain ⟨f, c, h0, hs⟩ := geometric_hahn_banach_point_closed hc hk hn
  rw [map_zero] at h0
  let e (i : V) : V → ℝ := Pi.single i 1
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => f (e i)) univ_nonempty
  have hiΔ : e i ∈ Δ :=
    ⟨fun k => by simp only [e, Pi.single_apply]; split <;> norm_num, by simp [e]⟩
  have hf := hs _ (Set.mem_image_of_mem F hiΔ)
  have he : F (e i) = (∑ j, P i j • e j) - e i := by
    ext j
    simp [F, e, Pi.single_apply, Finset.sum_apply]
  rw [he, map_sub, map_sum] at hf
  have hm : (∑ j, f (P i j • e j)) ≤ f (e i) := by
    calc
      _ ≤ ∑ j, P i j * f (e i) := sum_le_sum fun j hj => by
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hi j hj) (hp i j)
      _ = _ := by rw [← sum_mul, hr, one_mul]
  linarith

private noncomputable def retAvg (p g : V → ℝ) := ∑ x, p x * g x

private lemma retAvg_comm (p r : V → ℝ) (f : V → V → ℝ) :
    retAvg p (fun x => retAvg r (f x)) = retAvg r (fun z => retAvg p (fun x => f x z)) := by
  unfold retAvg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

private lemma retAvg_mono {p f g : V → ℝ} (hp : ∀ x, 0 ≤ p x) (hle : ∀ x, f x ≤ g x) :
    retAvg p f ≤ retAvg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hp x)

private lemma retAvg_add (p f g : V → ℝ) :
    retAvg p (fun x => f x + g x) = retAvg p f + retAvg p g := by
  simp [retAvg, mul_add, sum_add_distrib]

private lemma retAvg_push {p : V → ℝ} {P : V → V → ℝ}
    (hs : ∀ j, ∑ i, p i * P i j = p j) (g : V → ℝ) :
    retAvg p (fun x => retAvg (P x) g) = retAvg p g := by
  simp only [retAvg, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hs]

private lemma retAvg_const {p : V → ℝ} (hs : ∑ i, p i = 1) (a : ℝ) :
    retAvg p (fun _ => a) = a := by
  rw [retAvg, ← sum_mul, hs, one_mul]

/-- Pointwise form of the odd-ball recursion. The overlap term uses a
common lower bound on row mass to compare the two successor laws. -/
private lemma retAvg_step {B : V → V → Prop} {h j : ℕ}
    (hB : noEvenClosedWalkLt (2*h) B) (hj : j < h)
    {P K : V → V → ℝ} {w : V → ℝ} {d : ℝ}
    (hP : ∀ i k, P i k = w k * K i k) (hp : ∀ i k, 0 ≤ P i k)
    (hr : ∀ i, ∑ k, P i k = 1) (hk : ∀ i k, d * K i k ≤ 1)
    (hn : ∀ i k, ¬ B i k → K i k = 0) (x z : V) :
    retAvg (P x) (fun y => if oddReturnBall B j y z then 1 else 0) +
      retAvg (P x) (fun y => d * K z y) ≤
    retAvg (P z) (fun y => if oddReturnBall B (j+1) x y then 1 else 0) := by
  rw [← retAvg_add]
  by_cases hex : ∃ a, B x a ∧ oddReturnBall B j a z
  · obtain ⟨a, hxa, l, hl, hal⟩ := hex
    apply le_trans (b := (1 : ℝ))
    · conv_rhs => rw [← retAvg_const (hr x) 1]
      apply retAvg_mono (hp x)
      intro y
      split
      · rename_i hy
        have hzy : ¬ B z y := by
          intro hzy
          obtain ⟨m, hm, hyz⟩ := hy
          apply hB (m+1) (by omega) (by omega) z
          rw [show 2*(m+1) = 2*m+1+1 by omega]
          exact ⟨y, hzy, hyz⟩
        rw [hn z y hzy, mul_zero, add_zero]
      · rw [zero_add]; exact hk z y
    · conv_lhs => rw [← hr z]
      refine sum_le_sum fun y _ => ?_
      by_cases hzy : B z y
      · have hxy : oddReturnBall B (j+1) x y := by
          refine ⟨l+1, by omega, ?_⟩
          have hzy' : voltageWalk B 1 z y := ⟨y, hzy, rfl⟩
          rw [show 2*(l+1)+1 = 2*l+1+1+1 by omega]
          exact ⟨a, hxa, voltageWalk_add (k := 2*l+1) (l := 1) hal hzy'⟩
        simp [hxy]
      · simp [hP, hn z y hzy]
  · refine sum_le_sum fun y _ => ?_
    by_cases hxy : B x y
    · have hnot : ¬ oddReturnBall B j y z := fun hy => hex ⟨y, hxy, hy⟩
      have hyes : oddReturnBall B (j+1) x y := ⟨0, by omega, y, hxy, rfl⟩
      simp only [ite_eq_right hnot, ite_eq_left hyes, zero_add, mul_one]
      calc
        _ = P z y * (d * K x y) := by rw [hP, hP]; ring
        _ ≤ P z y := mul_le_of_le_one_right (hp z y) (hk x y)
    · rw [hP x y, hn x y hxy, mul_zero, zero_mul]
      exact mul_nonneg (hp z y)
        (show (0 : ℝ) ≤ (if oddReturnBall B (j+1) x y then 1 else 0) by split <;> norm_num)

private lemma retAvg_growth {B : V → V → Prop} {h : ℕ}
    (hB : noEvenClosedWalkLt (2*h) B)
    {P K : V → V → ℝ} {w μ : V → ℝ} {d : ℝ}
    (hP : ∀ i k, P i k = w k * K i k) (hp : ∀ i k, 0 ≤ P i k)
    (hr : ∀ i, ∑ k, P i k = 1) (hk : ∀ i k, d * K i k ≤ 1)
    (hn : ∀ i k, ¬ B i k → K i k = 0)
    (hm : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (ht : ∀ j, ∑ i, μ i * P i j = μ j) :
    (h : ℝ) * (d * ∑ y, μ y * (∑ z, μ z * K z y)) ≤ 1 := by
  let R (k : ℕ) (x y : V) : ℝ := if oddReturnBall B k x y then 1 else 0
  let F (k : ℕ) := retAvg μ fun x => retAvg μ (R k x)
  let a := d * ∑ y, μ y * (∑ z, μ z * K z y)
  have step (j : ℕ) (hj : j < h) : F j + a ≤ F (j+1) := by
    have aux (z : V) : retAvg μ (fun y => R j y z) + retAvg μ (fun y => d * K z y) ≤
        retAvg μ (fun x => retAvg (P z) (R (j+1) x)) := by
      rw [← retAvg_push ht (fun y => R j y z), ← retAvg_push ht (fun y => d * K z y),
        ← retAvg_add]
      exact retAvg_mono hm fun x => retAvg_step hB hj hP hp hr hk hn x z
    have hh := retAvg_mono hm aux
    rw [retAvg_add, retAvg_comm μ μ (fun z y => R j y z),
      retAvg_comm μ μ (fun z y => d * K z y),
      retAvg_comm μ μ (fun z x => retAvg (P z) (R (j+1) x))] at hh
    simp only [retAvg_push ht] at hh
    have ha : retAvg μ (fun y => retAvg μ (fun z => d * K z y)) = a := by
      unfold retAvg a
      simp_rw [mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    rwa [ha] at hh
  have grow (j : ℕ) (hj : j ≤ h) : (j : ℝ) * a ≤ F j := by
    induction j with
    | zero =>
      simp [F, R, oddReturnBall, retAvg]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add (ih (by omega)) (le_refl a)).trans (step j hj)
  refine (grow h le_rfl).trans ?_
  conv_rhs => rw [← retAvg_const hs 1]
  refine retAvg_mono hm fun i => ?_
  conv_rhs => rw [← retAvg_const hs 1]
  exact retAvg_mono hm fun j => by dsimp [R]; split <;> norm_num

/-- The stationary overlap is at least the inverse total mass after
dividing by the common row lower bound. Zero-mass states are permitted. -/
private lemma retAvg_mass_bound {P K : V → V → ℝ} {w μ : V → ℝ} {d : ℝ} {h : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i j, 0 ≤ K i j) (hd : 0 ≤ d)
    (hP : ∀ i k, P i k = w k * K i k) (hm : ∀ i, 0 ≤ μ i)
    (hs : ∑ i, μ i = 1) (ht : ∀ j, ∑ i, μ i * P i j = μ j)
    (hg : (h : ℝ) * (d * ∑ y, μ y * (∑ z, μ z * K z y)) ≤ 1) :
    (h : ℝ) * d ≤ ∑ i, w i := by
  let r (y : V) := ∑ z, μ z * K z y
  have he (y : V) : μ y = w y * r y := by
    rw [← ht y, show w y * r y = ∑ z, w y * (μ z * K z y) from mul_sum _ _ _]
    exact sum_congr rfl fun z _ => by rw [hP]; ring
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := μ) (f := w) (g := fun y => μ y * r y)
    univ (fun i _ => hw i)
    (fun y _ => mul_nonneg (hm y) (sum_nonneg fun z _ => mul_nonneg (hm z) (hK z y)))
    (fun y _ => by rw [he y]; exact le_of_eq (by ring))
  rw [hs, one_pow] at hcs
  calc
    _ ≤ (h : ℝ) * d * ((∑ i, w i) * ∑ y, μ y * r y) :=
      le_mul_of_one_le_right (by positivity) hcs
    _ = (∑ i, w i) * (h * (d * ∑ y, μ y * r y)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sum_nonneg fun i _ => hw i) hg

/-- Weighted even-return lemma. The bound holds for any common lower
bound on the row masses, in particular for their minimum. -/
theorem evenReturn_stationary [Nonempty V] {B : V → V → Prop} {h : ℕ}
    (hB : noEvenClosedWalkLt (2*h) B) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) {d : ℝ}
    (hl : ∀ i, d ≤ ∑ j, if B i j then w j else 0) : (h : ℝ) * d ≤ ∑ i, w i := by
  by_cases hd : d ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans
      (sum_nonneg fun i _ => hw i)
  have hd' := lt_of_not_ge hd
  let r (i : V) := ∑ j, if B i j then w j else 0
  have hr (i : V) : 0 < r i := hd'.trans_le (hl i)
  let K (i j : V) := if B i j then (r i)⁻¹ else 0
  let P (i j : V) := w j * K i j
  have hk (i j : V) : 0 ≤ K i j := by
    dsimp [K]; split
    · exact (inv_pos.mpr (hr i)).le
    · exact le_rfl
  have hp (i j : V) : 0 ≤ P i j := mul_nonneg (hw j) (hk i j)
  have hs (i : V) : ∑ j, P i j = 1 := by
    calc
      _ = ∑ j, (if B i j then w j else 0) * (r i)⁻¹ := by
        apply sum_congr rfl; intro j _
        dsimp [P, K]; split <;> simp
      _ = 1 := by rw [← sum_mul]; exact mul_inv_cancel₀ (hr i).ne'
  obtain ⟨μ, hm, hu, ht⟩ := returnStationary P hp hs
  have hK (i j : V) : d * K i j ≤ 1 := by
    dsimp [K]; split
    · rw [← div_eq_mul_inv]; exact (div_le_one (hr i)).mpr (hl i)
    · simp
  exact retAvg_mass_bound hw hk hd'.le (fun _ _ => rfl) hm hu ht
    (retAvg_growth (w := w) hB (fun _ _ => rfl) hp hs hK
      (fun _ _ h => ite_eq_right h) hm hu ht)

/-- The even-return estimate in minimum-row form. -/
theorem evenReturn_min [Nonempty V] {B : V → V → Prop} {h : ℕ}
    (hB : noEvenClosedWalkLt (2*h) B) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (h : ℝ) * univ.inf' univ_nonempty (fun i => ∑ j, if B i j then w j else 0) ≤ ∑ i, w i :=
  evenReturn_stationary hB w hw fun i =>
    inf'_le (fun i => ∑ j, if B i j then w j else 0) (mem_univ i)

section DelayedWalks

omit [Fintype V]

private def returnDouble (B : V → V → Prop) (x y : V × Bool) : Prop :=
  ∃ l : ℕ, l + y.2.toNat = 1 + x.2.toNat ∧ voltageWalk B l x.1 y.1

private lemma returnDouble_walk {B : V → V → Prop} {x y : V × Bool} {k : ℕ}
    (p : voltageWalk (returnDouble B) k x y) :
    ∃ l : ℕ, l + y.2.toNat = k + x.2.toNat ∧ voltageWalk B l x.1 y.1 := by
  induction k generalizing x with
  | zero =>
    change x = y at p
    subst x
    exact ⟨0, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨z, ⟨a, ha, pa⟩, pz⟩ := p
    obtain ⟨b, hb, pb⟩ := ih pz
    exact ⟨a+b, by omega, voltageWalk_add pa pb⟩

private lemma returnDouble_noEven {B : V → V → Prop} {L : ℕ}
    (hB : noEvenClosedWalkLt L B) : noEvenClosedWalkLt L (returnDouble B) := by
  intro j hj hL x p
  obtain ⟨l, hl, pl⟩ := returnDouble_walk p
  have : l = 2*j := by omega
  subst l
  exact hB j hj hL x.1 pl

private lemma returnDouble_secondary {B : V → V → Prop} {x y : V} {z : V × Bool}
    (hxy : B x y) (hy : returnDouble B (y, false) z) : returnDouble B (x, true) z := by
  obtain ⟨l, hl, p⟩ := hy
  refine ⟨l+1, ?_, y, hxy, p⟩
  change l + z.2.toNat = 1 + 0 at hl
  change l + 1 + z.2.toNat = 1 + 1
  omega

end DelayedWalks

/-- Multiplicities may be bounded by any column caps. The first copy
of each vertex has mass `q cᵢ wᵢ`, and its delayed copy has mass `wᵢ`. -/
theorem evenReturn_columnCaps [Nonempty V] {B : V → V → Prop} {h : ℕ}
    (hB : noEvenClosedWalkLt (2*h) B) (hout : ∀ i, ∃ j, B i j)
    (q : ℕ) (A : V → V → ℕ) (c : V → ℕ) (hc : ∀ i j, A i j ≤ c j)
    (ha : ∀ i j, 0 < A i j → B i j) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {d : ℝ} (hl : ∀ i, d ≤ w i + (q : ℝ) * ∑ j, (A i j : ℝ) * w j) :
    (h : ℝ) * d ≤ ∑ j, (1 + (q : ℝ) * c j) * w j := by
  let W (x : V × Bool) : ℝ := if x.2 then w x.1 else (q : ℝ) * c x.1 * w x.1
  have hW (x : V × Bool) : 0 ≤ W x := by
    dsimp [W]; split
    · exact hw _
    · exact mul_nonneg (by positivity) (hw _)
  let row (x : V × Bool) := ∑ z, if returnDouble B x z then W z else 0
  have hp (i : V) : d ≤ row (i, false) := by
    apply (hl i).trans
    unfold row
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
    apply add_le_add
    · have he : returnDouble B (i, false) (i, true) := ⟨0, rfl, rfl⟩
      apply le_trans _ (single_le_sum (f := fun j =>
        if returnDouble B (i, false) (j, true) then W (j, true) else 0)
        (fun j _ => by split; exact hW _; exact le_rfl) (mem_univ i))
      simp [he, W]
    · rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      by_cases hij : 0 < A i j
      · have he : returnDouble B (i, false) (j, false) := ⟨1, rfl, j, ha i j hij, rfl⟩
        rw [ite_eq_left he, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc i j)) (by positivity)) (hw j)
      · rw [Nat.eq_zero_of_not_pos hij, Nat.cast_zero, zero_mul, mul_zero]
        split
        · exact hW _
        · exact le_rfl
  have hall (x : V × Bool) : d ≤ row x := by
    obtain ⟨i, b⟩ := x
    cases b
    · exact hp i
    · obtain ⟨j, hij⟩ := hout i
      apply (hp j).trans
      refine sum_le_sum fun z _ => ?_
      split
      · rename_i hj
        rw [ite_eq_left (returnDouble_secondary hij hj)]
      · split
        · exact hW _
        · exact le_rfl
  apply (evenReturn_stationary (returnDouble_noEven hB) W hW hall).trans_eq
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [W, add_mul]

/-- DATG 8, Lemma 5, with the actual maximum incoming multiplicity
in each column. -/
theorem evenReturn_multigraph [Nonempty V] (A : V → V → ℕ) {h : ℕ}
    (hB : noEvenClosedWalkLt (2*h) (fun i j => 0 < A i j))
    (hout : ∀ i, ∃ j, 0 < A i j) (q : ℕ) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {d : ℝ} (hl : ∀ i, d ≤ w i + (q : ℝ) * ∑ j, (A i j : ℝ) * w j) :
    (h : ℝ) * d ≤ ∑ j, (1 + (q : ℝ) * (univ.sup fun i => A i j)) * w j :=
  evenReturn_columnCaps hB hout q A (fun j => univ.sup fun i => A i j)
    (fun i j => le_sup (f := fun x => A x j) (mem_univ i)) (fun _ _ h => h) w hw hl

/-- Minimum-score form of the multigraph bound. -/
theorem evenReturn_multigraph_min [Nonempty V] (A : V → V → ℕ) {h : ℕ}
    (hB : noEvenClosedWalkLt (2*h) (fun i j => 0 < A i j))
    (hout : ∀ i, ∃ j, 0 < A i j) (q : ℕ) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (h : ℝ) * univ.inf' univ_nonempty (fun i => w i + (q : ℝ) * ∑ j, (A i j : ℝ) * w j) ≤
      ∑ j, (1 + (q : ℝ) * (univ.sup fun i => A i j)) * w j :=
  evenReturn_multigraph A hB hout q w hw fun i =>
    inf'_le (fun i => w i + (q : ℝ) * ∑ j, (A i j : ℝ) * w j) (mem_univ i)

/-- Right multiplication along each base arc. The Boolean support of
the base can be any binary relation, including a relation with loops. -/
def voltageLift (G : V → V → Prop) (Γ : Type*) [Group Γ] (α : V → V → Γ)
    (x y : V × Γ) : Prop := G x.1 y.1 ∧ y.2 = x.2 * α x.1 y.1

/-- Absence of short closed walks on the naturally labelled lift. -/
def VoltageQFree {Γ : Type*} [Group Γ] (q : ℕ) (G : V → V → Prop) (α : V → V → Γ) :=
  ∀ k : ℕ, 0 < k → k ≤ q → ∀ x, ¬ voltageWalk (voltageLift G Γ α) k x x

variable {Γ : Type*} [Group Γ] {G : V → V → Prop} {q : ℕ}

omit [Fintype V] in
private lemma voltageWalk_lift (α : V → V → Γ) {x y : V} {l : ℕ}
    (p : voltageWalk G l x y) :
    ∃ a : Γ, ∀ g, voltageWalk (voltageLift G Γ α) l (x,g) (y,g*a) := by
  induction l generalizing x with
  | zero =>
    change x = y at p
    subst y
    exact ⟨1, fun g => by rw [mul_one]; rfl⟩
  | succ l ih =>
    obtain ⟨z, hz, pz⟩ := p
    obtain ⟨a, ha⟩ := ih pz
    refine ⟨α x z * a, fun g => ?_⟩
    rw [← mul_assoc]
    exact ⟨(z,g * α x z), ⟨hz, rfl⟩, ha _⟩

omit [Fintype V] in
private lemma voltageWalk_repeat {α : V → V → Γ} {l : ℕ} {x : V} {a : Γ}
    (ha : ∀ g, voltageWalk (voltageLift G Γ α) l (x,g) (x,g*a)) (r : ℕ) :
    voltageWalk (voltageLift G Γ α) (l*r) (x,1) (x,a^r) := by
  induction r with
  | zero => rw [mul_zero, pow_zero]; rfl
  | succ r ih =>
    rw [Nat.mul_succ, pow_succ]
    exact voltageWalk_add ih (ha _)

variable [Fintype Γ] {α : V → V → Γ}

/-- Largest deck element order, with no commutativity assumption. -/
noncomputable def voltageMaxOrder (Γ : Type*) [Group Γ] [Fintype Γ] : ℕ :=
  univ.sup (fun a : Γ => orderOf a)

omit [Fintype V] in
/-- Every even base return, in particular a shortest one, gives the
order bound by repeating its lift until the initial sheet recurs. -/
theorem voltageLift_even_order (hf : VoltageQFree q G α)
    {x : V} {h : ℕ} (hh : 0 < h) (p : voltageWalk G (2*h) x x) :
    q + 1 ≤ 2*h*voltageMaxOrder Γ := by
  obtain ⟨a, ha⟩ := voltageWalk_lift α p
  have he : orderOf a ≤ voltageMaxOrder Γ := le_sup (f := fun a : Γ => orderOf a) (mem_univ a)
  have hm : q < 2*h*orderOf a := by
    by_contra! hle
    have hu := voltageWalk_repeat ha (orderOf a)
    rw [pow_orderOf_eq_one] at hu
    exact hf _ (Nat.mul_pos (by omega) (orderOf_pos a)) hle _ hu
  exact Nat.succ_le_of_lt (hm.trans_le (Nat.mul_le_mul_left _ he))

omit [Fintype V] in
/-- The shortest-even-return criterion for noncyclic deck groups. -/
theorem voltageLift_even_card (hf : VoltageQFree q G α)
    (hΓ : ∀ a : Γ, orderOf a ≤ Fintype.card Γ / 2)
    {x : V} {h : ℕ} (hh : 0 < h) (p : voltageWalk G (2*h) x x) :
    q + 1 ≤ Fintype.card Γ * h := by
  have he : voltageMaxOrder Γ ≤ Fintype.card Γ / 2 := by
    unfold voltageMaxOrder
    exact Finset.sup_le fun a _ => hΓ a
  calc
    _ ≤ 2*h*voltageMaxOrder Γ := voltageLift_even_order hf hh p
    _ = (2*voltageMaxOrder Γ)*h := by ring
    _ ≤ _ := Nat.mul_le_mul_right h (by omega)

/-- Sum all lifted row scores over a fibre. Each voltage permutes the
sheets over the target, without any condition on the lifted weights. -/
theorem voltageLift_fiber_sum (G : V → V → Prop) (α : V → V → Γ) (q : ℕ)
    (w : V × Γ → ℝ) (i : V) :
    (∑ g : Γ, (w (i,g) + (q : ℝ) * ∑ y, if voltageLift G Γ α (i,g) y then w y else 0)) =
      (∑ g, w (i,g)) + q * ∑ j, if G i j then ∑ g, w (j,g) else 0 := by
  rw [sum_add_distrib, ← mul_sum]
  congr 2
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : G i j
  · simp only [voltageLift, hij, true_and, ↓reduceIte, sum_ite_eq', mem_univ]
    exact Equiv.sum_comp (Equiv.mulRight (α i j)) (fun g => w (j,g))
  · simp [voltageLift, hij]

private lemma voltage_base_bound [Nonempty V] (hf : VoltageQFree q G α)
    (hΓ : ∀ a : Γ, orderOf a ≤ Fintype.card Γ / 2) (hout : ∀ i, ∃ j, G i j)
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∃ i, u i + q * (∑ j, if G i j then u j else 0) ≤ (Fintype.card Γ : ℝ) * ∑ j, u j := by
  let k := Fintype.card Γ
  have hk : 0 < k := Fintype.card_pos
  let h := q / k + 1
  have hq : q < h*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hB : noEvenClosedWalkLt (2*h) G := by
    intro j hj hlt i p
    have hm := voltageLift_even_card hf hΓ hj p
    have hjq : j*k ≤ q := (Nat.le_div_iff_mul_le hk).mp (by unfold h at hlt; omega)
    rw [Nat.mul_comm] at hjq
    change q+1 ≤ k*j at hm
    omega
  let A (i j : V) : ℕ := if G i j then 1 else 0
  let t (i : V) := u i + (q : ℝ) * ∑ j, (A i j : ℝ) * u j
  obtain ⟨i, _, hi⟩ := exists_min_image univ t univ_nonempty
  have hc (i j : V) : A i j ≤ 1 := by unfold A; split <;> omega
  have ha (i j : V) : 0 < A i j → G i j := by
    intro hij
    by_contra hn
    simp [A, hn] at hij
  have hb := evenReturn_columnCaps hB hout q A (fun _ => 1) hc ha u hu
    (fun j => hi j (mem_univ j))
  have hp : (0 : ℝ) < h := by unfold h; positivity
  have hq' : (1 : ℝ) + q ≤ (h : ℝ) * k := by
    rw [add_comm]; exact_mod_cast (show q + 1 ≤ h * k from hq)
  have ht : t i ≤ (k : ℝ) * ∑ j, u j := by
    apply le_of_mul_le_mul_left _ hp
    apply hb.trans
    simp only [Nat.cast_one, mul_one, ← mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq' (sum_nonneg fun j _ => hu j)
  refine ⟨i, ?_⟩
  simpa [t, A, ite_mul, k] using ht

/-- Weighted binary CH for any regular lift of a simple base whose
deck element orders are bounded by half the group cardinality. -/
theorem voltageLift_weightedCH [Nonempty V] (hf : VoltageQFree q G α)
    (hΓ : ∀ a : Γ, orderOf a ≤ Fintype.card Γ / 2)
    (w : V × Γ → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ x, w x + q * (∑ y, if voltageLift G Γ α x y then w y else 0) ≤ ∑ y, w y := by
  by_cases hout : ∀ i, ∃ j, G i j
  · obtain ⟨i, hi⟩ := voltage_base_bound hf hΓ hout (fun j => ∑ g, w (j,g))
      (fun j => sum_nonneg fun g _ => hw _)
    rw [← voltageLift_fiber_sum G α q w i] at hi
    have he : (∑ i, ∑ g, w (i,g)) = ∑ x, w x := (Fintype.sum_prod_type w).symm
    rw [he] at hi
    by_contra! hbad
    have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := Γ))
      (fun g _ => hbad (i,g))
    rw [sum_const, card_univ, nsmul_eq_mul] at hlt
    exact hlt.not_ge hi
  · push Not at hout
    obtain ⟨i, hi⟩ := hout
    refine ⟨(i,1), ?_⟩
    simpa only [voltageLift, hi, false_and, ↓reduceIte, sum_const_zero, mul_zero, add_zero] using
      (single_le_sum (f := w) (fun j _ => hw j) (mem_univ (i,1)))

/-- A noncyclic group has only proper cyclic subgroups, of index at least two. -/
theorem voltage_order_le_half (hΓ : ¬ IsCyclic Γ) (a : Γ) :
    orderOf a ≤ Fintype.card Γ / 2 := by
  have hlt : orderOf a < Fintype.card Γ := by
    apply lt_of_not_ge
    intro h
    exact hΓ (isCyclic_of_card_le_orderOf a (by simpa only [Nat.card_eq_fintype_card] using h))
  obtain ⟨k, he⟩ := orderOf_dvd_card (x := a)
  have hk : 2 ≤ k := by
    by_contra! hn
    have hcontra : Fintype.card Γ ≤ orderOf a := by
      rw [he]
      simpa only [mul_one] using Nat.mul_le_mul_left (orderOf a) (show k ≤ 1 by omega)
    exact hlt.not_ge hcontra
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [he]
  exact Nat.mul_le_mul_left _ hk

/-- Relabel a regular lift by an arbitrary vertex equivalence and recover
the exact walk and neighbourhood conventions of `OrientedDigraph`. -/
theorem noncyclicVoltageCover_implies_weightedCH {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hf : ¬ D.hasDirectedCycleLe q) (hΓ : ¬ IsCyclic Γ)
    (G : V → V → Prop) (α : V → V → Γ) (e : V × Γ ≃ Fin n)
    (he : ∀ x y, D.adj (e x) (e y) = true ↔ voltageLift G Γ α x y) :
    WeightedBinCH q D := by
  have : Nonempty V := ⟨(e.symm ⟨0, hn⟩).1⟩
  have hl : VoltageQFree q G α := by
    have transfer {k : ℕ} {x y} (p : voltageWalk (voltageLift G Γ α) k x y) :
        D.hasWalk k (e x) (e y) := by
      induction k generalizing x with
      | zero => change x = y at p; subst x; rfl
      | succ k ih =>
        obtain ⟨z, hz, pz⟩ := p
        exact ⟨e z, (he x z).mpr hz, ih pz⟩
    exact fun k hk hkq x p => hf ⟨k, hk, hkq, e x, transfer p⟩
  intro w hw
  obtain ⟨x, hx⟩ := voltageLift_weightedCH hl (voltage_order_le_half hΓ)
    (fun z => w (e z)) (fun z => hw _)
  refine ⟨e x, ?_⟩
  rw [OrientedDigraph.outNbrs, sum_filter, ← Equiv.sum_comp e w,
    ← Equiv.sum_comp e (fun y => if D.adj (e x) y = true then w y else 0)]
  simp only [he]
  exact hx

end EvenReturns

/-! ## The free-input channel certificate (DATG 8, Theorem 11)

A zero input mass needs no logarithmic estimate. At a positive input, equality
of output marginals excludes every zero-weight output from the second channel.
-/

section ChannelBound

variable {n q : ℕ} {D : OrientedDigraph n}

/-- Stochastic rows supported on a specified relation. -/
def DATGChannel (R : Fin n → Fin n → Prop) (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ ∀ i j, ¬ R i j → P i j = 0

/-- Mean Shannon row entropy in nats, including zero entries. -/
noncomputable def datgChannelEntropy (μ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, μ i * ∑ j, -(P i j * Real.log (P i j))

/-- Both channels have the same input and output marginals. -/
def HasFreeInputEntropyGap (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ P, DATGChannel (fun i j => D.adj i j = true) P →
    ∃ μ Q, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧ DATGChannel (· ≠ ·) Q ∧
      (∀ j, ∑ i, μ i * Q i j = ∑ i, μ i * P i j) ∧
      Real.log q ≤ datgChannelEntropy μ Q - datgChannelEntropy μ P

private noncomputable def channelValue (w p : Fin n → ℝ) : ℝ :=
  ∑ j, p j * (Real.log (w j) - Real.log (p j))

private lemma channel_gibbs {w p : Fin n → ℝ} {b : ℝ} (hb : 0 < b)
    (hw : ∀ j, 0 ≤ w j) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (hsup : ∀ j, 0 < p j → 0 < w j) (i : Fin n) (hi : p i = 0)
    (hlt : (∑ j, w j) - w i < b) : channelValue w p < Real.log b := by
  have hpt (j : Fin n) :
      p j * (Real.log (w j) - Real.log (p j)) ≤
      p j * Real.log b + ((if j = i then 0 else w j) / b - p j) := by
    rcases (hp j).eq_or_lt with hj | hj
    · rw [← hj]
      simp only [zero_mul, sub_zero, zero_add]
      exact div_nonneg (by split <;> simp [hw]) hb.le
    have hj' : j ≠ i := fun he => by rw [he, hi] at hj; exact lt_irrefl _ hj
    rw [ite_eq_right hj']
    have h := Real.log_le_sub_one_of_pos (div_pos (div_pos (hsup j hj) hb) hj)
    rw [Real.log_div (div_pos (hsup j hj) hb).ne' hj.ne',
      Real.log_div (hsup j hj).ne' hb.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hj.le
    rw [mul_sub _ (_ / p j) 1, mul_div_cancel₀ _ hj.ne', mul_one] at h'
    linarith
  have hu := sum_le_sum (s := univ) (fun j _ => hpt j)
  have hiw : (∑ j, if j = i then 0 else w j) = (∑ j, w j) - w i := by
    have he (j : Fin n) : (if j = i then 0 else w j) =
        w j - (if j = i then w j else 0) := by split <;> simp
    simp_rw [he, sum_sub_distrib]
    simp
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, hs, hiw, one_mul] at hu
  exact hu.trans_lt (by linarith [(div_lt_one hb).mpr hlt])

private lemma channel_output_zero {μ w : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    (hm : ∀ i, 0 ≤ μ i) (hq : ∀ i j, 0 ≤ Q i j)
    (h : ∀ j, ∑ i, μ i * Q i j = ∑ i, μ i * P i j)
    (hp : ∀ i j, w j = 0 → P i j = 0) (hw : ∀ j, 0 ≤ w j)
    {i : Fin n} (hi : 0 < μ i) (j : Fin n) (hij : 0 < Q i j) : 0 < w j := by
  by_contra! hle
  have hpos := single_le_sum (f := fun x => μ x * Q x j)
    (fun x _ => mul_nonneg (hm x) (hq x j)) (mem_univ i)
  rw [h, sum_eq_zero (fun x _ => by rw [hp x j (le_antisymm hle (hw j)), mul_zero])] at hpos
  exact (mul_pos hi hij).not_ge hpos

private lemma channel_total (μ w : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    ∑ i, μ i * channelValue w (P i) =
      (∑ j, (∑ i, μ i * P i j) * Real.log (w j)) + datgChannelEntropy μ P := by
  simp only [channelValue, datgChannelEntropy, mul_neg, sub_eq_add_neg, sum_add_distrib,
    mul_add, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (f := fun i j => μ i * (P i j * Real.log (w j)))]

/-- Sufficiency in the free-input entropy criterion, including boundary weights. -/
theorem channelEntropy_implies_weightedCH (hq : 2 ≤ q)
    (h : HasFreeInputEntropyGap q D) : WeightedBinCH q D := by
  intro w hw
  by_contra! bad
  let a (i) := ∑ j ∈ D.outNbrs i, w j
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ha (i) : 0 < a i := by
    have hi := single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)
    exact pos_of_mul_pos_right (show 0 < (q : ℝ) * a i by unfold a; linarith [bad i]) hq'.le
  let P := fun i j => if D.adj i j = true then w j / a i else 0
  have hp : DATGChannel (fun i j => D.adj i j = true) P := by
    refine ⟨fun i j => ?_, fun i => ?_, fun i j hij => ite_eq_right hij⟩
    · unfold P
      split
      · exact div_nonneg (hw j) (ha i).le
      · exact le_rfl
    · unfold P
      rw [← sum_filter, ← sum_div]
      exact div_self (ha i).ne'
  have hp0 (i j) (hj : w j = 0) : P i j = 0 := by simp [P, hj]
  have hv (i) : channelValue w (P i) = Real.log (a i) := by
    calc
      _ = ∑ j, P i j * Real.log (a i) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : w j = 0
        · rw [hp0 _ _ hj, zero_mul, zero_mul]
        by_cases hij : D.adj i j = true
        · simp only [P, ite_eq_left hij, Real.log_div hj (ha i).ne', sub_sub_cancel]
        · rw [hp.2.2 i j hij, zero_mul, zero_mul]
      _ = _ := by rw [← sum_mul, hp.2.1, one_mul]
  obtain ⟨μ, Q, hm, hs, hc, he, hg⟩ := h P hp
  have hi (i) (hmi : 0 < μ i) :
      μ i * channelValue w (Q i) < μ i * Real.log q + μ i * channelValue w (P i) := by
    have hb : (∑ j, w j) - w i < (q : ℝ) * a i := by unfold a; linarith [bad i]
    have ht := channel_gibbs (mul_pos hq' (ha i)) hw (hc.1 i) (hc.2.1 i)
      (channel_output_zero hm hc.1 he hp0 hw hmi) i (hc.2.2 i i (by simp)) hb
    rw [Real.log_mul hq'.ne' (ha i).ne'] at ht
    rw [hv, ← mul_add]
    exact mul_lt_mul_of_pos_left ht hmi
  obtain ⟨i, him⟩ : ∃ i, 0 < μ i := by
    by_contra! hneg
    linarith [sum_nonpos (s := univ) (fun j _ => hneg j)]
  have ht := sum_lt_sum (s := univ)
    (fun j _ => match (hm j).eq_or_lt with
      | .inl hj => by rw [← hj, zero_mul, zero_mul, zero_mul, zero_add]
      | .inr hj => (hi j hj).le)
    ⟨i, mem_univ _, hi i him⟩
  rw [sum_add_distrib, ← sum_mul, hs, one_mul, channel_total, channel_total] at ht
  simp_rw [he] at ht
  linarith

end ChannelBound

end DATG.Capstone
