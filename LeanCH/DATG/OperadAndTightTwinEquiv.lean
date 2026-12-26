import LeanCH.DATG.Core

/-!
# Binary CH, heterogeneous substitution and the tight twin criterion

The graph, walk and cutoff conventions are those of `Core`. The two universal
equivalences use nonempty graphs. A strict price is amplified by replacing each
vertex with a tight interval graph. The converse twin construction uses a
regular strong core and redirects selected arcs to extra vertices.

The minimum-order reduction supplies both positive equalizers. Only the
two-sided irregularity conclusion also minimizes the number of arcs.

Sources: DATG 15 §§1, 3, DATG 4 §§8–9, and Wave 2, no. 5, Corollary A′.
-/

open Finset

namespace DATG.Capstone

variable {n m q : ℕ}

/-- Binary CH for one graph, with arbitrary nonnegative masses. -/
def WeightedBinaryCH (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
    ∃ i, w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j ≤ ∑ j, w j

/-- A probability on rows whose load at each column is at most one. -/
def HasCHDualCert (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ j, p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i ≤ 1

def DATGStrong (D : OrientedDigraph n) : Prop :=
  ∀ i j, ∃ k, D.hasWalk k i j

def HasOpenOutTwin (D : OrientedDigraph n) : Prop :=
  ∃ u v, u ≠ v ∧ D.outNbrs u = D.outNbrs v

def HasOutDomination (D : OrientedDigraph n) : Prop :=
  ∃ u v, u ≠ v ∧ D.outNbrs u ⊆ D.outNbrs v

structure MinimalBinaryFailure (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop where
  pos : 0 < n
  free : ¬ D.hasDirectedCycleLe q
  bad : ¬ WeightedBinaryCH q D
  smaller : ∀ m, 0 < m → m < n → ∀ E : OrientedDigraph m,
    ¬ E.hasDirectedCycleLe q → WeightedBinaryCH q E

/-- Reversal in the binary game. It interchanges row and column inequalities. -/
def binaryReverse (D : OrientedDigraph n) : OrientedDigraph n where
  adj i j := D.adj j i
  irrefl := D.irrefl
  antisymm i j := D.antisymm j i

def binaryInduce (D : OrientedDigraph n) (f : Fin m → Fin n) : OrientedDigraph m where
  adj i j := D.adj (f i) (f j)
  irrefl i := D.irrefl (f i)
  antisymm i j := D.antisymm (f i) (f j)

lemma binaryWalkMap {D : OrientedDigraph n} {E : OrientedDigraph m}
    (f : Fin n → Fin m) (hf : ∀ i j, D.adj i j = true → E.adj (f i) (f j) = true)
    {k : ℕ} {i j : Fin n} (h : D.hasWalk k i j) : E.hasWalk k (f i) (f j) := by
  induction k generalizing i with
  | zero => exact congrArg f (show i = j from h)
  | succ k ih =>
    obtain ⟨u, a, b⟩ := h
    exact ⟨f u, hf _ _ a, ih b⟩

lemma binaryInduce_qfree {D : OrientedDigraph n} (h : ¬ D.hasDirectedCycleLe q)
    (f : Fin m → Fin n) : ¬ (binaryInduce D f).hasDirectedCycleLe q := by
  rintro ⟨k, hk, hq, v, hv⟩
  exact h ⟨k, hk, hq, f v, binaryWalkMap f (fun _ _ a => a) hv⟩

lemma binary_out_sum (D : OrientedDigraph n) (w : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ D.outNbrs i, w j = ∑ j, D.adjMat i j * w j := by
  simp [OrientedDigraph.outNbrs, sum_filter, OrientedDigraph.adjMat, ite_mul]

lemma binary_in_sum (D : OrientedDigraph n) (p : Fin n → ℝ) (j : Fin n) :
    ∑ i ∈ D.inNbrs j, p i = ∑ i, p i * D.adjMat i j := by
  simp [OrientedDigraph.inNbrs, sum_filter, OrientedDigraph.adjMat, mul_ite]

lemma binary_score_pairing (D : OrientedDigraph n) (q : ℕ) (p w : Fin n → ℝ) :
    ∑ i, p i * (w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) =
    ∑ j, (p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i) * w j := by
  simp only [binary_out_sum, binary_in_sum, mul_add, add_mul, sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma binary_average_witness {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (f : Fin n → ℝ) : ∃ i, f i ≤ ∑ j, p j * f j := by
  have hex : ∃ i, 0 < p i := by
    by_contra! h
    have := sum_nonpos (s := univ) fun i _ => h i
    linarith
  obtain ⟨i, hi⟩ := hex
  by_contra! h
  have hl := sum_lt_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hp j))
    ⟨i, mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← Finset.sum_mul, hp1, one_mul] at hl
  exact lt_irrefl _ hl

theorem hasCHDualCert_implies_weightedBinaryCH {D : OrientedDigraph n}
    (h : HasCHDualCert q D) : WeightedBinaryCH q D := by
  obtain ⟨p, hp, hp1, hcol⟩ := h
  intro w hw
  obtain ⟨i, hi⟩ := binary_average_witness hp hp1
    (fun i => w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j)
  refine ⟨i, hi.trans ?_⟩
  rw [binary_score_pairing]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (hcol j) (hw j)).trans_eq (one_mul _)

theorem weightedBinaryCH_implies_literalOrder {D : OrientedDigraph n} {d : ℕ}
    (h : WeightedBinaryCH q D) (hd : ∀ i, d ≤ D.outDeg i) : q * d + 1 ≤ n := by
  obtain ⟨i, hi⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hi
  rw [add_comm] at hi
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left q (hd i)) 1).trans (by
    unfold OrientedDigraph.outDeg
    exact_mod_cast hi)

/-- A single induced restriction can be used both for a closed set and for a support. -/
private lemma binary_restrict_row {D : OrientedDigraph n} (S : Finset (Fin n))
    (e : Fin S.card ≃ S)
    (h : WeightedBinaryCH q (binaryInduce D fun i => (e i).val))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i ∈ S, w i + (q : ℝ) * ∑ j ∈ S, (if D.adj i j then w j else 0) ≤ ∑ j ∈ S, w j := by
  have hs (f : Fin n → ℝ) : ∑ i, f (e i) = ∑ j ∈ S, f j := by
    rw [e.sum_comp (fun i : S => f i)]
    exact S.sum_attach f
  obtain ⟨i, hi⟩ := h (fun i => w (e i)) fun i => hw _
  refine ⟨e i, (e i).property, ?_⟩
  rw [OrientedDigraph.outNbrs, sum_filter] at hi
  dsimp only [binaryInduce] at hi
  rw [← hs, ← hs w]
  exact hi

theorem weightedBinaryCH_of_sink_component {D : OrientedDigraph n} (S : Finset (Fin n))
    (e : Fin S.card ≃ S) (hs : ∀ i ∈ S, D.outNbrs i ⊆ S)
    (h : WeightedBinaryCH q (binaryInduce D fun i => (e i).val)) :
    WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨i, hi, hrow⟩ := binary_restrict_row S e h w hw
  have he : S.filter (fun j => D.adj i j = true) = D.outNbrs i := by
    ext j
    exact ⟨fun a => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp a).2⟩,
      fun a => mem_filter.mpr ⟨hs i hi a, (mem_filter.mp a).2⟩⟩
  rw [← sum_filter, he] at hrow
  exact ⟨i, hrow.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hw j))⟩

theorem hasCHDualCert_of_sink {D : OrientedDigraph n} {i : Fin n}
    (hi : D.outNbrs i = ∅) : HasCHDualCert q D := by
  refine ⟨fun j => if i = j then 1 else 0, fun j => by dsimp only; split <;> norm_num, by simp, ?_⟩
  intro j
  have hij : i ∉ D.inNbrs j := by
    intro a
    have b : j ∈ D.outNbrs i := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp a).2⟩
    simp [hi] at b
  simp [sum_ite_eq, hij]
  split <;> norm_num

theorem weightedBinaryCH_of_sink {D : OrientedDigraph n} {i : Fin n}
    (hi : D.outNbrs i = ∅) : WeightedBinaryCH q D :=
  hasCHDualCert_implies_weightedBinaryCH (hasCHDualCert_of_sink hi)

private lemma binary_smaller_row {D : OrientedDigraph n} (h : MinimalBinaryFailure q D)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hlt : S.card < n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i ∈ S, w i + (q : ℝ) * ∑ j ∈ S, (if D.adj i j then w j else 0) ≤ ∑ j ∈ S, w j := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact binary_restrict_row S e (h.smaller _ (card_pos.mpr hne) hlt _
    (binaryInduce_qfree h.free _)) w hw

theorem minimalBinaryFailure_support {D : OrientedDigraph n} (h : MinimalBinaryFailure q D)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hbad : ∀ i, ∑ j, w j < w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) :
    ∀ i, 0 < w i := by
  let S := univ.filter fun i => 0 < w i
  have hs (j : Fin n) (hj : j ∉ S) : w j = 0 :=
    le_antisymm (le_of_not_gt fun a => hj (mem_filter.mpr ⟨mem_univ _, a⟩)) (hw j)
  have hne : S.Nonempty := by
    by_contra he
    have hz : ∀ j, w j = 0 := fun j => hs j (fun hj => he ⟨j, hj⟩)
    simpa [hz] using hbad ⟨0, h.pos⟩
  intro j
  by_contra hj
  have hlt : S.card < n := by
    simpa using card_lt_card (show S ⊂ univ from ⟨subset_univ _, fun a =>
      hj (mem_filter.mp (a (mem_univ j))).2⟩)
  obtain ⟨i, _, hi⟩ := binary_smaller_row h hne hlt w hw
  rw [sum_subset (subset_univ S) (fun x _ hx => hs x hx) (f := w),
    sum_subset (subset_univ S) (fun x _ hx => by simp [hs x hx])
      (f := fun x => if D.adj i x then w x else 0), ← sum_filter] at hi
  exact (hbad i).not_ge hi

theorem minimalBinaryFailure_strong {D : OrientedDigraph n} (h : MinimalBinaryFailure q D) :
    DATGStrong D := by
  classical
  intro x y
  by_contra hn
  let S := univ.filter fun i => ¬ ∃ k, D.hasWalk k i y
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _, hn⟩
  have hlt : S.card < n := by
    simpa using card_lt_card (show S ⊂ univ from ⟨subset_univ _, fun a =>
      (mem_filter.mp (a (mem_univ y))).2 ⟨0, rfl⟩⟩)
  have hs : ∀ i ∈ S, D.outNbrs i ⊆ S := by
    intro i hi j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨k, hk⟩
    exact (mem_filter.mp hi).2 ⟨k+1, j, (mem_filter.mp hj).2, hk⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact h.bad (weightedBinaryCH_of_sink_component S e hs
    (h.smaller _ (card_pos.mpr ⟨_, hx⟩) hlt _ (binaryInduce_qfree h.free _)))

/-- A module has the same exterior incidences at each of its vertices. -/
def BinaryPrime (D : OrientedDigraph n) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ S.card → S.card < n →
    ¬ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S,
      D.adj x z = D.adj y z ∧ D.adj z x = D.adj z y

/-- Pick an inexpensive representative of the interior and contract onto it. -/
theorem minimalBinaryFailure_prime {D : OrientedDigraph n} (h : MinimalBinaryFailure q D) :
    BinaryPrime D := by
  intro S htwo hlt hmod
  apply h.bad
  intro w hw
  obtain ⟨r, hr, hrow⟩ := binary_smaller_row h (S := S) (card_pos.mp (by omega)) hlt w hw
  let T := insert r Sᶜ
  let b : Fin n → ℝ := fun j => if j = r then ∑ k ∈ S, w k else w j
  have hb : ∀ j, 0 ≤ b j := fun j => by
    dsimp [b]
    split
    · exact sum_nonneg fun k _ => hw k
    · exact hw j
  have hrc : r ∉ Sᶜ := by simpa using hr
  have ht : T.card < n := by
    rw [show T = insert r Sᶜ from rfl, card_insert_of_notMem hrc, card_compl, Fintype.card_fin]
    omega
  have bout (j : Fin n) (hj : j ∈ Sᶜ) : b j = w j := by
    have hne : j ≠ r := fun e => mem_compl.mp hj (e ▸ hr)
    simp [b, hne]
  obtain ⟨i, hi, hirow⟩ := binary_smaller_row h (show T.Nonempty from ⟨r, mem_insert_self ..⟩)
    ht b hb
  have htotal : ∑ j ∈ T, b j = ∑ j, w j := by
    rw [show T = insert r Sᶜ from rfl, sum_insert hrc,
      sum_congr rfl bout, show b r = ∑ k ∈ S, w k by simp [b], sum_add_sum_compl]
  have hout : ∑ j ∈ Sᶜ, (if D.adj i j then b j else 0) =
      ∑ j ∈ Sᶜ, (if D.adj i j then w j else 0) :=
    sum_congr rfl fun j hj => by rw [bout j hj]
  rw [htotal, show T = insert r Sᶜ from rfl, sum_insert hrc, hout,
    show b r = ∑ k ∈ S, w k by simp [b]] at hirow
  refine ⟨i, ?_⟩
  rw [OrientedDigraph.outNbrs, sum_filter, ← sum_add_sum_compl S]
  rcases mem_insert.mp hi with he | hi
  · subst i
    simp only [D.irrefl, Bool.false_eq_true, ↓reduceIte, zero_add,
      show b r = ∑ k ∈ S, w k by simp [b]] at hirow
    rw [mul_add, ← add_assoc]
    exact (add_le_add hrow le_rfl).trans hirow
  · rw [bout i hi] at hirow
    have he : ∑ j ∈ S, (if D.adj i j then w j else 0) =
        if D.adj i r then ∑ j ∈ S, w j else 0 := by
      calc
        _ = ∑ j ∈ S, (if D.adj i r then w j else 0) :=
          sum_congr rfl fun j hj => by rw [(hmod j hj r hr i (mem_compl.mp hi)).2]
        _ = _ := by by_cases hh : D.adj i r = true <;> simp [hh]
    rw [he]
    exact hirow

private lemma binary_change_tail {D : OrientedDigraph n} {u v j : Fin n}
    (hdom : D.outNbrs u ⊆ D.outNbrs v) {k : ℕ} (hk : 0 < k) (hw : D.hasWalk k u j) :
    D.hasWalk k v j := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a, ha, h⟩ := hw
    exact ⟨a, (mem_filter.mp (hdom (mem_filter.mpr ⟨mem_univ _, ha⟩))).2, h⟩

private lemma binary_shortcut {D E : OrientedDigraph n} {u v : Fin n}
    (hne : u ≠ v) (hdom : D.outNbrs u ⊆ D.outNbrs v)
    (he : ∀ i j, E.adj i j = true ↔ D.adj i j = true ∨ i = v ∧ j = u)
    {k : ℕ} {i j : Fin n} (h : E.hasWalk k i j) :
    (∃ t ≤ k, (0 < k → 0 < t) ∧ D.hasWalk t i j) ∨
      (j = u ∧ ∃ t < k, D.hasWalk t i v) := by
  induction k generalizing i with
  | zero => exact Or.inl ⟨0, le_rfl, id, h⟩
  | succ k ih =>
    obtain ⟨a, ha, hw⟩ := h
    rcases (he i a).mp ha with had | ⟨hi, ha⟩
    · rcases ih hw with ⟨t, ht, _, hp⟩ | ⟨hju, t, ht, hp⟩
      · exact Or.inl ⟨t+1, by omega, fun _ => Nat.succ_pos _, a, had, hp⟩
      · exact Or.inr ⟨hju, t+1, by omega, a, had, hp⟩
    · subst i a
      rcases ih hw with ⟨t, ht, _, hp⟩ | ⟨hju, t, ht, hp⟩
      · cases t with
        | zero => exact Or.inr ⟨(show u = j from hp).symm, 0, by omega, rfl⟩
        | succ t => exact Or.inl ⟨t+1, by omega, fun _ => by omega,
            binary_change_tail hdom (by omega) hp⟩
      · have ht' : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact hne hp)
        exact Or.inr ⟨hju, t, by omega, binary_change_tail hdom ht' hp⟩

theorem binary_safe_insertion {D : OrientedDigraph n} {u v : Fin n} (hne : u ≠ v)
    (hdom : D.outNbrs u ⊆ D.outNbrs v) (hfree : ¬ D.hasDirectedCycleLe q) :
    ∃ E : OrientedDigraph n, (¬ E.hasDirectedCycleLe q) ∧
      (∀ i j, E.adj i j = true ↔ D.adj i j = true ∨ i = v ∧ j = u) := by
  have huv : D.adj u v ≠ true := by
    intro a
    have b := (mem_filter.mp (hdom (mem_filter.mpr ⟨mem_univ _, a⟩))).2
    simp [D.irrefl] at b
  let E : OrientedDigraph n := {
    adj := fun i j => decide (D.adj i j = true ∨ i = v ∧ j = u)
    irrefl := fun i => by simp [D.irrefl]; grind
    antisymm := by
      intro i j
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      rintro (h | ⟨hi,hj⟩) (a | ⟨hj',hi'⟩)
      · simp [D.antisymm i j h] at a
      · exact huv (hi' ▸ hj' ▸ h)
      · exact huv (hi ▸ hj ▸ a)
      · exact hne (hi'.symm.trans hi) }
  have he : ∀ i j, E.adj i j = true ↔ D.adj i j = true ∨ i = v ∧ j = u :=
    fun _ _ => by simp [E]
  refine ⟨E, ?_, he⟩
  rintro ⟨k, hk, hkq, i, hw⟩
  rcases binary_shortcut hne hdom he hw with ⟨t, ht, hp, ha⟩ | ⟨hi, t, ht, ha⟩
  · exact hfree ⟨t, hp hk, ht.trans hkq, i, ha⟩
  · subst i
    have ht' : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact hne ha)
    exact hfree ⟨t, ht', by omega, v, binary_change_tail hdom ht' ha⟩

/-! ### Heterogeneous substitution -/

section LexSubstitution

variable {s : Fin m → ℕ} (G : OrientedDigraph m) (H : (i : Fin m) → OrientedDigraph (s i))

noncomputable def lexLeafEquiv (s : Fin m → ℕ) :
    (Σ i, Fin (s i)) ≃ Fin (∑ i, s i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

noncomputable def lexLeaf (i : Fin m) (a : Fin (s i)) : Fin (∑ j, s j) :=
  lexLeafEquiv s ⟨i, a⟩

private def lexEdge (x y : Σ i, Fin (s i)) : Bool :=
  if h : x.1 = y.1 then (H y.1).adj (h ▸ x.2) y.2 else G.adj x.1 y.1

private lemma lexEdge_oneWay (x y : Σ i, Fin (s i)) :
    lexEdge G H x y = true → lexEdge G H y x = false := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  by_cases h : i = j
  · subst j
    simpa [lexEdge] using (H i).antisymm a b
  · simpa [lexEdge, h, Ne.symm h] using G.antisymm i j

/-- Transport the disjoint union of the fibers to the canonical finite ordinal. -/
noncomputable def lexSubstDigraph : OrientedDigraph (∑ i, s i) where
  adj i j := lexEdge G H ((lexLeafEquiv s).symm i) ((lexLeafEquiv s).symm j)
  irrefl i := by simp [lexEdge, OrientedDigraph.irrefl]
  antisymm _ _ := lexEdge_oneWay G H _ _

lemma lexLeaf_surjective (x : Fin (∑ j, s j)) :
    ∃ (i : Fin m) (a : Fin (s i)), lexLeaf (s := s) i a = x := by
  obtain ⟨⟨i,a⟩, hx⟩ := (lexLeafEquiv s).surjective x
  exact ⟨i,a,hx⟩

lemma lexSubst_internal (i : Fin m) (a b : Fin (s i)) :
    (lexSubstDigraph G H).adj (lexLeaf (s := s) i a) (lexLeaf (s := s) i b) =
      (H i).adj a b := by
  simp only [lexLeaf, lexSubstDigraph, Equiv.symm_apply_apply]
  simp [lexEdge]

lemma lexSubst_external {i j : Fin m} (h : i ≠ j) (a : Fin (s i)) (b : Fin (s j)) :
    (lexSubstDigraph G H).adj (lexLeaf (s := s) i a) (lexLeaf (s := s) j b) =
      G.adj i j := by simp [lexLeaf, lexSubstDigraph, lexEdge, h]

/-- Compress a walk, retaining its length exactly when it stays in a single fiber. -/
private lemma lexSubst_project {k : ℕ} {i j : Fin m} {a : Fin (s i)} {b : Fin (s j)}
    (hw : (lexSubstDigraph G H).hasWalk k (lexLeaf (s := s) i a) (lexLeaf (s := s) j b)) :
    (∃ h : i = j, (H j).hasWalk k (h ▸ a) b) ∨
    (∃ t, 0 < t ∧ t ≤ k ∧ G.hasWalk t i j) := by
  induction k generalizing i a with
  | zero =>
    have he : (⟨i,a⟩ : Σ i, Fin (s i)) = ⟨j,b⟩ := (lexLeafEquiv s).injective hw
    cases he
    exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, htail⟩ := hw
    obtain ⟨r,c,rfl⟩ := lexLeaf_surjective (s := s) z
    by_cases h : i = r
    · subst r
      rw [lexSubst_internal] at hz
      rcases ih htail with ⟨he, ht⟩ | ⟨t, ht, htk, hp⟩
      · subst j
        exact Or.inl ⟨rfl, c, hz, ht⟩
      · exact Or.inr ⟨t, ht, by omega, hp⟩
    · rw [lexSubst_external G H h] at hz
      rcases ih htail with ⟨he, _⟩ | ⟨t, _, htk, hp⟩
      · subst r
        exact Or.inr ⟨1, by omega, by omega, j, hz, rfl⟩
      · exact Or.inr ⟨t+1, by omega, by omega, r, hz, hp⟩

theorem lexSubstDigraph_qfree_iff (hs : ∀ i, 0 < s i) :
    (¬ (lexSubstDigraph G H).hasDirectedCycleLe q) ↔
      (¬ G.hasDirectedCycleLe q) ∧ ∀ i, ¬ (H i).hasDirectedCycleLe q := by
  constructor
  · intro h
    constructor
    · rintro ⟨k, hk, hq, i, hi⟩
      let f := fun j => lexLeaf (s := s) j ⟨0, hs j⟩
      refine h ⟨k, hk, hq, f i, binaryWalkMap f ?_ hi⟩
      intro u v ha
      have huv : u ≠ v := by rintro rfl; simp [G.irrefl] at ha
      exact (lexSubst_external G H huv _ _).trans ha
    · rintro i ⟨k, hk, hq, a, ha⟩
      exact h ⟨k, hk, hq, lexLeaf (s := s) i a, binaryWalkMap (lexLeaf (s := s) i)
        (fun u v hu => (lexSubst_internal G H i u v).trans hu) ha⟩
  · rintro ⟨hg, hh⟩ ⟨k, hk, hq, z, hz⟩
    obtain ⟨i,a,rfl⟩ := lexLeaf_surjective (s := s) z
    rcases lexSubst_project G H hz with ⟨he, h⟩ | ⟨t, ht, htk, h⟩
    · exact hh i ⟨k, hk, hq, a, h⟩
    · exact hg ⟨t, ht, htk.trans hq, i, h⟩

lemma lexLeaf_sum {R : Type*} [AddCommMonoid R] (w : Fin (∑ j, s j) → R) :
    ∑ x, w x = ∑ i, ∑ a : Fin (s i), w (lexLeaf (s := s) i a) := by
  rw [← (lexLeafEquiv s).sum_comp w, Fintype.sum_sigma]
  rfl

/-- A row is the sum of the internal row and the full masses of external blocks. -/
lemma lexSubst_out_sum {R : Type*} [AddCommMonoid R]
    (w : Fin (∑ j, s j) → R) (i : Fin m) (a : Fin (s i)) :
    ∑ y ∈ (lexSubstDigraph G H).outNbrs (lexLeaf (s := s) i a), w y =
      (∑ b ∈ (H i).outNbrs a, w (lexLeaf (s := s) i b)) +
        ∑ j ∈ G.outNbrs i, ∑ b : Fin (s j), w (lexLeaf (s := s) j b) := by
  simp only [OrientedDigraph.outNbrs, sum_filter]
  rw [lexLeaf_sum (s := s)]
  let f := fun j => if i = j then
    ∑ b : Fin (s i), (if (H i).adj a b then w (lexLeaf (s := s) i b) else 0) else 0
  have hf : ∑ j, f j =
      ∑ b : Fin (s i), (if (H i).adj a b then w (lexLeaf (s := s) i b) else 0) := by
    simp [f]
  rw [← hf, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [lexSubst_internal, f, G.irrefl]
  · by_cases h : G.adj i j = true <;> simp [lexSubst_external G H hij, f, hij, h]

lemma lexSubst_in_sum {R : Type*} [AddCommMonoid R]
    (w : Fin (∑ j, s j) → R) (i : Fin m) (a : Fin (s i)) :
    ∑ y ∈ (lexSubstDigraph G H).inNbrs (lexLeaf (s := s) i a), w y =
      (∑ b ∈ (H i).inNbrs a, w (lexLeaf (s := s) i b)) +
        ∑ j ∈ G.inNbrs i, ∑ b : Fin (s j), w (lexLeaf (s := s) j b) := by
  have he : (lexSubstDigraph G H).inNbrs (lexLeaf (s := s) i a) =
      (lexSubstDigraph (binaryReverse G) (fun j => binaryReverse (H j))).outNbrs
        (lexLeaf (s := s) i a) := by
    ext z
    obtain ⟨j,b,rfl⟩ := lexLeaf_surjective (s := s) z
    simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, mem_filter, mem_univ, true_and]
    by_cases h : i = j
    · subst j
      rw [lexSubst_internal, lexSubst_internal]
      rfl
    · rw [lexSubst_external G H (Ne.symm h), lexSubst_external _ _ h]
      rfl
  rw [he, lexSubst_out_sum]
  rfl

theorem lexSubstDigraph_weightedBinaryCH (hg : WeightedBinaryCH q G)
    (hh : ∀ i, WeightedBinaryCH q (H i)) : WeightedBinaryCH q (lexSubstDigraph G H) := by
  intro w hw
  let v := fun i a => w (lexLeaf (s := s) i a)
  obtain ⟨i, hi⟩ := hg (fun i => ∑ a, v i a) (fun i => sum_nonneg fun a _ => hw _)
  obtain ⟨a, ha⟩ := hh i (v i) (fun _ => hw _)
  refine ⟨lexLeaf (s := s) i a, ?_⟩
  rw [lexSubst_out_sum, lexLeaf_sum (s := s) w, mul_add, ← add_assoc]
  exact (add_le_add ha le_rfl).trans hi

theorem lexSubstDigraph_hasCHDualCert (hg : HasCHDualCert q G)
    (hh : ∀ i, HasCHDualCert q (H i)) : HasCHDualCert q (lexSubstDigraph G H) := by
  obtain ⟨p, hp, hsum, hcol⟩ := hg
  unfold HasCHDualCert at hh
  choose u hu hs hc using hh
  let w : Fin (∑ i, s i) → ℝ := fun z =>
    let x := (lexLeafEquiv s).symm z
    p x.1 * u x.1 x.2
  have hw (i : Fin m) (a : Fin (s i)) : w (lexLeaf (s := s) i a) = p i * u i a := by
    unfold w lexLeaf
    rw [Equiv.symm_apply_apply]
  have hw' (i : Fin m) : ∑ a, w (lexLeaf (s := s) i a) = p i := by
    simp only [hw, ← Finset.mul_sum, hs, mul_one]
  refine ⟨w, fun z => mul_nonneg (hp _) (hu _ _), ?_, ?_⟩
  · rw [lexLeaf_sum (s := s) w]
    simp only [hw', hsum]
  · intro z
    obtain ⟨i,a,rfl⟩ := lexLeaf_surjective (s := s) z
    rw [lexSubst_in_sum]
    simp only [hw, ← Finset.mul_sum, hs, mul_one]
    have h := mul_le_mul_of_nonneg_left (hc i a) (hp i)
    linarith only [h, hcol i]

/-- Common-denominator upper approximations to a strict price.
The rational prices are `(⌊N wᵢ⌋ + 1) / N`. We work with their numerators. -/
theorem weightedBinaryCH_failure_integral {D : OrientedDigraph n} (hn : 0 < n)
    (h : ¬ WeightedBinaryCH q D) :
    ∃ a : Fin n → ℕ, (∀ i, 0 < a i) ∧
      ∀ i, (∑ j, a j) + 1 ≤ a i + q * ∑ j ∈ D.outNbrs i, a j := by
  unfold WeightedBinaryCH at h
  push Not at h
  obtain ⟨w, hw, hb⟩ := h
  let gap := fun i => w i + (q : ℝ) * (∑ j ∈ D.outNbrs i, w j) - ∑ j, w j
  obtain ⟨r, _, hr⟩ := exists_min_image univ gap (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  have hg : 0 < gap r := sub_pos.mpr (hb r)
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) / gap r)
  have hNr := (div_lt_iff₀ hg).mp hN
  let a := fun i => ⌊(N : ℝ) * w i⌋₊ + 1
  have hlo (i) : (N : ℝ) * w i ≤ a i := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hhi : ∑ j, (a j : ℝ) ≤ (N : ℝ) * (∑ j, w j) + n := by
    calc
      _ ≤ ∑ j, ((N : ℝ) * w j + 1) := sum_le_sum fun j _ => by
        simp only [a, Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hw j))) le_rfl
      _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum]; simp
  refine ⟨a, fun _ => Nat.succ_pos _, fun i => ?_⟩
  have hNi := hNr.trans_le (mul_le_mul_of_nonneg_left (hr i (mem_univ _)) (Nat.cast_nonneg N))
  have hsum : (N : ℝ) * ∑ j ∈ D.outNbrs i, w j ≤ ∑ j ∈ D.outNbrs i, (a j : ℝ) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => hlo j
  have ha : ∑ j, (a j : ℝ) < (a i : ℝ) + (q : ℝ) * ∑ j ∈ D.outNbrs i, (a j : ℝ) := by
    dsimp only [gap] at hNi
    linarith only [hhi, hNi, hlo i, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) q)]
  exact Nat.succ_le_of_lt (by exact_mod_cast ha)

end LexSubstitution

/-! ### Tight interval graphs and fixed-cutoff amplification -/

section TightIntervals

open scoped Fin.NatCast

private lemma tightInterval_no_wrap {a b : ℕ} (ha : 0 < a) (hb : a ≤ b)
    {i : Fin (b + 1)} (h : i = i + (a : Fin (b + 1))) : False := by
  have hz : (a : Fin (b + 1)) = 0 :=
    add_left_cancel (h.symm.trans (add_zero i).symm)
  have := Nat.le_of_dvd ha (Fin.natCast_eq_zero.mp hz)
  omega

/-- The directed cyclic interval with steps `1,…,d`. We use the empty
edge relation outside the range `q ≥ 2` to make this definition total. -/
def tightIntervalDigraph (q d : ℕ) : OrientedDigraph (q * d + 1) where
  adj i j := decide (2 ≤ q ∧ j ∈ (Icc 1 d).image
    (fun a : ℕ => i + (a : Fin (q * d + 1))))
  irrefl i := by
    rw [decide_eq_false_iff_not]
    rintro ⟨hq, h⟩
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    obtain ⟨h1, h2⟩ := mem_Icc.mp ha
    exact tightInterval_no_wrap h1 (h2.trans (Nat.le_mul_of_pos_left d (by omega))) he.symm
  antisymm i j h := by
    rw [decide_eq_true_eq] at h
    rw [decide_eq_false_iff_not]
    obtain ⟨hq, hj⟩ := h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    rintro ⟨_, hi⟩
    obtain ⟨b, hb, he⟩ := mem_image.mp hi
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hb2⟩ := mem_Icc.mp hb
    rw [add_assoc, ← Nat.cast_add] at he
    have hlen := Nat.mul_le_mul_right d hq
    exact tightInterval_no_wrap (by omega : 0 < a + b) (by omega : a + b ≤ q * d) he.symm

lemma tightInterval_adj {d : ℕ} (hq : 2 ≤ q) (i j : Fin (q * d + 1)) :
    (tightIntervalDigraph q d).adj i j = true ↔
      ∃ a ∈ Icc 1 d, j = i + (a : Fin (q * d + 1)) := by
  simp only [tightIntervalDigraph, decide_eq_true_eq, hq, true_and, mem_image, eq_comm (a := j)]

private lemma tightInterval_walk {d k : ℕ} (hq : 2 ≤ q) {i j : Fin (q * d + 1)}
    (h : (tightIntervalDigraph q d).hasWalk k i j) :
    ∃ a : ℕ, k ≤ a ∧ a ≤ k * d ∧ j = i + (a : Fin (q * d + 1)) := by
  induction k generalizing i with
  | zero =>
    refine ⟨0, le_rfl, Nat.zero_le _, ?_⟩
    rw [Nat.cast_zero, add_zero]
    exact (show i = j from h).symm
  | succ k ih =>
    obtain ⟨z, hz, hw⟩ := h
    obtain ⟨a, ha, he⟩ := (tightInterval_adj hq _ _).mp hz
    obtain ⟨b, hb, hle, hlast⟩ := ih hw
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    refine ⟨a + b, by omega, by rw [Nat.succ_mul]; omega, ?_⟩
    rw [hlast, he, add_assoc, Nat.cast_add]

/-- The sum of at most `q` positive steps cannot wrap around the circle. -/
theorem tightInterval_qfree (hq : 2 ≤ q) (d : ℕ) :
    ¬ (tightIntervalDigraph q d).hasDirectedCycleLe q := by
  rintro ⟨k, hk, hqk, i, h⟩
  obtain ⟨a, ha, hle, he⟩ := tightInterval_walk hq h
  exact tightInterval_no_wrap (hk.trans ha) (hle.trans (Nat.mul_le_mul_right d hqk)) he

theorem tightInterval_regular (hq : 2 ≤ q) (d : ℕ) :
    (tightIntervalDigraph q d).DoublyRegular d := by
  have hinj : Set.InjOn (fun a : ℕ => (a : Fin (q * d + 1))) ↑(Icc 1 d) := by
    intro a ha b hb he
    have hle := Nat.le_mul_of_pos_left d (show 0 < q by omega)
    have ha' := (mem_Icc.mp ha).2
    have hb' := (mem_Icc.mp hb).2
    have h := congrArg Fin.val he
    change (a : Fin (q * d + 1)).val = (b : Fin (q * d + 1)).val at h
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : a < q * d + 1),
      Nat.mod_eq_of_lt (by omega : b < q * d + 1)] at h
    exact h
  constructor
  · intro i
    have hs : (tightIntervalDigraph q d).outNbrs i =
        (Icc 1 d).image (fun a : ℕ => i + (a : Fin (q * d + 1))) := by
      ext j
      simp only [OrientedDigraph.outNbrs, mem_filter, mem_univ, true_and, tightInterval_adj hq,
        mem_image, eq_comm (a := j)]
    rw [OrientedDigraph.outDeg, hs, card_image_of_injOn
      (fun _ ha _ hb he => hinj ha hb (add_left_cancel he)), Nat.card_Icc]
    omega
  · intro j
    have hs : (tightIntervalDigraph q d).inNbrs j =
        (Icc 1 d).image (fun a : ℕ => j - (a : Fin (q * d + 1))) := by
      ext i
      simp only [OrientedDigraph.inNbrs, mem_filter, mem_univ, true_and, tightInterval_adj hq,
        mem_image, sub_eq_iff_eq_add]
    rw [OrientedDigraph.inDeg, hs, card_image_of_injOn
      (fun _ ha _ hb he => hinj ha hb (sub_right_injective he)), Nat.card_Icc]
    omega

/-- At the uniform dual probability every column has load exactly one. -/
theorem tightInterval_uniform_sharp (hq : 2 ≤ q) (d : ℕ) (j : Fin (q * d + 1)) :
    (↑(q * d + 1) : ℝ)⁻¹ + (q : ℝ) * ∑ _i ∈ (tightIntervalDigraph q d).inNbrs j,
      (↑(q * d + 1) : ℝ)⁻¹ = 1 := by
  have hj := (tightInterval_regular hq d).2 j
  unfold OrientedDigraph.inDeg at hj
  rw [sum_const, hj, nsmul_eq_mul, ← mul_assoc, ← one_add_mul]
  push_cast
  rw [add_comm 1]
  exact mul_inv_cancel₀ (by positivity)

theorem tightInterval_hasCHDualCert (hq : 2 ≤ q) (d : ℕ) :
    HasCHDualCert q (tightIntervalDigraph q d) := by
  refine ⟨fun _ => (↑(q * d + 1) : ℝ)⁻¹, fun _ => by positivity, ?_,
    fun j => (tightInterval_uniform_sharp hq d j).le⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem tightInterval_weightedBinaryCH (hq : 2 ≤ q) (d : ℕ) :
    WeightedBinaryCH q (tightIntervalDigraph q d) :=
  hasCHDualCert_implies_weightedBinaryCH (tightInterval_hasCHDualCert hq d)

/-- Unit weights attain the order bound at every row. -/
theorem tightInterval_unit_sharp (hq : 2 ≤ q) (d : ℕ) (i : Fin (q * d + 1)) :
    1 + (q : ℝ) * ∑ _j ∈ (tightIntervalDigraph q d).outNbrs i, (1 : ℝ) =
      ∑ _j : Fin (q * d + 1), (1 : ℝ) := by
  have hi := (tightInterval_regular hq d).1 i
  unfold OrientedDigraph.outDeg at hi
  rw [sum_const, hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end TightIntervals

/-- The exact degree formula, including the extra one in every adjacent fiber. -/
lemma lexSubst_outDeg {s : Fin m → ℕ} (G : OrientedDigraph m)
    (H : (i : Fin m) → OrientedDigraph (s i)) (i : Fin m) (a : Fin (s i)) :
    (lexSubstDigraph G H).outDeg (lexLeaf (s := s) i a) =
      (H i).outDeg a + ∑ j ∈ G.outNbrs i, s j := by
  simpa [OrientedDigraph.outDeg] using lexSubst_out_sum G H (fun _ => (1 : ℕ)) i a

/-- Amplify a positive integral strict price. The scale can be any `L` with `n ≤ qL`. -/
theorem tightInterval_amplification (hq : 2 ≤ q) (hn : 0 < n) {D : OrientedDigraph n}
    (hf : ¬ D.hasDirectedCycleLe q) (a : Fin n → ℕ)
    (ha : ∀ i, (∑ j, a j) + 1 ≤ a i + q * ∑ j ∈ D.outNbrs i, a j)
    (L : ℕ) (hL : n ≤ q * L) : ¬ LiteralAllQCH q := by
  let s := fun i => q * (L * a i) + 1
  let H : (i : Fin n) → OrientedDigraph (s i) := fun i => tightIntervalDigraph q (L * a i)
  have hs : ∀ i, 0 < s i := fun _ => Nat.succ_pos _
  have he : ∑ i, s i = q * (L * ∑ j, a j) + n := by
    simp only [s, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hn' : 0 < ∑ i, s i := by rw [he]; omega
  intro h
  apply (lexSubstDigraph_qfree_iff D H hs).mpr ⟨hf, fun i => tightInterval_qfree hq _⟩
  apply h _ hn'
  intro z
  obtain ⟨i,b,rfl⟩ := lexLeaf_surjective (s := s) z
  rw [lexSubst_outDeg, show (H i).outDeg b = L * a i from (tightInterval_regular hq _).1 b]
  have ht : L * ((∑ j, a j) + 1) ≤ L * a i + ∑ j ∈ D.outNbrs i, s j := by
    refine (Nat.mul_le_mul_left L (ha i)).trans ?_
    rw [Nat.mul_add, Nat.mul_left_comm L q, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun j _ => Nat.le_succ _)
  calc
    ∑ j, s j = q * (L * ∑ j, a j) + n := he
    _ ≤ q * (L * ∑ j, a j) + q * L := add_le_add le_rfl hL
    _ = q * (L * ((∑ j, a j) + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left q ht

/-- Fixed-cutoff equivalence. The positive order condition is the one in `LiteralAllQCH`. -/
theorem literalAllQCH_iff_weightedBinaryCH (hq : 2 ≤ q) :
    LiteralAllQCH q ↔ ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬ D.hasDirectedCycleLe q → WeightedBinaryCH q D := by
  constructor
  · intro h n hn D hf
    by_contra hb
    obtain ⟨a, _, ha⟩ := weightedBinaryCH_failure_integral hn hb
    exact tightInterval_amplification hq hn hf a ha n (Nat.le_mul_of_pos_left n (by omega)) h
  · intro h n hn D hd
    by_contra hf
    obtain ⟨i, hi⟩ := h n hn D hf (fun _ => 1) (fun _ => zero_le_one)
    have he : (n : ℝ) ≤ (q : ℝ) * (D.outNbrs i).card := by
      exact_mod_cast (show n ≤ q * (D.outNbrs i).card from hd i)
    simp at hi
    linarith only [hi, he]

/-! ### Positive equalizers and the two open antichains

The strict slack operator is inverse-positive at a minimum failure. We use
this twice, first for reversal and then to measure the cost of deleting an arc.
-/

section BinaryMinimal

open scoped Matrix

variable {D : OrientedDigraph n}

private def binarySlackZ (q : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℤ :=
  1 + (q : ℤ) • (Matrix.of fun i j => if D.adj i j then (1 : ℤ) else 0) -
    (Matrix.of fun _ _ => 1)

private noncomputable def binarySlack (q : ℕ) (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (binarySlackZ q D).map (Int.castRingHom ℝ)

private lemma binarySlack_entry (q : ℕ) (D : OrientedDigraph n) (i j : Fin n) :
    binarySlack q D i j = (if i = j then (1 : ℝ) else 0) +
      (q : ℝ) * (if D.adj i j then 1 else 0) - 1 := by
  unfold binarySlack binarySlackZ
  rw [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma binarySlack_apply (w : Fin n → ℝ) (i : Fin n) :
    (binarySlack q D).mulVec w i =
      w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j - ∑ j, w j := by
  simp only [Matrix.mulVec_apply_eq_sum, binarySlack_entry, sub_mul, add_mul, mul_assoc,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp [OrientedDigraph.outNbrs, sum_filter]

private lemma binarySlack_reverse (q : ℕ) (D : OrientedDigraph n) :
    binarySlack q (binaryReverse D) = (binarySlack q D)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, binarySlack_entry, binarySlack_entry]
  by_cases h : i = j
  · subst j
    rfl
  · unfold binaryReverse
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma binarySlack_bad :
    ¬ WeightedBinaryCH q D ↔ ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ i, 0 < (binarySlack q D).mulVec w i := by
  simp only [WeightedBinaryCH, binarySlack_apply, sub_pos]
  push Not
  rfl

/-- Moving along a direction of nonnegative slack until the first
coordinate vanishes rules out every negative coordinate. -/
private lemma binarySlack_monotone (h : MinimalBinaryFailure q D) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ (binarySlack q D).mulVec v i) : ∀ i, 0 ≤ v i := by
  have support (u : Fin n → ℝ) (hu : ∀ k, 0 ≤ u k)
      (hs : ∀ k, 0 < (binarySlack q D).mulVec u k) : ∀ k, 0 < u k :=
    minimalBinaryFailure_support h u hu fun k => sub_pos.mp (by
      rw [← binarySlack_apply]; exact hs k)
  obtain ⟨u, hu, hs⟩ := binarySlack_bad.mp h.bad
  intro i
  by_contra! hi
  obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter fun k => v k < 0)
    (fun k => u k / -v k) ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hj' := neg_pos.mpr (mem_filter.mp hj).2
  let t := u j / -v j
  have ht : 0 < t := div_pos (support u hu hs j) hj'
  have hnn : ∀ k, 0 ≤ (u + t • v) k := by
    intro k
    change 0 ≤ u k + t * v k
    by_cases hk : v k < 0
    · have hl : t ≤ u k / -v k := hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hk)).mp hl]
    · exact add_nonneg (hu k) (mul_nonneg ht.le (not_lt.mp hk))
  have hpos : ∀ k, 0 < (binarySlack q D).mulVec (u + t • v) k := by
    intro k
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    exact add_pos_of_pos_of_nonneg (hs k) (mul_nonneg ht.le (hv k))
  have bad := support _ hnn hpos j
  change 0 < u j + t * v j at bad
  have he : t * -v j = u j := div_mul_cancel₀ _ hj'.ne'
  linarith only [he, bad]

private lemma binarySlack_unit (h : MinimalBinaryFailure q D) :
    IsUnit (binarySlack q D).det := by
  refine isUnit_iff_ne_zero.mpr fun he => ?_
  obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h₁ := binarySlack_monotone h v (by rw [heq]; exact fun _ => le_rfl)
  have h₂ := binarySlack_monotone h (-v) (by
    rw [Matrix.mulVec_neg, heq, neg_zero]; exact fun _ => le_rfl)
  exact hv (funext fun i => le_antisymm (neg_nonneg.mp (h₂ i)) (h₁ i))

private lemma binarySlack_nonneg (h : MinimalBinaryFailure q D) (i j : Fin n) :
    0 ≤ (binarySlack q D)⁻¹ i j := by
  refine binarySlack_monotone h (fun k => (binarySlack q D)⁻¹ k j) (fun k => ?_) i
  change 0 ≤ (binarySlack q D * (binarySlack q D)⁻¹) k j
  rw [Matrix.mul_nonsing_inv _ (binarySlack_unit h), Matrix.one_apply]
  split <;> simp

private lemma binarySlack_solve (h : MinimalBinaryFailure q D) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (binarySlack q D).mulVec w = fun _ => 1 := by
  let w := (binarySlack q D)⁻¹.mulVec (fun _ => 1)
  have hw : (binarySlack q D).mulVec w = fun _ => 1 := by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (binarySlack_unit h), Matrix.one_mulVec]
  have hn : ∀ i, 0 ≤ w i := by
    intro i
    unfold w
    rw [Matrix.mulVec_apply_eq_sum]
    exact sum_nonneg fun j _ => mul_nonneg (binarySlack_nonneg h i j) zero_le_one
  refine ⟨w, minimalBinaryFailure_support h w hn ?_, hw⟩
  intro i
  apply sub_pos.mp
  rw [← binarySlack_apply, hw]
  exact zero_lt_one

/-- The right equalizer at minimum order is positive and has mass below one. -/
theorem minimalBinaryFailure_equalizer (h : MinimalBinaryFailure q D) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
      (∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1) ∧ ∑ i, x i < 1 := by
  obtain ⟨w, hw, he⟩ := binarySlack_solve h
  let t := 1 + ∑ i, w i
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (hw i).le)
  refine ⟨fun i => w i / t, fun i => div_pos (hw i) ht, fun i => ?_, ?_⟩
  · rw [← sum_div, ← mul_div_assoc, ← add_div, div_eq_iff ht.ne', one_mul]
    have hh := congrFun he i
    rw [binarySlack_apply] at hh
    unfold t
    linarith only [hh]
  · rw [← sum_div, div_lt_iff₀ ht, one_mul]
    exact lt_add_of_pos_left _ one_pos

private lemma binaryWalk_snoc {k : ℕ} {x y z : Fin n} (h : D.hasWalk k x y)
    (a : D.adj y z = true) : D.hasWalk (k + 1) x z := by
  induction k generalizing x with
  | zero =>
    have : x = y := h
    exact ⟨z, this.symm ▸ a, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, ht⟩ := h
    exact ⟨u, hu, ih ht⟩

lemma binaryReverse_qfree (h : ¬ D.hasDirectedCycleLe q) :
    ¬ (binaryReverse D).hasDirectedCycleLe q := by
  have rev : ∀ (k : ℕ) (i j : Fin n), (binaryReverse D).hasWalk k i j → D.hasWalk k j i := by
    intro k
    induction k with
    | zero => exact fun i j h => (show i = j from h).symm
    | succ k ih =>
      rintro i j ⟨u, hu, ht⟩
      exact binaryWalk_snoc (ih u j ht) hu
  rintro ⟨k, hk, hq, i, hi⟩
  exact h ⟨k, hk, hq, i, rev k i i hi⟩

/-- Transposing the nonnegative inverse exhibits a witness on the reverse. -/
theorem minimalBinaryFailure_reverse (h : MinimalBinaryFailure q D) :
    MinimalBinaryFailure q (binaryReverse D) := by
  refine ⟨h.pos, binaryReverse_qfree h.free, binarySlack_bad.mpr ?_, h.smaller⟩
  refine ⟨((binarySlack q D)⁻¹)ᵀ.mulVec (fun _ => 1), fun i => ?_, fun i => ?_⟩
  · rw [Matrix.mulVec_apply_eq_sum]
    exact sum_nonneg fun j _ => mul_nonneg (binarySlack_nonneg h j i) zero_le_one
  rw [binarySlack_reverse, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (binarySlack_unit h), Matrix.transpose_one, Matrix.one_mulVec]
  exact zero_lt_one

private lemma minimalBinaryFailure_out (hq : 2 ≤ q) (h : MinimalBinaryFailure q D) :
    ¬ HasOutDomination D := by
  rintro ⟨u, v, hne, hdom⟩
  obtain ⟨E, hf, he⟩ := binary_safe_insertion hne hdom h.free
  have sub (i : Fin n) : D.outNbrs i ⊆ E.outNbrs i := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (he i j).mpr (.inl (mem_filter.mp hj).2)⟩
  have hb : ¬ WeightedBinaryCH q E := by
    intro hg
    apply h.bad
    intro w hw
    obtain ⟨i, hi⟩ := hg w hw
    exact ⟨i, le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (sub i) fun j _ _ => hw j) (Nat.cast_nonneg q))) hi⟩
  obtain ⟨w, hw, heq, _⟩ :=
    minimalBinaryFailure_equalizer (D := E) (q := q) ⟨h.pos, hf, hb, h.smaller⟩
  have hsub : insert u (E.outNbrs u) ⊆ E.outNbrs v := by
    refine insert_subset ?_ ?_
    · exact mem_filter.mpr ⟨mem_univ _, (he v u).mpr (.inr ⟨rfl, rfl⟩)⟩
    · intro j hj
      apply sub v
      apply hdom
      exact mem_filter.mpr ⟨mem_univ _, ((he u j).mp (mem_filter.mp hj).2).resolve_right
        fun b => hne b.1⟩
  have hm := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun j _ _ => (hw j).le)
  rw [sum_insert (by simp [OrientedDigraph.outNbrs, E.irrefl])] at hm
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith only [heq u, heq v, hw u, hw v, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right hq' (hw u).le]

/-- Both open-neighborhood families are antichains at minimum order. -/
theorem minimalBinaryFailure_antichains (hq : 2 ≤ q) (h : MinimalBinaryFailure q D) :
    ¬ HasOutDomination D ∧ ¬ HasOutDomination (binaryReverse D) :=
  ⟨minimalBinaryFailure_out hq h, minimalBinaryFailure_out hq (minimalBinaryFailure_reverse h)⟩

/-! ### Arc minimality and two-sided irregularity -/

private def binaryEdges (D : OrientedDigraph n) := ∑ i, D.outDeg i

private lemma binaryEdges_reverse (D : OrientedDigraph n) :
    binaryEdges (binaryReverse D) = binaryEdges D := by
  have hs : (∑ i, ∑ j, if D.adj j i then (1 : ℕ) else 0) =
      ∑ j, ∑ i, if D.adj j i then (1 : ℕ) else 0 := sum_comm
  simp only [sum_boole, Nat.cast_id] at hs
  exact hs

private def binaryDelete (D : OrientedDigraph n) (a b : Fin n) : OrientedDigraph n where
  adj i j := if i = a ∧ j = b then false else D.adj i j
  irrefl i := by simp [D.irrefl]
  antisymm i j h := by
    have h' : D.adj i j = true := by split at h <;> simp_all
    simp [D.antisymm i j h']

private lemma binaryDelete_row (a b i : Fin n) :
    (binaryDelete D a b).outNbrs i =
      if i = a then (D.outNbrs i).erase b else D.outNbrs i := by
  ext j
  by_cases h : i = a <;> by_cases hj : j = b <;>
    simp [OrientedDigraph.outNbrs, binaryDelete, h, hj]

private lemma binaryDelete_edges {a b : Fin n} (hab : D.adj a b = true) :
    binaryEdges (binaryDelete D a b) < binaryEdges D := by
  apply sum_lt_sum
  · intro i _
    unfold OrientedDigraph.outDeg
    rw [binaryDelete_row]
    split
    · exact card_le_card (erase_subset _ _)
    · exact le_rfl
  · refine ⟨a, mem_univ _, ?_⟩
    unfold OrientedDigraph.outDeg
    rw [binaryDelete_row, ite_eq_left rfl]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, hab⟩)

private lemma binaryDelete_free (h : ¬ D.hasDirectedCycleLe q) (a b : Fin n) :
    ¬ (binaryDelete D a b).hasDirectedCycleLe q := by
  rintro ⟨k, hk, hq, i, hi⟩
  refine h ⟨k, hk, hq, i, binaryWalkMap id ?_ hi⟩
  intro u v huv
  change (if u = a ∧ v = b then false else D.adj u v) = true at huv
  split at huv
  · contradiction
  · exact huv

private lemma binaryDelete_slack {a b : Fin n} (hab : D.adj a b = true)
    (w : Fin n → ℝ) (i : Fin n) :
    (binarySlack q (binaryDelete D a b)).mulVec w i =
      (binarySlack q D).mulVec w i - if i = a then (q : ℝ) * w b else 0 := by
  rw [binarySlack_apply, binarySlack_apply, binaryDelete_row]
  by_cases hi : i = a
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl, ← add_sum_erase _ w
      (show b ∈ D.outNbrs a from mem_filter.mpr ⟨mem_univ _, hab⟩)]
    ring
  · rw [ite_eq_right hi, ite_eq_right hi, sub_zero]

/-- When the order is a multiple of the cutoff, the strict slack matrix
is invertible even after arbitrary deletions. Modulo the cutoff its inverse
is the sum of the identity and the all-ones matrix. -/
private lemma binarySlack_mod_unit (hq : 2 ≤ q) (hd : q ∣ n) (D : OrientedDigraph n) :
    (binarySlack q D).det ≠ 0 := by
  have : Fact (1 < q) := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  let J : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun _ _ => 1
  have hn : (n : ZMod q) = 0 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hj : J * J = 0 := by
    ext i j
    simp [J, Matrix.mul_apply, hn]
  have he : φ.mapMatrix (binarySlackZ q D) = 1 - J := by
    ext i j
    unfold binarySlackZ
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [J, φ, h]
  have hm : φ.mapMatrix (binarySlackZ q D) * (1 + J) = 1 := by
    rw [he, sub_mul, one_mul, mul_add, mul_one, hj, add_zero, add_sub_cancel_right]
  have hdet := congrArg Matrix.det hm
  rw [Matrix.det_mul, ← φ.map_det, Matrix.det_one] at hdet
  have hz : (binarySlackZ q D).det ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hdet
    exact zero_ne_one hdet
  have hcast := (Int.castRingHom ℝ).map_det (binarySlackZ q D)
  change ((binarySlackZ q D).det : ℝ) = (binarySlack q D).det at hcast
  rw [← hcast]
  exact_mod_cast hz

private def BinaryEdgeMinimal (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ E : OrientedDigraph n, MinimalBinaryFailure q E → binaryEdges D ≤ binaryEdges E

private lemma binarySlack_col (h : MinimalBinaryFailure q D) (a i : Fin n) :
    (binarySlack q D).mulVec (fun k => (binarySlack q D)⁻¹ k a) i =
      if i = a then 1 else 0 := by
  change (binarySlack q D * (binarySlack q D)⁻¹) i a = _
  rw [Matrix.mul_nonsing_inv _ (binarySlack_unit h), Matrix.one_apply]

/-- Deleting a cheap arc leaves a strict witness. The correction is a
nonnegative multiple of the inverse column indexed by the affected row. -/
private lemma binary_arc_cost (h : MinimalBinaryFailure q D) (hm : BinaryEdgeMinimal q D)
    {a b : Fin n} (hab : D.adj a b = true) :
    1 ≤ (q : ℝ) * (binarySlack q D)⁻¹ b a := by
  by_contra! hl
  let z := fun k => (binarySlack q D)⁻¹ k a
  obtain ⟨w, hw, he⟩ := binarySlack_solve h
  let t := (q : ℝ) * w b / (1 - (q : ℝ) * z b)
  have hp : 0 < 1 - (q : ℝ) * z b := sub_pos.mpr hl
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hw b).le) hp.le
  apply (binaryDelete_edges hab).not_ge
  apply hm
  refine ⟨h.pos, binaryDelete_free h.free _ _, binarySlack_bad.mpr ?_, h.smaller⟩
  refine ⟨w + t • z, fun i => add_nonneg (hw i).le
    (mul_nonneg ht (binarySlack_nonneg h i a)), fun i => ?_⟩
  have hz : (binarySlack q D).mulVec z i = if i = a then 1 else 0 := binarySlack_col h a i
  rw [binaryDelete_slack hab, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, he, hz, smul_eq_mul]
  by_cases hi : i = a
  · rw [ite_eq_left hi, ite_eq_left hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ht' : t * (1 - (q : ℝ) * z b) = (q : ℝ) * w b := div_mul_cancel₀ _ hp.ne'
    linarith only [ht']
  · simp [hi]

private lemma binary_arc_cost_strict (hq : 2 ≤ q) (h : MinimalBinaryFailure q D)
    (hm : BinaryEdgeMinimal q D) (hd : q ∣ n) {a b : Fin n} (hab : D.adj a b = true) :
    1 < (q : ℝ) * (binarySlack q D)⁻¹ b a := by
  refine lt_of_le_of_ne (binary_arc_cost h hm hab) fun he => ?_
  apply binarySlack_mod_unit hq hd (binaryDelete D a b)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => (binarySlack q D)⁻¹ k a, ?_, ?_⟩
  · intro hz
    have hb : (binarySlack q D)⁻¹ b a = 0 := congrFun hz b
    rw [hb, mul_zero] at he
    exact one_ne_zero he
  · funext i
    rw [binaryDelete_slack hab, binarySlack_col h]
    simp [← he]

private lemma binaryFailure_order (h : MinimalBinaryFailure q D) : q < n := by
  have hs : ∀ i, ∃ j, D.adj i j = true := by
    intro i
    by_contra! hi
    have hi' : D.outNbrs i = ∅ := by
      ext j
      simp [OrientedDigraph.outNbrs, hi j]
    exact h.bad (weightedBinaryCH_of_sink hi')
  choose f hf using hs
  have hw : ∀ k i, D.hasWalk k i (f^[k] i) := by
    intro k
    induction k with
    | zero => exact fun i => (rfl : i = i)
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply]
      exact ⟨f i, hf i, ih _⟩
  let u : Fin n := ⟨0, h.pos⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => f^[i.val] u) (by simp)
  have bound (i j : Fin (n + 1)) (hlt : i.val < j.val)
      (heq : f^[i.val] u = f^[j.val] u) : q < n := by
    by_contra! hn
    apply h.free
    refine ⟨j.val - i.val, by omega, by omega, f^[i.val] u, ?_⟩
    have w := hw (j.val - i.val) (f^[i.val] u)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← heq] at w
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hl | hg
  · exact bound a b hl he
  · exact bound b a hg he.symm

private lemma binary_regular_row (h : MinimalBinaryFailure q D) {d : ℕ}
    (hr : D.Outregular d) (i : Fin n) :
    (1 + (q : ℝ) * d - n) * ∑ j, (binarySlack q D)⁻¹ i j = 1 := by
  have hc : (binarySlack q D).mulVec (fun _ => 1) = fun _ => 1 + (q : ℝ) * d - n := by
    funext j
    have hd : (D.outNbrs j).card = d := hr j
    simp [binarySlack_apply, hd]
  have he : (binarySlack q D)⁻¹.mulVec ((binarySlack q D).mulVec (fun _ => 1)) i = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (binarySlack_unit h),
      Matrix.one_mulVec]
  rw [hc] at he
  rw [mul_comm, sum_mul]
  exact he

private lemma binary_arc_diagonal (h : MinimalBinaryFailure q D) (i : Fin n) :
    (binarySlack q D)⁻¹ i i + (∑ j ∈ D.inNbrs i, (q : ℝ) * (binarySlack q D)⁻¹ i j) -
      ∑ j, (binarySlack q D)⁻¹ i j = 1 := by
  have he := binarySlack_apply (q := q) (D := binaryReverse D)
    (fun j => (binarySlack q D)⁻¹ i j) i
  rw [binarySlack_reverse, mul_sum] at he
  change ((binarySlack q D)ᵀ * ((binarySlack q D)⁻¹)ᵀ) i i = _ at he
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (binarySlack_unit h),
    Matrix.transpose_one, Matrix.one_apply_eq] at he
  exact he.symm

private lemma binary_minimal_irregular (hq : 2 ≤ q) (h : MinimalBinaryFailure q D)
    (hm : BinaryEdgeMinimal q D) (d : ℕ) : ¬ D.Outregular d := by
  intro hr
  let s := fun i => ∑ j, (binarySlack q D)⁻¹ i j
  have hs (i) : 0 ≤ s i := sum_nonneg fun j _ => binarySlack_nonneg h i j
  have hc (i) : (1 + (q : ℝ) * d - n) * s i = 1 := binary_regular_row h hr i
  have hn : n ≤ q * d := by
    by_contra! hn
    have hh : (q : ℝ) * d + 1 ≤ n := by exact_mod_cast hn
    have hl : 1 + (q : ℝ) * d - n ≤ 0 := by linarith only [hh]
    have hi := mul_nonpos_of_nonpos_of_nonneg hl (hs ⟨0, h.pos⟩)
    rw [hc] at hi
    exact one_pos.not_ge hi
  have hd : 2 ≤ d := by
    have hd' := binaryFailure_order h
    by_contra! hd
    have := Nat.mul_le_mul_left q (show d ≤ 1 by omega)
    omega
  have hin : ∃ i, 2 ≤ (D.inNbrs i).card := by
    by_contra! hh
    have hl : binaryEdges (binaryReverse D) < binaryEdges D := by
      apply sum_lt_sum_of_nonempty
      · exact ⟨⟨0, h.pos⟩, mem_univ _⟩
      · intro i _
        rw [hr i]
        exact lt_of_lt_of_le (hh i) hd
    exact hl.ne (binaryEdges_reverse D)
  obtain ⟨i, hi⟩ := hin
  let w := fun j => (q : ℝ) * (binarySlack q D)⁻¹ i j
  have he : (binarySlack q D)⁻¹ i i + (∑ j ∈ D.inNbrs i, w j) - s i = 1 :=
    binary_arc_diagonal h i
  have hw (j) (hj : j ∈ D.inNbrs i) : 1 ≤ w j := binary_arc_cost h hm (mem_filter.mp hj).2
  have hlo : (2 : ℝ) ≤ ∑ j ∈ D.inNbrs i, w j := by
    have hl := sum_le_sum hw
    simp only [sum_const, nsmul_eq_mul, mul_one] at hl
    exact le_trans (by exact_mod_cast hi) hl
  have hs' : 1 ≤ s i := by linarith only [hlo, he, binarySlack_nonneg h i i]
  have hn' : n = q * d := by
    by_contra hne
    have hlt : (n : ℝ) < (q : ℝ) * d := by exact_mod_cast lt_of_le_of_ne hn hne
    have hgt : 1 < 1 + (q : ℝ) * d - n := by linarith only [hlt]
    have hb := mul_le_mul_of_nonneg_left hs' (zero_le_one.trans hgt.le)
    linarith only [hb, hc i, hgt]
  have hs1 : s i = 1 := by
    have hc' : 1 + (q : ℝ) * d - n = 1 := by
      have hh : (n : ℝ) = (q : ℝ) * d := by exact_mod_cast hn'
      rw [hh, add_sub_cancel_right]
    simpa only [hc', one_mul] using hc i
  have hall : (2 : ℝ) < ∑ j ∈ D.inNbrs i, w j := by
    have hl : ∑ _j ∈ D.inNbrs i, (1 : ℝ) < ∑ j ∈ D.inNbrs i, w j := by
      refine sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun j hj => ?_
      exact binary_arc_cost_strict hq h hm ⟨d, hn'⟩ (mem_filter.mp hj).2
    simp only [sum_const, nsmul_eq_mul, mul_one] at hl
    exact lt_of_le_of_lt (by exact_mod_cast hi) hl
  linarith only [hs1, hall, he, binarySlack_nonneg h i i]

/-- Minimize the order first and then the number of arcs. The two
minimizations are invariant under reversal on this class. -/
theorem exists_irregular_minimalBinaryFailure (hq : 2 ≤ q) (h : ¬ LiteralAllQCH q) :
    ∃ (n : ℕ) (D : OrientedDigraph n), MinimalBinaryFailure q D ∧
      (∀ d, ¬ D.Outregular d) ∧ ∀ d, ¬ (binaryReverse D).Outregular d := by
  classical
  let fail (n : ℕ) := 0 < n ∧ ∃ D : OrientedDigraph n,
    ¬ D.hasDirectedCycleLe q ∧ ¬ WeightedBinaryCH q D
  have hex : ∃ n, fail n := by
    unfold LiteralAllQCH at h
    push Not at h
    obtain ⟨n, hn, D, hd, hf⟩ := h
    refine ⟨n, hn, D, hf, fun hb => ?_⟩
    obtain ⟨i, hi⟩ := hb (fun _ => 1) (fun _ => zero_le_one)
    have hh : (n : ℝ) ≤ (q : ℝ) * (D.outNbrs i).card := by
      exact_mod_cast (show n ≤ q * (D.outNbrs i).card from hd i)
    simp at hi
    linarith only [hh, hi]
  let m := Nat.find hex
  obtain ⟨hn, D, hf, hb⟩ := Nat.find_spec hex
  have hmin : MinimalBinaryFailure q D := by
    refine ⟨hn, hf, hb, ?_⟩
    intro l hl hlt E he
    by_contra hbad
    exact Nat.find_min hex hlt ⟨hl, E, he, hbad⟩
  have hnum : ∃ t : ℕ, ∃ E : OrientedDigraph m, MinimalBinaryFailure q E ∧ binaryEdges E = t :=
    ⟨_, D, hmin, rfl⟩
  obtain ⟨E, he, heq⟩ := Nat.find_spec hnum
  have hme : BinaryEdgeMinimal q E := by
    intro F hf
    rw [heq]
    exact Nat.find_min' hnum ⟨F, hf, rfl⟩
  have hmr : BinaryEdgeMinimal q (binaryReverse E) := by
    intro F hf
    rw [binaryEdges_reverse, ← binaryEdges_reverse F]
    exact hme _ (minimalBinaryFailure_reverse hf)
  exact ⟨m, E, he, binary_minimal_irregular hq he hme,
    binary_minimal_irregular hq (minimalBinaryFailure_reverse he) hmr⟩

end BinaryMinimal

/-! ### The converse minimax bridge -/

section ConeDual

open Matrix

/-- Separate the open strict-slack region from zero. A common finite alternative
also supplies stationary laws for the selectors in the next module. -/
theorem datgConeDual {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ i, (A *ᵥ w) i ≤ 0) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, (p ᵥ* A) j ≤ 0 := by
  let K : Set (ι → ℝ) := {v | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, 0 < v i + (A *ᵥ w) i}
  have hop : IsOpen K := by
    have he : K = ⋃ (w : ι → ℝ) (_ : ∀ i, 0 ≤ w i),
        ⋂ i, {v : ι → ℝ | 0 < v i + (A *ᵥ w) i} := by ext; simp [K]
    rw [he]
    exact isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).add continuous_const)
  have hcv : Convex ℝ K := by
    rintro v ⟨w, hw, hv⟩ y ⟨z, hz, hy⟩ a b ha hb hab
    refine ⟨a • w + b • z, fun i => add_nonneg (mul_nonneg ha (hw i))
      (mul_nonneg hb (hz i)), fun i => ?_⟩
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with he | hp
    · have hb' : 0 < b := by linarith
      linarith only [mul_pos hb' (hy i), mul_nonneg ha (hv i).le]
    · linarith only [mul_pos hp (hv i), mul_nonneg hb (hy i).le]
  have hzero : (0 : ι → ℝ) ∉ K := by
    rintro ⟨w, hw, hv⟩
    obtain ⟨i, hi⟩ := h w hw
    exact hi.not_gt (by simpa using hv i)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hcv hop hzero
  rw [map_zero] at hf
  let e : ι → ℝ := fun _ => 1
  have he : 0 < f e := hf _ ⟨0, fun _ => le_rfl, fun i => by simp [e]⟩
  have hn (v w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i + (A *ᵥ w) i) :
      0 ≤ f v := by
    by_contra! hneg
    have ht := div_pos (neg_pos.mpr hneg) he
    have ht' := hf (v + (-f v / f e) • e) ⟨w, hw, fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one]
      linarith only [ht, hv i]⟩
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ he.ne', add_neg_cancel] at ht'
    exact lt_irrefl _ ht'
  let r : ι → ℝ := fun i => f (Pi.single i 1)
  have hrep (v : ι → ℝ) : f v = ∑ i, r i * v i := by
    have heq : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [heq, map_sum]
    exact sum_congr rfl fun i _ => by simp [r, mul_comm]
  have hr : 0 < ∑ i, r i := by
    rw [hrep e] at he
    simpa only [e, mul_one] using he
  have hsingle (j i : ι) : 0 ≤ (Pi.single j (1 : ℝ) : ι → ℝ) i := by
    simp only [Pi.single_apply]
    split <;> norm_num
  refine ⟨fun i => r i / ∑ k, r k, fun i => div_nonneg
    (hn (Pi.single i 1) 0 (fun _ => le_rfl) (fun j => by simpa using hsingle i j)) hr.le,
    by rw [← sum_div, div_self hr.ne'], fun j => ?_⟩
  have hc := hn (-A.col j) (Pi.single j 1) (hsingle j) (fun i => by
    rw [mulVec_single_one, Pi.neg_apply, neg_add_cancel])
  rw [map_neg, hrep] at hc
  simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, ← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hc) hr.le

theorem weightedBinaryCH_implies_hasCHDualCert {D : OrientedDigraph n}
    (h : WeightedBinaryCH q D) : HasCHDualCert q D := by
  have hh (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ i, (binarySlack q D *ᵥ w) i ≤ 0 := by
    obtain ⟨i, hi⟩ := h w hw
    exact ⟨i, by rw [binarySlack_apply]; exact sub_nonpos.mpr hi⟩
  obtain ⟨p, hp, hm, hc⟩ := datgConeDual _ hh
  refine ⟨p, hp, hm, fun j => ?_⟩
  specialize hc j
  rw [← mulVec_transpose, ← binarySlack_reverse, binarySlack_apply, hm] at hc
  exact sub_nonpos.mp hc

theorem weightedBinaryCH_iff_hasCHDualCert {D : OrientedDigraph n} :
    WeightedBinaryCH q D ↔ HasCHDualCert q D :=
  ⟨weightedBinaryCH_implies_hasCHDualCert, hasCHDualCert_implies_weightedBinaryCH⟩

theorem hasCHDualCert_of_sink_component {D : OrientedDigraph n} (S : Finset (Fin n))
    (e : Fin S.card ≃ S) (hs : ∀ i ∈ S, D.outNbrs i ⊆ S)
    (h : HasCHDualCert q (binaryInduce D fun i => (e i).val)) : HasCHDualCert q D :=
  weightedBinaryCH_implies_hasCHDualCert (weightedBinaryCH_of_sink_component S e hs
    (hasCHDualCert_implies_weightedBinaryCH h))

end ConeDual

/-! ### The tight twin criterion -/

section TightTwins

variable {d : ℕ}

/-- The obstruction at tight order. Both neighborhoods are open. -/
def TightTwinFree (q : ℕ) : Prop :=
  ∀ (n d : ℕ), 0 < d → n = q * d + 1 → ∀ D : OrientedDigraph n,
    DATGStrong D → (¬ D.hasDirectedCycleLe q) → D.Outregular d →
      ¬ ∃ u v, u ≠ v ∧ D.outNbrs u = D.outNbrs v ∧ D.inNbrs u = D.inNbrs v

/-- An adjugate column has nonzero sum modulo the cutoff. Scale it to
give a perturbation with negative total and zero score off the chosen row. -/
private theorem twin_perturbation (D : OrientedDigraph n) (hq : 2 ≤ q) (v : Fin n) :
    ∃ h : Fin n → ℝ, (∑ i, h i) < 0 ∧
      ∀ i, i ≠ v → h i + (q : ℝ) * ∑ j ∈ D.outNbrs i, h j = 0 := by
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if D.adj i j then 1 else 0
  let B : Matrix (Fin n) (Fin n) ℤ := 1 + (q : ℤ) • A
  let c : Fin n → ℤ := fun i => B.adjugate i v
  have : Fact (1 < q) := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  have hB : φ.mapMatrix B = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, B, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
    have hqz : φ (q : ℤ) = 0 := by change ((q : ℤ) : ZMod q) = 0; simp
    rw [hqz, zero_mul, add_zero]
    split_ifs <;> simp
  have hadj : φ.mapMatrix B.adjugate = 1 := by
    rw [φ.map_adjugate, hB, Matrix.adjugate_one]
  have hc : (∑ i, c i) ≠ 0 := by
    have h : φ (∑ i, c i) = 1 := by
      rw [map_sum]
      change ∑ i, φ.mapMatrix B.adjugate i v = 1
      rw [hadj]
      simp [Matrix.one_apply]
    intro he
    rw [he, map_zero] at h
    exact zero_ne_one h
  have hrow (i : Fin n) (hi : i ≠ v) :
      c i + (q : ℤ) * ∑ j ∈ D.outNbrs i, c j = 0 := by
    have h := congrFun (congrFun (Matrix.mul_adjugate B) i) v
    have hm : B * B.adjugate = B.adjugate + (q : ℤ) • (A * B.adjugate) := by
      change (1 + (q : ℤ) • A) * B.adjugate = _
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hm, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, Matrix.one_apply, ite_eq_right hi, mul_zero, Matrix.mul_apply] at h
    simpa [A, c, OrientedDigraph.outNbrs, sum_filter, ite_mul] using h
  let S : ℝ := (∑ i, c i : ℤ)
  have hS : S ≠ 0 := by unfold S; exact_mod_cast hc
  refine ⟨fun i => -S * (c i : ℝ), ?_, ?_⟩
  · rw [← mul_sum, ← Int.cast_sum]
    change -S * S < 0
    nlinarith [sq_pos_of_ne_zero hS]
  · intro i hi
    have h : (c i : ℝ) + (q : ℝ) * ∑ j ∈ D.outNbrs i, (c j : ℝ) = 0 := by
      exact_mod_cast hrow i hi
    rw [← mul_sum]
    linear_combination -S * h

/-- For counting weights at order `qd+1`, even one slack row implies
a strict weighted failure (DATG 4, Lemma 12). -/
theorem weightedBinaryCH_tight_rigidity {D : OrientedDigraph n} (hq : 2 ≤ q)
    (hn : n = q * d + 1) (hmin : ∀ i, d ≤ D.outDeg i)
    (hw : WeightedBinaryCH q D) : D.Outregular d := by
  intro v
  by_contra hne
  have hv : d < D.outDeg v := lt_of_le_of_ne (hmin v) (Ne.symm hne)
  obtain ⟨h, hsum, hz⟩ := twin_perturbation D hq v
  obtain ⟨k, _, hk⟩ := exists_min_image univ h (univ_nonempty_iff.mpr ⟨v⟩)
  let s := h v + (q : ℝ) * ∑ j ∈ D.outNbrs v, h j
  let t := |h k| + |s|
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨i, hi⟩ := hw (fun j => t + h j) (fun j => by
    have := hk j (mem_univ _)
    unfold t
    linarith [neg_le_abs (h k), abs_nonneg s])
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hi
  have hle : ((n : ℝ) * t) ≤ (1 + (q : ℝ) * D.outDeg i) * t +
      (h i + (q : ℝ) * ∑ j ∈ D.outNbrs i, h j) := by
    by_cases he : i = v
    · subst i
      have hcount : n + 1 ≤ 1 + q * D.outDeg v := by
        have := Nat.mul_lt_mul_of_pos_left hv (show 0 < q by omega)
        omega
      have hcount' : (n : ℝ) + 1 ≤ 1 + (q : ℝ) * D.outDeg v := by exact_mod_cast hcount
      have hs : -s ≤ t := by unfold t; linarith [neg_le_abs s, abs_nonneg (h k)]
      change _ ≤ _ + s
      linarith [mul_le_mul_of_nonneg_right hcount' ht]
    · rw [hz i he, add_zero]
      apply mul_le_mul_of_nonneg_right _ ht
      have : n ≤ 1 + q * D.outDeg i := by
        have := Nat.mul_le_mul_left q (hmin i)
        omega
      exact_mod_cast this
  unfold OrientedDigraph.outDeg at hle
  linarith

lemma binaryWalkAppend {D : OrientedDigraph n} {i j k : Fin n} {a b : ℕ}
    (h : D.hasWalk a i j) (h' : D.hasWalk b j k) : D.hasWalk (a + b) i k := by
  induction a generalizing i with
  | zero =>
    rw [Nat.zero_add, show i = j from h]
    exact h'
  | succ a ih =>
    obtain ⟨u, huv, hu⟩ := h
    rw [Nat.succ_add]
    exact ⟨u, huv, ih hu⟩

private theorem twin_terminal {D : OrientedDigraph n} (hn : 0 < n)
    (hreg : D.Outregular d) (hfree : ¬D.hasDirectedCycleLe q) :
    ∃ m, 0 < m ∧ m ≤ n ∧ ∃ E : OrientedDigraph m,
      E.Outregular d ∧ (¬E.hasDirectedCycleLe q) ∧ DATGStrong E := by
  classical
  let P (m : ℕ) := 0 < m ∧ ∃ E : OrientedDigraph m, E.Outregular d ∧ ¬E.hasDirectedCycleLe q
  have hp : ∃ m, P m := ⟨n, hn, D, hreg, hfree⟩
  obtain ⟨hm, G, hg, hgf⟩ := Nat.find_spec hp
  refine ⟨_, hm, Nat.find_min' hp (show P n from ⟨hn, D, hreg, hfree⟩), G, hg, hgf, ?_⟩
  intro i j
  let S := univ.filter (fun x => ∃ k, G.hasWalk k i x)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, 0, rfl⟩
  let e := S.equivFin.symm
  let f := fun x => (e x).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hs : (binaryInduce G f).Outregular d := by
    intro u
    have hset : ((binaryInduce G f).outNbrs u).image f = G.outNbrs (f u) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro hy
        obtain ⟨k, hk⟩ := (mem_filter.mp (e u).property).2
        have hxy := (mem_filter.mp hy).2
        have hys : y ∈ S := mem_filter.mpr ⟨mem_univ _, k + 1,
          binaryWalkAppend hk (show G.hasWalk 1 (f u) y from ⟨y, hxy, rfl⟩)⟩
        obtain ⟨x, hx⟩ := e.surjective ⟨y, hys⟩
        have he : f x = y := congrArg Subtype.val hx
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, show G.adj (f u) (f x) = true by
          rw [he]; exact hxy⟩, he⟩
    have hc := congrArg card hset
    rw [card_image_of_injective _ hf] at hc
    exact hc.trans (hg (f u))
  have hge := Nat.find_min' hp (show P S.card from
    ⟨card_pos.mpr ⟨i, hi⟩, binaryInduce G f, hs, binaryInduce_qfree hgf f⟩)
  have hall : S = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hge)
  exact (mem_filter.mp (show j ∈ S by rw [hall]; exact mem_univ _)).2

/- The finite duplicate construction in Wave 2, Corollary A′. With slack
`a = qd - n` use `t = a+2` copies. Then `ta+1 = (t-1)²`, so *every*
nonzero pair of copy labels has an extra vertex. The label `none` marks
the old representatives on which all joins are unmodified. -/

private abbrev TwinSpace (n l : ℕ) :=
  (Fin n × Option (Fin l)) ⊕ (Fin l × Fin l)

variable {l : ℕ}

private def twinVertex (v : Fin n) : TwinSpace n l → Fin n
  | .inl x => x.1
  | .inr _ => v

private def twinSlot : TwinSpace n l → Option (Fin l)
  | .inl x => x.2
  | .inr x => some x.2

private def twinRow (u : Fin n) : TwinSpace n l → Option (Fin l)
  | .inl x => if x.1 = u then x.2 else none
  | .inr _ => none

private def twinLeaf (v : Fin n) (r : Option (Fin l)) (y : Fin n × Option (Fin l)) :
    TwinSpace n l :=
  match r, y.2 with
  | some i, some j => if y.1 = v then .inr (i, j) else .inl y
  | _, _ => .inl y

private lemma twinLeaf_left (v : Fin n) (r : Option (Fin l)) (y : Fin n × Option (Fin l)) :
    (twinVertex v (twinLeaf v r y), twinSlot (twinLeaf v r y)) = y := by
  rcases y with ⟨x, _ | j⟩ <;> cases r <;> try rfl
  by_cases he : x = v <;> simp [twinLeaf, he, twinVertex, twinSlot]

private def twinTargets (D : OrientedDigraph n) (u v : Fin n) (x : TwinSpace n l) :
    Finset (TwinSpace n l) :=
  ((D.outNbrs (twinVertex v x)) ×ˢ univ).image (twinLeaf v (twinRow u x))

private lemma twinTargets_iff {D : OrientedDigraph n} {u v : Fin n} {x y : TwinSpace n l} :
    y ∈ twinTargets D u v x ↔ D.adj (twinVertex v x) (twinVertex v y) = true ∧
      twinLeaf v (twinRow u x) (twinVertex v y, twinSlot y) = y := by
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have h := twinLeaf_left v (twinRow u x) a
    rw [h, show twinVertex v (twinLeaf v (twinRow u x) a) = a.1 from congrArg Prod.fst h]
    exact ⟨(mem_filter.mp (mem_product.mp ha).1).2, rfl⟩
  · rintro ⟨he, hy⟩
    exact mem_image.mpr ⟨_, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, mem_univ _⟩, hy⟩

private def twinExpansion (D : OrientedDigraph n) (u v : Fin n) (e : TwinSpace n l ≃ Fin m) :
    OrientedDigraph m where
  adj x y := decide (e.symm y ∈ twinTargets D u v (e.symm x))
  irrefl x := by
    simp [twinTargets_iff, D.irrefl]
  antisymm x y h := by
    have he := (twinTargets_iff.mp (of_decide_eq_true h)).1
    simp [twinTargets_iff, D.antisymm _ _ he]

private lemma twinExpansion_edge {D : OrientedDigraph n} {u v : Fin n} {e : TwinSpace n l ≃ Fin m}
    {x y : TwinSpace n l} :
    (twinExpansion D u v e).adj (e x) (e y) = true ↔
      D.adj (twinVertex v x) (twinVertex v y) = true ∧
      twinLeaf v (twinRow u x) (twinVertex v y, twinSlot y) = y := by
  simp [twinExpansion, twinTargets_iff]

private lemma twinExpansion_reg {D : OrientedDigraph n} (hreg : D.Outregular d)
    (u v : Fin n) (e : TwinSpace n l ≃ Fin m) :
    (twinExpansion D u v e).Outregular (d * (l + 1)) := by
  intro x
  have hset : (twinExpansion D u v e).outNbrs x = (twinTargets D u v (e.symm x)).image e := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    simp [OrientedDigraph.outNbrs, twinExpansion, e.injective.eq_iff]
  have hinj (r : Option (Fin l)) : Function.Injective (twinLeaf v r) :=
    Function.LeftInverse.injective (g := fun y => (twinVertex v y, twinSlot y))
      (twinLeaf_left v r)
  rw [OrientedDigraph.outDeg, hset, card_image_of_injective _ e.injective, twinTargets,
    card_image_of_injective _ (hinj _), card_product]
  rw [show (D.outNbrs (twinVertex v (e.symm x))).card = d from hreg _,
    card_univ, Fintype.card_option, Fintype.card_fin]

private lemma twinExpansion_free {D : OrientedDigraph n} (hfree : ¬ D.hasDirectedCycleLe q)
    (u v : Fin n) (e : TwinSpace n l ≃ Fin m) :
    ¬ (twinExpansion D u v e).hasDirectedCycleLe q := by
  rintro ⟨k, hk, hq, x, hx⟩
  refine hfree ⟨k, hk, hq, _, binaryWalkMap (fun y => twinVertex v (e.symm y)) ?_ hx⟩
  intro i j hij
  exact (twinTargets_iff.mp (of_decide_eq_true hij)).1

private lemma twin_last_arc {D : OrientedDigraph n} {i j : Fin n} {k : ℕ}
    (hw : D.hasWalk k i j) (hne : i ≠ j) : ∃ z, D.adj z j = true := by
  induction k generalizing i with
  | zero => exact False.elim (hne hw)
  | succ k ih =>
    obtain ⟨z, hx, hz⟩ := hw
    by_cases he : z = j
    · exact ⟨i, he ▸ hx⟩
    · exact ih hz he

private lemma twin_successor {D : OrientedDigraph n} (hreg : D.Outregular d)
    (hd : 0 < d) (i : Fin n) : ∃ j, D.adj i j = true := by
  have hp : 0 < (D.outNbrs i).card := hd.trans_eq (hreg i).symm
  obtain ⟨j, hj⟩ := card_pos.mp hp
  exact ⟨j, (mem_filter.mp hj).2⟩

private lemma twinExpansion_strong {D : OrientedDigraph n} (hreg : D.Outregular d)
    (hd : 0 < d) (hs : DATGStrong D) {u v : Fin n} (huv : D.adj u v = true)
    (e : TwinSpace n l ≃ Fin m) : DATGStrong (twinExpansion D u v e) := by
  let E := twinExpansion D u v e
  let C := fun i => e (.inl (i, none))
  have hinto (x : TwinSpace n l) (y : Fin n) (h : D.adj (twinVertex v x) y = true) :
      E.adj (e x) (C y) = true := by
    apply twinExpansion_edge.mpr
    refine ⟨h, ?_⟩
    cases twinRow u x <;> rfl
  have hC : ∀ i j, D.adj i j = true → E.adj (C i) (C j) = true :=
    fun _ _ h => hinto _ _ h
  have hold (i j : Fin n) (r : Option (Fin l)) :
      ∃ k, E.hasWalk k (C i) (e (.inl (j, r))) := by
    obtain ⟨b, hb⟩ := twin_successor hreg hd j
    obtain ⟨a, ha⟩ := hs b j
    obtain ⟨z, hz⟩ := twin_last_arc ha (by rintro rfl; simp [D.irrefl] at hb)
    obtain ⟨k, hk⟩ := hs i z
    refine ⟨k + 1, binaryWalkAppend (binaryWalkMap C hC hk) ?_⟩
    refine ⟨_, ?_, rfl⟩
    apply twinExpansion_edge.mpr
    exact ⟨hz, by simp [twinRow, twinLeaf, twinVertex, twinSlot]⟩
  have hall (i : Fin n) (y : TwinSpace n l) : ∃ k, E.hasWalk k (C i) (e y) := by
    rcases y with ⟨j, r⟩ | ⟨a, b⟩
    · exact hold i j r
    · obtain ⟨k, hk⟩ := hold i u (some a)
      refine ⟨k + 1, binaryWalkAppend hk ?_⟩
      refine ⟨_, ?_, rfl⟩
      apply twinExpansion_edge.mpr
      exact ⟨huv, by simp [twinRow, twinLeaf, twinVertex, twinSlot]⟩
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, hz⟩ := twin_successor hreg hd (twinVertex v x)
  obtain ⟨k, hk⟩ := hall z y
  exact ⟨k + 1, C z, hinto x z hz, hk⟩

private lemma twinExpansion_twins {D : OrientedDigraph n} {u v w : Fin n}
    (hu : w ≠ u) (hv : w ≠ v) (e : TwinSpace n l ≃ Fin m) (a : Fin l) :
    ∃ x y, x ≠ y ∧ (twinExpansion D u v e).outNbrs x = (twinExpansion D u v e).outNbrs y ∧
      (twinExpansion D u v e).inNbrs x = (twinExpansion D u v e).inNbrs y := by
  refine ⟨e (.inl (w, none)), e (.inl (w, some a)), ?_, ?_, ?_⟩
  · simp [e.injective.eq_iff]
  · ext y
    obtain ⟨y, rfl⟩ := e.surjective y
    simp [OrientedDigraph.outNbrs, twinExpansion_edge, twinVertex, twinRow, hu]
  · ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [OrientedDigraph.inNbrs, mem_filter, mem_univ, true_and, twinExpansion_edge]
    cases twinRow u x <;> simp [twinLeaf, twinVertex, twinSlot, hv]

/-- A literal failure yields a strong regular failure of exact order
with a pair of two-sided open twins. -/
theorem tightTwinFree_implies_literalAllQCH (ht : TightTwinFree q) : LiteralAllQCH q := by
  classical
  intro N hN G hdeg
  by_contra hfree
  obtain ⟨i, _, hi⟩ := exists_min_image univ G.outDeg (univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
  let d := G.outDeg i
  have hd : 0 < d := Nat.pos_of_ne_zero (fun hz => by
    have h : N ≤ q * d := hdeg i
    rw [hz, Nat.mul_zero] at h
    omega)
  obtain ⟨F, hr, hsub⟩ := G.exists_outregular_subdigraph d (fun j => hi j (mem_univ _))
  have hf : ¬ F.hasDirectedCycleLe q := by
    rintro ⟨k, hk, hq, x, hx⟩
    exact hfree ⟨k, hk, hq, x, binaryWalkMap id hsub hx⟩
  obtain ⟨n, hn, hle, D, hreg, hqf, hs⟩ := twin_terminal hN hr hf
  let u : Fin n := ⟨0, hn⟩
  obtain ⟨v, huv⟩ := twin_successor hreg hd u
  obtain ⟨w, hvw⟩ := twin_successor hreg hd v
  have hwu : w ≠ u := by
    intro he
    rw [he, D.antisymm u v huv] at hvw
    contradiction
  have hwv : w ≠ v := by
    intro he
    rw [he, D.irrefl] at hvw
    contradiction
  let a := q * d - n
  let e := Fintype.equivFin (TwinSpace n (a + 1))
  have hsize : Fintype.card (TwinSpace n (a + 1)) = q * (d * (a + 1 + 1)) + 1 := by
    have ha : q * d = n + a := (Nat.add_sub_of_le (hle.trans (hdeg i))).symm
    simp only [TwinSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
      Fintype.card_fin]
    rw [← Nat.mul_assoc q d, ha]
    ring
  exact ht _ (d * (a + 1 + 1)) (Nat.mul_pos hd (by omega)) hsize _ (twinExpansion_strong hreg hd hs huv e)
    (twinExpansion_free hqf _ _ e) (twinExpansion_reg hreg _ _ e)
    (twinExpansion_twins hwu hwv e ⟨0, by omega⟩)

/-- Under literal CH the tight graph has incomparable open out-neighborhoods.
This direction needs no connectivity assumption. -/
theorem literalAllQCH_tight_no_out_domination (hq : 2 ≤ q) (hl : LiteralAllQCH q)
    {D : OrientedDigraph n} (hn : n = q * d + 1) (hreg : D.Outregular d)
    (hf : ¬ D.hasDirectedCycleLe q) : ¬ HasOutDomination D := by
  rintro ⟨u, v, huv, hdom⟩
  have heq := eq_of_subset_of_card_le hdom (show (D.outNbrs v).card ≤ (D.outNbrs u).card from
    (hreg v).le.trans (hreg u).ge)
  obtain ⟨E, hE, h⟩ := binary_safe_insertion huv hdom hf
  have hsubset (i : Fin n) : D.outNbrs i ⊆ E.outNbrs i := fun j hj =>
    mem_filter.mpr ⟨mem_univ _, (h i j).mpr (.inl (mem_filter.mp hj).2)⟩
  have hmin (i : Fin n) : d ≤ E.outDeg i := (hreg i).ge.trans (card_le_card (hsubset i))
  have hw := (literalAllQCH_iff_weightedBinaryCH hq).mp hl n (by omega) E hE
  have hregE := weightedBinaryCH_tight_rigidity hq hn hmin hw
  have hsame := eq_of_subset_of_card_le (hsubset v) ((hregE v).le.trans (hreg v).ge)
  have hmem : u ∈ E.outNbrs v := mem_filter.mpr ⟨mem_univ _, (h _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
  rw [← hsame, ← heq] at hmem
  simp [OrientedDigraph.outNbrs, D.irrefl] at hmem

/-- Wave 2, Corollary A′ at every cutoff at least two. -/
theorem literalAllQCH_iff_tightTwinFree (hq : 2 ≤ q) : LiteralAllQCH q ↔ TightTwinFree q := by
  refine ⟨?_, tightTwinFree_implies_literalAllQCH⟩
  rintro hl n d _ hn D _ hf hreg ⟨u, v, huv, heq, _⟩
  exact literalAllQCH_tight_no_out_domination hq hl hn hreg hf ⟨u, v, huv, heq.subset⟩

end TightTwins

end DATG.Capstone
