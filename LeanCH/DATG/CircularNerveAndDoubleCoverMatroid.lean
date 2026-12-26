import LeanCH.DATG.Core
import LeanCH.DATG.ParabolicAndPKER

/-! # Circular nerves, trace double covers and directed periods

The score uses the full diagonal and arbitrary nonnegative vertex masses.
-/

open Finset

namespace DATG.Capstone

/-- Weighted binary CH for a fixed graph. -/
def BinaryWeightedCH (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
    ∃ i, w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j ≤ ∑ j, w j

/-! ## Rooted traces and their integral covers (DATG 4 and 9) -/

section RootedTraces

variable {n q : ℕ} {D : OrientedDigraph n}

/-- Centers reachable strictly before the deadline. This includes the root when `q > 0`. -/
noncomputable def rootedTraceCenters (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (r : Fin n) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun x => ∃ k < q, D.hasWalk k r x

theorem mem_rootedTraceCenters {r x : Fin n} :
    x ∈ rootedTraceCenters q D r ↔ ∃ k < q, D.hasWalk k r x := by
  classical
  simp [rootedTraceCenters]

/-- The incoming trace of a head on the closed ball of radius `q - 1`. -/
noncomputable def rootedIncomingTrace (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (r y : Fin n) :=
  D.inNbrs y ∩ rootedTraceCenters q D r

theorem rootedTrace_avoids_root (hf : ¬ D.hasDirectedCycleLe q) {r x : Fin n}
    (hx : x ∈ rootedTraceCenters q D r) : D.adj x r ≠ true := by
  obtain ⟨k, hk, hw⟩ := mem_rootedTraceCenters.mp hx
  exact fun h => hf ⟨k + 1, by omega, hk, r, D.hasWalk_trans hw ⟨r, h, rfl⟩⟩

/-- Following the chosen heads for `q` steps produces `q` distinct hits away from the root. -/
theorem rootedTrace_tau_one_erase (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (S : Finset (Fin n)) (h : ∀ x ∈ rootedTraceCenters q D r, ∃ y ∈ S, D.adj x y = true) :
    q ≤ (S.erase r).card := by
  induction q generalizing r S with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    obtain ⟨y, hy, e⟩ := h r (mem_rootedTraceCenters.mpr ⟨0, by omega, rfl⟩)
    have hy' : y ∈ S.erase r :=
      mem_erase.mpr ⟨fun he => by subst y; simp [D.irrefl] at e, hy⟩
    have step := ih (fun ⟨k, hk, hq, v, hw⟩ => hf ⟨k, hk, by omega, v, hw⟩) y (S.erase r)
    have hstep : q ≤ ((S.erase r).erase y).card := by
      apply step
      intro x hx
      obtain ⟨k, hk, hw⟩ := mem_rootedTraceCenters.mp hx
      have hxr : x ∈ rootedTraceCenters (q + 1) D r :=
        mem_rootedTraceCenters.mpr ⟨k + 1, by omega, y, e, hw⟩
      obtain ⟨z, hz, exz⟩ := h x hxr
      exact ⟨z, mem_erase.mpr ⟨fun he => rootedTrace_avoids_root hf hxr (he ▸ exz), hz⟩, exz⟩
    rw [card_erase_of_mem hy'] at hstep
    have := card_pos.mpr ⟨y, hy'⟩
    omega

theorem rootedTrace_tau_one (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (S : Finset (Fin n)) (h : ∀ x ∈ rootedTraceCenters q D r, ∃ y ∈ S, D.adj x y = true) :
    q ≤ S.card :=
  (rootedTrace_tau_one_erase hf r S h).trans (card_le_card (erase_subset _ _))

theorem globalTrace_strict (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (S : Finset (Fin n)) (h : ∀ x, ∃ y ∈ S, D.adj x y = true) : q < S.card := by
  obtain ⟨y, hy, _⟩ := h r
  exact lt_of_le_of_lt (rootedTrace_tau_one_erase hf y S (fun x _ => h x))
    (card_erase_lt_of_mem hy)

/-- Transport the degree-two growth theorem to a finite labelled relation. -/
private lemma trace_growth {V : Type} [Fintype V] (hq : 2 ≤ q) (R : V → V → Prop)
    (hf : NoCycleLeRel R q) (hd : ∀ u, ∃ v w, R u v ∧ R u w ∧ v ≠ w)
    (u : V) : 2 * q ≤ (relBall R q u).card := by
  classical
  let e := (Fintype.equivFin V).symm
  let G : OrientedDigraph (Fintype.card V) := {
    adj := fun x y => decide (R (e x) (e y))
    irrefl := fun x => decide_eq_false fun h => hf ⟨1, le_rfl, by omega, e x, e x, h, rfl⟩
    antisymm := fun x y h => decide_eq_false fun h' =>
      hf ⟨2, by omega, hq, e x, e y, of_decide_eq_true h, e x, h', rfl⟩ }
  have he : ∀ x y, G.adj x y = true ↔ R (e x) (e y) := fun _ _ => decide_eq_true_iff
  have walk : ∀ k x y, G.hasWalk k x y → HasWalkRel R k (e x) (e y) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => congrArg e h
    | succ k ih => exact fun x y ⟨z, hz, hw⟩ => ⟨e z, (he x z).mp hz, ih z y hw⟩
  have free : ¬ G.hasDirectedCycleLe q :=
    fun ⟨k, hk, hq', v, hw⟩ => hf ⟨k, hk, hq', e v, walk k v v hw⟩
  have deg : ∀ x, 2 ≤ (G.outNbrs x).card := by
    intro x
    obtain ⟨v, w, hv, hw, hne⟩ := hd (e x)
    exact one_lt_card_iff.mpr ⟨e.symm v, e.symm w,
      mem_filter.mpr ⟨mem_univ _, (he _ _).mpr (by simpa using hv)⟩,
      mem_filter.mpr ⟨mem_univ _, (he _ _).mpr (by simpa using hw)⟩, e.symm.injective.ne hne⟩
  apply (deltaOutGe2_pointwise_kBall_ge_two_k q (by omega) G free deg (e.symm u)).trans
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  obtain ⟨k, h1, hk, hw⟩ := (G.cumBall_eq_true_iff _ _ _).mp (mem_filter.mp hx).2
  exact mem_relBall.mpr ⟨k, h1, hk, by simpa using walk k _ _ hw⟩

section TraceBlowup

variable {A : Type}

/- Real vertices are the root and independently labelled head copies. The other
   summand is a directed cycle of pairs with no edges back to the real vertices. -/
private abbrev TraceVertices (A : Type) (q : ℕ) := Option A ⊕ (ZMod (q+1) × Bool)

private def traceLabel (r : Fin n) (t : A → Fin n) : Option A → Fin n
  | none => r
  | some a => t a

private def traceLift (q : ℕ) (D : OrientedDigraph n) (r : Fin n) (t : A → Fin n) :
    TraceVertices A q → TraceVertices A q → Prop
  | .inl u, .inl (some a) => D.adj (traceLabel r t u) (t a) = true
  | .inl _, .inl none => False
  | .inl u, .inr _ => traceLabel r t u ∉ rootedTraceCenters q D r
  | .inr i, .inr j => j.1 = i.1 + 1
  | .inr _, .inl _ => False

private lemma traceLift_dummy (r : Fin n) (t : A → Fin n) (k : ℕ)
    (i : ZMod (q+1) × Bool) (v : TraceVertices A q)
    (h : HasWalkRel (traceLift q D r t) k (.inr i) v) :
    ∃ j, v = Sum.inr j ∧ j.1 = i.1 + k := by
  induction k generalizing i with
  | zero => exact ⟨i, h.symm, by simp⟩
  | succ k ih =>
    obtain ⟨z, e, hw⟩ := h
    cases z with
    | inl a => exact False.elim e
    | inr b =>
      obtain ⟨j, hj, hj'⟩ := ih b hw
      change b.1 = i.1 + 1 at e
      exact ⟨j, hj, by rw [hj', e, Nat.cast_succ]; abel⟩

private lemma traceLift_project (r : Fin n) (t : A → Fin n) (k : ℕ)
    (u v : Option A) (h : HasWalkRel (traceLift q D r t) k (.inl u) (.inl v)) :
    D.hasWalk k (traceLabel r t u) (traceLabel r t v) := by
  induction k generalizing u with
  | zero => exact congrArg (traceLabel r t) (Sum.inl.inj h)
  | succ k ih =>
    obtain ⟨z, e, hw⟩ := h
    match z with
    | .inl (some a) => exact ⟨t a, e, ih (some a) hw⟩
    | .inl none => exact False.elim e
    | .inr b =>
      obtain ⟨j, hj, _⟩ := traceLift_dummy r t k b _ hw
      cases hj

private lemma traceLift_free (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n) (t : A → Fin n) :
    NoCycleLeRel (traceLift q D r t) q := by
  rintro ⟨k, hk, hq, u, hw⟩
  cases u with
  | inl v => exact hf ⟨k, hk, hq, _, traceLift_project r t k v v hw⟩
  | inr i =>
    obtain ⟨j, hj, e⟩ := traceLift_dummy r t k i _ hw
    cases Sum.inr.inj hj
    have he : (k : ZMod (q+1)) = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    have hval := ZMod.val_natCast_of_lt (show k < q + 1 by omega)
    rw [he, ZMod.val_zero] at hval
    omega

private lemma traceLift_deadline (r : Fin n) (t : A → Fin n)
    (k : ℕ) (v : TraceVertices A q) (u : Option A) (d : ℕ)
    (hd : D.hasWalk d r (traceLabel r t u)) (hk : 1 ≤ k) (hle : d + k ≤ q)
    (hw : HasWalkRel (traceLift q D r t) k (.inl u) v) :
    ∃ a : A, Sum.inl (some a) = v := by
  induction k generalizing u d with
  | zero => omega
  | succ k ih =>
    obtain ⟨z, e, hw⟩ := hw
    match z with
    | .inl none => exact False.elim e
    | .inr _ =>
      have hc := mem_rootedTraceCenters.mpr
        (show ∃ i < q, D.hasWalk i r (traceLabel r t u) from ⟨d, by omega, hd⟩)
      exact False.elim (e hc)
    | .inl (some a) =>
      by_cases hz : k = 0
      · subst k; exact ⟨a, hw⟩
      · exact ih (some a) (d + 1) (D.hasWalk_trans hd ⟨t a, e, rfl⟩)
          (by omega) (by omega) hw

/-- An integral multicover indexed by copies. Repetition of the head label is allowed. -/
theorem rootedTrace_tau_two_copies [Fintype A] (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (t : A → Fin n) (h : ∀ x ∈ rootedTraceCenters q D r,
      ∃ a b : A, D.adj x (t a) = true ∧ D.adj x (t b) = true ∧ a ≠ b) :
    2 * q ≤ Fintype.card A := by
  classical
  have deg : ∀ u, ∃ v w, traceLift q D r t u v ∧ traceLift q D r t u w ∧ v ≠ w := by
    intro u
    cases u with
    | inl u =>
      by_cases hc : traceLabel r t u ∈ rootedTraceCenters q D r
      · obtain ⟨a, b, ha, hb, hn⟩ := h _ hc
        exact ⟨.inl (some a), .inl (some b), ha, hb, by simp [hn]⟩
      · exact ⟨.inr (0, false), .inr (0, true), hc, hc, by simp⟩
    | inr i => exact ⟨.inr (i.1 + 1, false), .inr (i.1 + 1, true), rfl, rfl, by simp⟩
  apply (trace_growth hq _ (traceLift_free hf r t) deg (.inl none)).trans
  let f : A → TraceVertices A q := fun a => .inl (some a)
  have sub : relBall (traceLift q D r t) q (.inl none) ⊆ univ.image f := by
    intro v hv
    obtain ⟨k, hk, hle, hw⟩ := mem_relBall.mp hv
    obtain ⟨a, ha⟩ := traceLift_deadline r t k v none 0 (D := D) rfl hk (by omega) hw
    exact mem_image.mpr ⟨a, mem_univ _, ha⟩
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_univ)))

/-- Demand two in multiplicity form, including zero multiplicities and repeated traces. -/
theorem rootedTrace_tau_two (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (a : Fin n → ℕ)
    (h : ∀ x ∈ rootedTraceCenters q D r, 2 ≤ ∑ y ∈ D.outNbrs x, a y) :
    2 * q ≤ ∑ y, a y := by
  let A := Σ y, Fin (a y)
  have hc : Fintype.card A = ∑ y, a y := by simp [A, Fintype.card_sigma]
  rw [← hc]
  apply rootedTrace_tau_two_copies hq hf r (fun z : A => z.1)
  intro x hx
  have cnt : (univ.filter fun z : A => D.adj x z.1 = true).card =
      ∑ y ∈ D.outNbrs x, a y := by
    rw [card_filter, Fintype.sum_sigma, OrientedDigraph.outNbrs, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases e : D.adj x y = true <;> simp [e]
  obtain ⟨u, v, hu, hv, hne⟩ := one_lt_card_iff.mp
    (show 1 < (univ.filter fun z : A => D.adj x z.1 = true).card by rw [cnt]; exact h x hx)
  exact ⟨u, v, (mem_filter.mp hu).2, (mem_filter.mp hv).2, hne⟩

end TraceBlowup

/-! ### Hall's theorem on the bipartite double cover -/

/-- Hall with a prescribed matching size. Add a common set of dummy neighbors to
    absorb the deficiency and discard the indices matched to them. -/
private lemma trace_matching {T : Type} [Fintype T] [DecidableEq T] (E : T → Finset T)
    (m : ℕ) (h : ∀ S : Finset T, m ≤ Sᶜ.card + (S.biUnion E).card) :
    ∃ a b : Fin m → T, Function.Injective a ∧ Function.Injective b ∧ ∀ i, b i ∈ E (a i) := by
  classical
  let d := Fintype.card T - m
  let U : Finset (T ⊕ Fin d) := univ.image Sum.inr
  let L (x : T) : Finset (T ⊕ Fin d) := (E x).image Sum.inl ∪ U
  have cu : U.card = d := by
    rw [show U = (univ : Finset (Fin d)).image (@Sum.inr T (Fin d)) from rfl,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hall : ∀ S : Finset T, S.card ≤ (S.biUnion L).card := by
    intro S
    rcases S.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · simp [h0]
    let B : Finset (T ⊕ Fin d) := (S.biUnion E).image Sum.inl
    have sub : B ∪ U ⊆ S.biUnion L := by
      intro z hz
      rcases mem_union.mp hz with hB | hU
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hB
        obtain ⟨v, hv, e⟩ := mem_biUnion.mp hw
        exact mem_biUnion.mpr ⟨v, hv, mem_union_left _ (mem_image_of_mem _ e)⟩
      · exact mem_biUnion.mpr ⟨y, hy, mem_union_right _ hU⟩
    have dis : Disjoint B U := by
      apply disjoint_left.mpr
      intro z hz hu
      obtain ⟨w, _, rfl⟩ := mem_image.mp hz
      obtain ⟨_, _, e⟩ := mem_image.mp hu
      cases e
    apply le_trans _ (card_le_card sub)
    rw [card_union_of_disjoint dis, cu]
    have cb : B.card = (S.biUnion E).card := card_image_of_injective _ Sum.inl_injective
    rw [cb]
    have hS := h S
    rw [card_compl] at hS
    have := card_le_univ S
    unfold d
    omega
  obtain ⟨f, hf, hed⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let R := univ.filter fun x => ∃ y : T, f x = .inl y
  have hd : Rᶜ.card ≤ d := by
    rw [← cu]
    apply card_le_card_of_injOn f _ hf.injOn
    intro x hx
    rcases mem_union.mp (hed x) with hb | hu
    · obtain ⟨w, _, hw⟩ := mem_image.mp hb
      exact False.elim ((mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, w, hw.symm⟩))
    · exact hu
  have hm : m ≤ Fintype.card T := by simpa using h ∅
  rw [card_compl] at hd
  obtain ⟨I, hI, hi⟩ := exists_subset_card_eq (show m ≤ R.card by unfold d at hd; omega)
  let e : Fin m ≃ I := Fintype.equivOfCardEq (by simp [hi])
  let a : Fin m → T := fun i => (e i).1
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have haR : ∀ i, ∃ y : T, f (a i) = .inl y :=
    fun i => (mem_filter.mp (hI (e i).2)).2
  choose b hb using haR
  refine ⟨a, b, ha, fun i j hij => ha (hf (by rw [hb, hb, hij])), ?_⟩
  intro i
  have hmem := hed (a i)
  rw [hb] at hmem
  simpa [L, U] using hmem

/-- A half unit at each listed center, including repeated occurrences. -/
def RootedHalfPacking (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (r : Fin n) : Prop :=
  ∃ f : Fin (2 * q) → Fin n, (∀ i, f i ∈ rootedTraceCenters q D r) ∧
    ∀ y, (univ.filter fun i => D.adj (f i) y = true).card ≤ 2

private lemma trace_double_cover {T : Type} [Fintype T] [DecidableEq T]
    (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n)
    (M : Fin n → Finset T) (head : T → Fin n)
    (size : ∀ x ∈ rootedTraceCenters q D r, (M x).card = 2)
    (edges : ∀ x ∈ rootedTraceCenters q D r, ∀ a ∈ M x, D.adj x (head a) = true)
    (dom : ∀ y, ∃ a, ∀ x ∈ rootedTraceCenters q D r, D.adj x y = true → a ∈ M x) :
    RootedHalfPacking q D r := by
  classical
  let C := rootedTraceCenters q D r
  let E : T → Finset T := fun a => univ.filter fun b => ∃ x ∈ C, M x = {a, b}
  have hall : ∀ S : Finset T, 2 * q ≤ Sᶜ.card + (S.biUnion E).card := by
    intro S
    let N := S.biUnion E
    let A := (↥(Sᶜ) ⊕ ↥N)
    let t : A → Fin n := Sum.elim (fun a => head a.1) (fun a => head a.1)
    suffices 2 * q ≤ Fintype.card A by
      simpa only [A, Fintype.card_sum, Fintype.card_coe] using this
    apply rootedTrace_tau_two_copies hq hf r t
    intro x hx
    obtain ⟨a, b, hn, he⟩ := card_eq_two.mp (size x hx)
    have ha := edges x hx a (by simp [he])
    have hb := edges x hx b (by simp [he])
    have cover : ∀ u v, M x = {u, v} → u ∈ Sᶜ ∨ v ∈ N := by
      intro u v huv
      by_cases hu : u ∈ S
      · exact .inr (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, x, hx, huv⟩⟩)
      · exact .inl (mem_compl.mpr hu)
    have h₁ := cover a b he
    have h₂ := cover b a (by rw [he, pair_comm])
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact ⟨.inl ⟨a, h₁⟩, .inl ⟨b, h₂⟩, ha, hb,
        fun heq => hn (congrArg Subtype.val (Sum.inl.inj heq))⟩
    · exact ⟨.inl ⟨a, h₁⟩, .inr ⟨a, h₂⟩, ha, ha, by simp⟩
    · exact ⟨.inr ⟨b, h₁⟩, .inl ⟨b, h₂⟩, hb, hb, by simp⟩
    · exact ⟨.inr ⟨b, h₁⟩, .inr ⟨a, h₂⟩, hb, ha,
        fun heq => hn (congrArg Subtype.val (Sum.inr.inj heq)).symm⟩
  obtain ⟨a, b, ha, hb, he⟩ := trace_matching E _ hall
  have hm : ∀ i, ∃ x ∈ C, M x = {a i, b i} := fun i => (mem_filter.mp (he i)).2
  choose f hc hM using hm
  refine ⟨f, hc, fun y => ?_⟩
  obtain ⟨z, hz⟩ := dom y
  let L := univ.filter fun i => a i = z
  let R := univ.filter fun i => b i = z
  have hl : L.card ≤ 1 := card_le_one_iff.mpr fun hi hj =>
    ha (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)
  have hr : R.card ≤ 1 := card_le_one_iff.mpr fun hi hj =>
    hb (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)
  have sub : (univ.filter fun i => D.adj (f i) y = true) ⊆ L ∪ R := by
    intro i hi
    have h := hz (f i) (hc i) (mem_filter.mp hi).2
    simpa [L, R, hM, eq_comm] using h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hl hr))

/-- The distinct inclusion-maximal nonempty traces. Heads with equal traces
    contribute only one member of this family. -/
noncomputable def maximalRootedTraces (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (r : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  let H := univ.image (rootedIncomingTrace q D r)
  exact H.filter fun T => T.Nonempty ∧ ∀ U ∈ H, T ⊆ U → U ⊆ T

private lemma trace_maximal_extension (r y : Fin n)
    (h : (rootedIncomingTrace q D r y).Nonempty) :
    ∃ T ∈ maximalRootedTraces q D r, rootedIncomingTrace q D r y ⊆ T := by
  classical
  let H := univ.image (rootedIncomingTrace q D r)
  let F := H.filter fun U => rootedIncomingTrace q D r y ⊆ U
  have hy : rootedIncomingTrace q D r y ∈ F :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), Subset.rfl⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image F card ⟨_, hy⟩
  obtain ⟨htH, hs⟩ := mem_filter.mp ht
  refine ⟨T, mem_filter.mpr ⟨htH, h.mono hs, ?_⟩, hs⟩
  intro U hu htu
  have huF : U ∈ F := mem_filter.mpr ⟨hu, hs.trans htu⟩
  exact (eq_of_subset_of_card_le htu (hmax U huF)).symm.subset

/-- At most two maximal traces may pass through a center. No coloring is imposed. -/
def TwoMaximalTracesAt (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (r : Fin n) : Prop :=
  ∀ x ∈ rootedTraceCenters q D r, ((maximalRootedTraces q D r).filter (x ∈ ·)).card ≤ 2

/-- DATG 9, Theorem 9.2. A matching of `2*q` orientations projects to a half-integral
    row packing of mass `q`. A single incident trace is paired with a dummy copy. -/
theorem twoMaximalTraces_halfPacking (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (hs : ∀ x ∈ rootedTraceCenters q D r, ∃ y, D.adj x y = true)
    (ht : TwoMaximalTracesAt q D r) : RootedHalfPacking q D r := by
  classical
  let H := maximalRootedTraces q D r
  let F (x : Fin n) := H.filter (x ∈ ·)
  let B (x : Fin n) : Finset Bool := if (F x).card = 1 then univ else {false}
  let M (x : Fin n) := F x ×ˢ B x
  have rep : ∀ T : Finset (Fin n), ∃ y, T ∈ H → rootedIncomingTrace q D r y = T := by
    intro T
    by_cases hT : T ∈ H
    · obtain ⟨y, _, hy⟩ := mem_image.mp (mem_filter.mp hT).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨r, fun h => False.elim (hT h)⟩
  choose g hg using rep
  apply trace_double_cover hq hf r M (fun a => g a.1)
  · intro x hx
    obtain ⟨y, hy⟩ := hs x hx
    have hxT : x ∈ rootedIncomingTrace q D r y :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, hx⟩
    obtain ⟨T, htT, hsub⟩ := trace_maximal_extension (q := q) (D := D) r y ⟨x, hxT⟩
    have pos : 0 < (F x).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨htT, hsub hxT⟩⟩
    have le : (F x).card ≤ 2 := ht x hx
    by_cases he : (F x).card = 1
    · simp [M, B, he]
    · have he' : (F x).card = 2 := by omega
      simp [M, B, he']
  · intro x _ a ha
    obtain ⟨htH, hxa⟩ := mem_filter.mp (mem_product.mp ha).1
    rw [← hg _ htH] at hxa
    exact (mem_filter.mp (mem_inter.mp hxa).1).2
  · intro y
    by_cases h : (rootedIncomingTrace q D r y).Nonempty
    · obtain ⟨T, htT, hsub⟩ := trace_maximal_extension r y h
      refine ⟨(T, false), fun x hx hxy => mem_product.mpr ⟨mem_filter.mpr ⟨htT, ?_⟩, ?_⟩⟩
      · exact hsub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, hx⟩)
      · unfold B; split <;> simp
    · exact ⟨(∅, false), fun x hx hxy =>
        False.elim (h ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, hx⟩⟩)⟩

private lemma rootedHalfPacking_sum (hf : ¬ D.hasDirectedCycleLe q) {r : Fin n}
    (f : Fin (2 * q) → Fin n) (hc : ∀ i, f i ∈ rootedTraceCenters q D r)
    (hl : ∀ y, (univ.filter fun i => D.adj (f i) y = true).card ≤ 2)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, ∑ y ∈ D.outNbrs (f i), w y ≤ 2 * ((∑ y, w y) - w r) := by
  simp only [OrientedDigraph.outNbrs, sum_filter]
  rw [sum_comm, ← sum_erase_eq_sub (mem_univ r), mul_sum]
  have hzero : (∑ i, if D.adj (f i) r = true then w r else 0) = 0 :=
    sum_eq_zero fun i _ => ite_eq_right (rootedTrace_avoids_root hf (hc i))
  rw [← sum_erase_add _ _ (mem_univ r), hzero, add_zero]
  apply sum_le_sum
  intro y _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl y) (hw y)

/-- Rooted half-integral packings at the maximum-weight root suffice. -/
theorem rootedHalfPacking_implies_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (hp : ∀ r, RootedHalfPacking q D r) :
    BinaryWeightedCH q D := by
  intro w hw
  obtain ⟨r, _, hr⟩ := exists_max_image univ w ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨f, hc, hl⟩ := hp r
  have bound := rootedHalfPacking_sum hf f hc hl w hw
  by_contra! bad
  have small : ∀ i, (∑ y, w y) - w r < (q : ℝ) * ∑ y ∈ D.outNbrs (f i), w y := by
    intro i
    linarith [bad (f i), hr (f i) (mem_univ _)]
  have hsum := sum_lt_sum_of_nonempty
    (show (univ : Finset (Fin (2 * q))).Nonempty from ⟨⟨0, by omega⟩, mem_univ _⟩)
    (fun i _ => small i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) q)]

/-- Weighted binary CH with at most two distinct maximal traces at each center.
    A sink itself witnesses the score bound. -/
theorem twoMaximalTraces_implies_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (ht : ∀ r, TwoMaximalTracesAt q D r) :
    BinaryWeightedCH q D := by
  by_cases hs : ∀ x, ∃ y, D.adj x y = true
  · exact rootedHalfPacking_implies_weightedCH hn hq hf fun r =>
      twoMaximalTraces_halfPacking hq hf r (fun x _ => hs x) (ht r)
  · obtain ⟨x, hx⟩ := not_forall.mp hs
    intro w hw
    refine ⟨x, ?_⟩
    have he : D.outNbrs x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hx ⟨y, (mem_filter.mp hy).2⟩
    rw [he, sum_empty, mul_zero, add_zero]
    exact single_le_sum (fun y _ => hw y) (mem_univ x)

end RootedTraces

/-! ## Positive small turns (DATG 9, Theorem 4.2) -/

section SmallTurns

variable {n q : ℕ} {D : OrientedDigraph n} {φ : Fin n → ℝ}

/-- Real representatives of circle phases, with the endpoint of the turn bound included. -/
def PositiveSmallTurn (q : ℕ) (D : OrientedDigraph n) (φ : Fin n → ℝ) : Prop :=
  ∀ x y, D.adj x y = true →
    0 < Int.fract (φ y - φ x) ∧ Int.fract (φ y - φ x) ≤ 1 / (q : ℝ)

private lemma turn_lift (p : ℕ → Fin n) (φ : Fin n → ℝ) (k : ℕ) :
    ∃ z : ℤ, (∑ i ∈ range k, Int.fract (φ (p (i+1)) - φ (p i))) =
      φ (p k) - φ (p 0) - z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + ⌊φ (p (k+1)) - φ (p k)⌋, ?_⟩
    rw [sum_range_succ, hz, Int.cast_add, Int.fract]
    ring

private lemma turn_disjoint (hq : 2 ≤ q) (ht : PositiveSmallTurn q D φ)
    (p : ℕ → Fin n) (hp : ∀ i, D.adj (p i) (p (i+1)) = true)
    (hm : ∀ i y, D.adj (p i) y = true →
      Int.fract (φ y - φ (p i)) ≤ Int.fract (φ (p (i+1)) - φ (p i)))
    (i j : ℕ) (hij : i < j) (hj : j < q) :
    Disjoint (D.outNbrs (p i)) (D.outNbrs (p j)) := by
  let t (k : ℕ) := Int.fract (φ (p (k+1)) - φ (p k))
  let L (k : ℕ) := ∑ a ∈ range k, t a
  have mon : Monotone L := fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h)
    fun a _ _ => (ht _ _ (hp a)).1.le
  have lim : L q ≤ 1 := by
    have hq' : (q : ℝ) ≠ 0 := by positivity
    calc
      _ ≤ ∑ _a ∈ range q, 1 / (q : ℝ) := sum_le_sum fun a _ => (ht _ _ (hp a)).2
      _ = 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hq']
  refine disjoint_left.mpr fun y hy hy' => ?_
  have hit (k : ℕ) (h : y ∈ D.outNbrs (p k)) :
      ∃ z : ℤ, L k < φ y - φ (p 0) - z ∧ φ y - φ (p 0) - z ≤ L (k+1) := by
    obtain ⟨z, hz⟩ := turn_lift p φ k
    have he := (mem_filter.mp h).2
    refine ⟨z + ⌊φ y - φ (p k)⌋, ?_⟩
    have hh : φ y - φ (p 0) - ↑(z + ⌊φ y - φ (p k)⌋) =
        L k + Int.fract (φ y - φ (p k)) := by
      change L k = _ at hz
      rw [Int.cast_add, hz, Int.fract]; ring
    rw [hh, show L (k+1) = L k + t k from sum_range_succ _ _]
    exact ⟨lt_add_of_pos_right _ (ht _ _ he).1, add_le_add le_rfl (hm _ _ he)⟩
  obtain ⟨a, ha, ha'⟩ := hit i hy
  obtain ⟨b, hb, hb'⟩ := hit j hy'
  have hz : L 0 = 0 := by simp [L]
  have h₁ : (b : ℝ) < a := by linarith [mon (show i+1 ≤ j from hij)]
  have h₂ : (a : ℝ) < b + 1 := by linarith [mon (Nat.zero_le i), mon (show j+1 ≤ q from hj)]
  have : b < a := by exact_mod_cast h₁
  have : a < b + 1 := by exact_mod_cast h₂
  omega

/-- The greedy selector gives distinct consecutive tails, disjoint rows, and no hit at the root. -/
theorem positiveSmallTurn_goodWindow (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (ht : PositiveSmallTurn q D φ) (hs : ∀ x, (D.outNbrs x).Nonempty) :
    ∃ s : Fin n → Fin n, (∀ x, D.adj x (s x) = true ∧
      ∀ y ∈ D.outNbrs x, Int.fract (φ y - φ x) ≤ Int.fract (φ (s x) - φ x)) ∧
      ∀ r, let p := fun i : ℕ => s^[i] r
           Set.InjOn p (range q) ∧ (∀ i < q, r ∉ D.outNbrs (p i)) ∧
           Set.PairwiseDisjoint (↑(range q) : Set ℕ) (fun i => D.outNbrs (p i)) := by
  choose s hm hm' using fun x =>
    exists_max_image _ (fun y => Int.fract (φ y - φ x)) (hs x)
  refine ⟨s, fun x => ⟨(mem_filter.mp (hm x)).2, hm' x⟩, fun r => ?_⟩
  let p := fun i : ℕ => s^[i] r
  have step (i : ℕ) : p (i+1) = s (p i) := Function.iterate_succ_apply' s i r
  have hp (i) : D.adj (p i) (p (i+1)) = true := by rw [step]; exact (mem_filter.mp (hm _)).2
  have hw (i) : D.hasWalk i r (p i) := by
    induction i with
    | zero => rfl
    | succ i ih => exact D.hasWalk_trans ih ⟨_, hp i, rfl⟩
  have hd : Set.PairwiseDisjoint (↑(range q) : Set ℕ) (fun i => D.outNbrs (p i)) := by
    have aux := turn_disjoint hq ht p hp (by
      intro i y he
      rw [step]
      exact hm' _ _ (mem_filter.mpr ⟨mem_univ _, he⟩))
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux i j h (mem_range.mp hj)
    · exact (aux j i h (mem_range.mp hi)).symm
  refine ⟨?_, fun i hi h => rootedTrace_avoids_root hf
    (mem_rootedTraceCenters.mpr ⟨i, hi, hw i⟩) (mem_filter.mp h).2, hd⟩
  intro i hi j hj he
  change p i = p j at he
  by_contra hne
  exact disjoint_left.mp (hd hi hj hne) (hm (p i)) (by
    change s (p i) ∈ D.outNbrs (p j)
    rw [← he]; exact hm _)

theorem positiveSmallTurn_implies_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (ht : PositiveSmallTurn q D φ) :
    BinaryWeightedCH q D := by
  intro w hw
  by_cases hs : ∀ x, (D.outNbrs x).Nonempty
  · obtain ⟨s, _, h⟩ := positiveSmallTurn_goodWindow hq hf ht hs
    obtain ⟨r, _, hr⟩ := exists_max_image univ w ⟨⟨0, hn⟩, mem_univ _⟩
    let p := fun i : ℕ => s^[i] r
    obtain ⟨_, hm, hd⟩ := h r
    have hsub : ((range q).biUnion fun i => D.outNbrs (p i)) ⊆ univ.erase r := by
      intro z hz
      obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨fun e => hm i (mem_range.mp hi)
        ((congrArg (fun y => y ∈ D.outNbrs (p i)) e).mp hz), mem_univ _⟩
    have hu := sum_le_sum_of_subset_of_nonneg hsub (f := w) (fun j _ _ => hw j)
    rw [sum_biUnion hd, sum_erase_eq_sub (mem_univ _)] at hu
    by_contra! bad
    have hsmall (i) : (∑ j, w j) - w r < (q : ℝ) * ∑ j ∈ D.outNbrs (p i), w j := by
      linarith [bad (p i), hr (p i) (mem_univ _)]
    have hlt := sum_lt_sum_of_nonempty (s := range q) ⟨0, mem_range.mpr (by omega)⟩
      (fun i _ => hsmall i)
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hlt
    exact hlt.not_ge (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  · obtain ⟨x, hx⟩ := not_forall.mp hs
    refine ⟨x, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hx, sum_empty, mul_zero, add_zero]
    exact single_le_sum (fun j _ => hw j) (mem_univ x)

end SmallTurns

/-! ## A circular common-successor nerve (DATG 5, Theorem 4.1)

We use the finite cyclic-order characterization. A position is a face with
a witnessing column. Every column is contained in one such face. Thus the
representation preserves all common intersections, including higher faces.
The two cuts describe an interval or its wrap-around complement.
-/

section CircularNerve

open MeasureTheory

variable {n q m : ℕ} {D : OrientedDigraph n}

/-- Consecutive positions on a circle of size `m`, with empty and full runs allowed. -/
def IsNerveArc (m : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b, a ≤ b ∧ b ≤ m ∧ (S = range b \ range a ∨ S = range m \ (range b \ range a))

/-- A cyclic sequence of witnessed faces containing all maximal faces.
Positions and witnesses may be repeated. -/
def CircularSuccessorNerve (D : OrientedDigraph n) : Prop :=
  ∃ (m : ℕ) (g : ℕ → Fin n),
    (∀ j, ∃ k < m, ∀ i, D.adj i j = true → D.adj i (g k) = true) ∧
    ∀ i, IsNerveArc m ((range m).filter fun k => D.adj i (g k) = true)

/-- The cyclic representation tests any family of rows, in particular every pair. -/
theorem circularNerve_commonFaces (h : CircularSuccessorNerve D) :
    ∃ (m : ℕ) (A : Fin n → Finset ℕ), (∀ i, IsNerveArc m (A i)) ∧
      ∀ S : Finset (Fin n), (∃ j, ∀ i ∈ S, D.adj i j = true) ↔
        ∃ k < m, ∀ i ∈ S, k ∈ A i := by
  obtain ⟨m, g, hg, ha⟩ := h
  refine ⟨m, fun i => (range m).filter (fun k => D.adj i (g k) = true), ha, fun S => ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨k, hk, h⟩ := hg j
    exact ⟨k, hk, fun i hi => mem_filter.mpr ⟨mem_range.mpr hk, h i (hj i hi)⟩⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨g k, fun i hi => (mem_filter.mp (hk i hi)).2⟩

private noncomputable def nerveFloor (x t : ℝ) : ℝ := ⌊t + x⌋

private lemma nerveFloor_integrable (x : ℝ) :
    IntervalIntegrable (nerveFloor x) volume 0 1 := by
  apply Monotone.intervalIntegrable
  intro a b h
  exact Int.cast_le.mpr (Int.floor_mono (add_le_add h le_rfl))

private lemma nerveFloor_mean (x : ℝ) :
    (∫ t in (0 : ℝ)..1, nerveFloor x t) =
      ((∫ t in (0 : ℝ)..1, t) + x) - ∫ t in (0 : ℝ)..1, Int.fract t := by
  have hx : IntervalIntegrable (fun t => t + x) volume 0 1 :=
    (continuous_id.add continuous_const).intervalIntegrable _ _
  have hf : IntervalIntegrable (fun t => Int.fract (t + x)) volume 0 1 :=
    hx.sub (nerveFloor_integrable x)
  have he : (∫ t in (0 : ℝ)..1, Int.fract (t + x)) = ∫ t in (0 : ℝ)..1, Int.fract t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
    simpa only [zero_add] using (Int.fract_periodic ℝ).intervalIntegral_add_eq x 0
  have he' : nerveFloor x = fun t => (t + x) - Int.fract (t + x) := by
    ext t
    exact (Int.self_sub_fract _).symm
  rw [he', intervalIntegral.integral_sub hx hf, he,
    intervalIntegral.integral_add (f := fun t : ℝ => t) (g := fun _ => x)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
  simp

/-- Count the translated regular polygon by rounding the cumulative mass in units of `1/q`. -/
private noncomputable def nerveHits (v : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℤ :=
  ⌊t + ∑ i ∈ range (k+1), v i⌋ - ⌊t + ∑ i ∈ range k, v i⌋

private lemma nerveHits_prefix (v : ℕ → ℝ) (t : ℝ) (b : ℕ) :
    ∑ i ∈ range b, nerveHits v t i = ⌊t + ∑ i ∈ range b, v i⌋ - ⌊t⌋ := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, ih, nerveHits]; omega

private lemma nerveHits_total {v : ℕ → ℝ} (ht : ∑ i ∈ range m, v i = (q : ℝ)) (t : ℝ) :
    ∑ i ∈ range m, nerveHits v t i = (q : ℤ) := by
  rw [nerveHits_prefix, ht, Int.floor_add_natCast]; omega

private lemma nerveHits_interval {v : ℕ → ℝ} (ht : ∑ i ∈ range m, v i = (q : ℝ))
    {S : Finset ℕ} (ha : IsNerveArc m S) :
    ∃ a b : ℝ, ∑ i ∈ S, v i = b - a ∧
      ∀ t, (∑ i ∈ S, nerveHits v t i) = ⌊t + b⌋ - ⌊t + a⌋ := by
  obtain ⟨a, b, hab, hbm, h⟩ := ha
  have he (t) : ∑ i ∈ range b \ range a, nerveHits v t i =
      ⌊t + ∑ i ∈ range b, v i⌋ - ⌊t + ∑ i ∈ range a, v i⌋ := by
    rw [sum_sdiff_eq_sub (range_mono hab), nerveHits_prefix, nerveHits_prefix]; omega
  rcases h with rfl | rfl
  · exact ⟨_, _, sum_sdiff_eq_sub (range_mono hab), he⟩
  have hsub : range b \ range a ⊆ range m := sdiff_subset.trans (range_mono hbm)
  refine ⟨∑ i ∈ range b, v i, (∑ i ∈ range a, v i) + q, ?_, fun t => ?_⟩
  · rw [sum_sdiff_eq_sub hsub, ht, sum_sdiff_eq_sub (range_mono hab)]; ring
  · rw [sum_sdiff_eq_sub hsub, nerveHits_total ht, he, ← add_assoc, Int.floor_add_natCast]
    omega

private noncomputable def nerveMiss (v : ℕ → ℝ) (S : Finset ℕ) (t : ℝ) : ℝ :=
  if (∑ i ∈ S, v i) < 1 then 1 - ↑(∑ i ∈ S, nerveHits v t i) else 0

private lemma nerveMiss_integral {v : ℕ → ℝ} (ht : ∑ i ∈ range m, v i = (q : ℝ))
    {S : Finset ℕ} (ha : IsNerveArc m S) :
    IntervalIntegrable (nerveMiss v S) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, nerveMiss v S t) = max 0 (1 - ∑ i ∈ S, v i) := by
  obtain ⟨a, b, he, hh⟩ := nerveHits_interval ht ha
  by_cases hs : (∑ i ∈ S, v i) < 1
  · have hfun : nerveMiss v S = fun t => 1 - (nerveFloor b t - nerveFloor a t) := by
      ext t
      rw [nerveMiss, ite_eq_left hs, hh, Int.cast_sub]; rfl
    rw [hfun, max_eq_right (sub_nonneg.mpr hs.le)]
    have hi := (nerveFloor_integrable b).sub (nerveFloor_integrable a)
    refine ⟨intervalIntegrable_const.sub hi, ?_⟩
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_sub (nerveFloor_integrable b) (nerveFloor_integrable a),
      nerveFloor_mean, nerveFloor_mean, intervalIntegral.integral_const, he]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  · have hfun : nerveMiss v S = fun _ => 0 := by ext t; exact ite_eq_right hs
    rw [hfun, max_eq_left (sub_nonpos.mpr (le_of_not_gt hs))]
    exact ⟨intervalIntegrable_const, by simp⟩

private lemma nerveMiss_bounds {v : ℕ → ℝ} (ht : ∑ i ∈ range m, v i = (q : ℝ))
    {S : Finset ℕ} (ha : IsNerveArc m S) (t : ℝ) :
    0 ≤ nerveMiss v S t ∧ ((∑ i ∈ S, nerveHits v t i) = 0 → nerveMiss v S t = 1) := by
  obtain ⟨a, b, he, hh⟩ := nerveHits_interval ht ha
  have h₁ := Int.lt_floor_add_one (t + a)
  have h₂ := Int.floor_le (t + b)
  have h₃ := Int.lt_floor_add_one (t + b)
  have h₄ := Int.floor_le (t + a)
  rw [nerveMiss, he, hh]
  split
  · have hu : (⌊t + b⌋ : ℝ) - ⌊t + a⌋ < 2 := by linarith
    have hu' : ⌊t + b⌋ - ⌊t + a⌋ < 2 := by exact_mod_cast hu
    refine ⟨sub_nonneg.mpr (by exact_mod_cast (show ⌊t+b⌋ - ⌊t+a⌋ ≤ 1 by omega)), ?_⟩
    intro h
    rw [h, Int.cast_zero, sub_zero]
  · refine ⟨le_rfl, fun h => ?_⟩
    have h' : (⌊t + b⌋ : ℝ) - ⌊t + a⌋ = 0 := by exact_mod_cast h
    linarith

private lemma nerveHits_miss_row (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (g : ℕ → Fin n) {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (ht : ∑ i ∈ range m, v i = (q : ℝ)) (t : ℝ) :
    ∃ x, ∑ i ∈ (range m).filter (fun i => D.adj x (g i) = true), nerveHits v t i = 0 := by
  let H := (range m).filter fun i => 0 < nerveHits v t i
  have hnn (i) : 0 ≤ nerveHits v t i := by
    rw [nerveHits, sum_range_succ]
    exact sub_nonneg.mpr (Int.floor_mono (by linarith [hv i]))
  have hcard : H.card ≤ q := by
    have hle : (H.card : ℤ) ≤ (q : ℤ) := by
      calc
        _ = ∑ _i ∈ H, (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ H, nerveHits v t i :=
          sum_le_sum fun _ hi => (mem_filter.mp hi).2
        _ ≤ ∑ i ∈ range m, nerveHits v t i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hnn i
        _ = _ := nerveHits_total ht t
    exact_mod_cast hle
  by_contra! he
  apply (globalTrace_strict hf ⟨0, hn⟩ (H.image g) ?_).not_ge (card_image_le.trans hcard)
  intro x
  by_contra! h
  apply he x
  refine sum_eq_zero fun i hi => ?_
  apply le_antisymm _ (hnn _)
  by_contra! hp
  exact h (g i) (mem_image_of_mem g (mem_filter.mpr ⟨(mem_filter.mp hi).1, hp⟩))
    (mem_filter.mp hi).2

/-- The integer translates of a regular polygon miss some row at every shift.
Integration recovers the exact sum of miss probabilities. -/
theorem regularPolygon_nerve_bound (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (g : ℕ → Fin n) (ha : ∀ i, IsNerveArc m ((range m).filter fun k => D.adj i (g k) = true))
    (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i ∈ range m, v i = (q : ℝ)) :
    1 ≤ ∑ i, max 0 (1 - ∑ k ∈ (range m).filter (fun k => D.adj i (g k) = true), v k) := by
  let A (i) := (range m).filter fun k => D.adj i (g k) = true
  let F (i) := nerveMiss v (A i)
  have hi (i) (_ : i ∈ univ) : IntervalIntegrable (F i) volume 0 1 :=
    (nerveMiss_integral ht (ha i)).1
  have hsum : IntervalIntegrable (fun t => ∑ i, F i t) volume 0 1 := by
    have heq : (∑ i, F i) = fun t => ∑ i, F i t := by
      funext t
      exact Finset.sum_apply t univ F
    rw [← heq]
    exact IntervalIntegrable.sum univ hi
  have he (t : ℝ) : 1 ≤ ∑ i, F i t := by
    obtain ⟨x, hx⟩ := nerveHits_miss_row hn hf g hv ht t
    exact le_trans (nerveMiss_bounds ht (ha x) t |>.2 hx).ge
      (single_le_sum (f := fun i => F i t) (fun i _ => (nerveMiss_bounds ht (ha i) t).1)
        (mem_univ x))
  have hu := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    intervalIntegrable_const hsum (fun t _ => he t)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_finsetSum hi] at hu
  simp only [sub_zero, smul_eq_mul, one_mul] at hu
  refine hu.trans_eq (sum_congr rfl fun i _ => ?_)
  exact (nerveMiss_integral ht (ha i)).2

/-- Push column masses to containing faces. The arc masses can only increase. -/
theorem circularNerve_deficit (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (h : CircularSuccessorNerve D) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) :
    1 ≤ ∑ i, max 0 (1 - (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) := by
  obtain ⟨m, g, hg, ha⟩ := h
  choose f hfm hfg using hg
  let v (k : ℕ) := (q : ℝ) * ∑ j ∈ univ.filter (fun j => f j = k), w j
  have hv (k) : 0 ≤ v k := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => hw j)
  have htot : ∑ k ∈ range m, v k = (q : ℝ) := by
    unfold v
    rw [← mul_sum, sum_fiberwise_of_maps_to (g := f)
      (fun j _ => mem_range.mpr (hfm j)), hs, mul_one]
  refine (regularPolygon_nerve_bound hn hf g ha v hv htot).trans (sum_le_sum fun i _ => ?_)
  apply max_le_max le_rfl
  apply sub_le_sub_left
  let A := (range m).filter fun k => D.adj i (g k) = true
  have hmap : ∀ j ∈ D.outNbrs i, f j ∈ A := fun j hj =>
    mem_filter.mpr ⟨mem_range.mpr (hfm j), hfg j i (mem_filter.mp hj).2⟩
  unfold v
  rw [← mul_sum, ← sum_fiberwise_of_maps_to hmap]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
      (fun j _ _ => hw j)) (Nat.cast_nonneg _)

/-- The diagonal mass pays for the missed rows. Strict failure saves a positive
amount on at least one coordinate even when the input lies on the boundary. -/
theorem circularNerve_implies_weightedCH (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (h : CircularSuccessorNerve D) : BinaryWeightedCH q D := by
  intro w hw
  by_contra! bad
  obtain ⟨v, hv⟩ : ∃ v, 0 < w v := by
    by_contra! hle
    have hz (i) := le_antisymm (hle i) (hw i)
    simpa [hz] using bad ⟨0, hn⟩
  let W := ∑ i, w i
  have hW : 0 < W := hv.trans_le (single_le_sum (fun j _ => hw j) (mem_univ v))
  let x (i) := w i / W
  have hx (i) : 0 ≤ x i := div_nonneg (hw i) hW.le
  have hxs : ∑ i, x i = 1 := by unfold x; rw [← sum_div]; exact div_self hW.ne'
  have hu (i) : 1 - (q : ℝ) * ∑ j ∈ D.outNbrs i, x j < x i := by
    unfold x
    rw [← sum_div, ← mul_div_assoc, sub_lt_iff_lt_add, ← add_div, one_lt_div hW]
    exact bad i
  have hlt := sum_lt_sum (s := univ) (fun i _ => max_le (hx i) (hu i).le)
    ⟨v, mem_univ _, max_lt (div_pos hv hW) (hu v)⟩
  exact hlt.not_ge (hxs.le.trans (circularNerve_deficit hn hf h x hx hxs))

/-- A circle is represented by the half-open fundamental domain `[0,1)`.
Each arc is an interval or its circular complement. The common point test
is imposed on every face of the Dowker nerve. -/
def RealNerveArcs (D : OrientedDigraph n) (A : Fin n → Set ℝ) : Prop :=
  (∀ i, ∃ a b : ℝ, a ≤ b ∧
    ((∀ t ∈ Set.Ico (0 : ℝ) 1, t ∈ A i ↔ a ≤ t ∧ t < b) ∨
     (∀ t ∈ Set.Ico (0 : ℝ) 1, t ∈ A i ↔ ¬ (a ≤ t ∧ t < b)))) ∧
  ∀ S : Finset (Fin n), (∃ j, ∀ i ∈ S, D.adj i j = true) ↔
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i ∈ S, t ∈ A i

theorem RealNerveArcs.pair {A : Fin n → Set ℝ} (h : RealNerveArcs D A) (i j : Fin n) :
    (∃ y, D.adj i y = true ∧ D.adj j y = true) ↔
      ∃ t ∈ Set.Ico (0 : ℝ) 1, t ∈ A i ∩ A j := by
  simpa only [Finset.forall_mem_insert, mem_singleton, forall_eq, Set.mem_inter_iff] using
    h.2 {i, j}

private lemma nerve_sorted_cut {p : Fin n → ℝ} (hp : Monotone p) (a : ℝ) :
    ∃ k ≤ n, ∀ i : Fin n, p i < a ↔ i.val < k := by
  let S := univ.filter fun i => a ≤ p i
  by_cases h : S.Nonempty
  · obtain ⟨j, hj, hmin⟩ := exists_min_image S Fin.val h
    refine ⟨j.val, j.isLt.le, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · exact lt_of_not_ge fun hji => hi.not_ge ((mem_filter.mp hj).2.trans (hp hji))
    · exact lt_of_not_ge fun hle => hi.not_ge (hmin i (mem_filter.mpr ⟨mem_univ _, hle⟩))
  · exact ⟨n, le_rfl, fun i => ⟨fun _ => i.isLt, fun _ => lt_of_not_ge fun hle =>
      h ⟨i, mem_filter.mpr ⟨mem_univ _, hle⟩⟩⟩⟩

private lemma nerve_facet_point {A : Fin n → Set ℝ} (h : RealNerveArcs D A) (j : Fin n) :
    ∃ y t, t ∈ Set.Ico (0 : ℝ) 1 ∧ D.inNbrs j ⊆ D.inNbrs y ∧
      ∀ i, D.adj i y = true ↔ t ∈ A i := by
  let F := univ.filter fun y => D.inNbrs j ⊆ D.inNbrs y
  obtain ⟨y, hy, hmax⟩ := exists_max_image F (fun u => (D.inNbrs u).card)
    ⟨j, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  have hs := (mem_filter.mp hy).2
  obtain ⟨t, ht, hm⟩ := (h.2 (D.inNbrs y)).mp ⟨y, fun _ hi => (mem_filter.mp hi).2⟩
  refine ⟨y, t, ht, hs, fun i => ⟨fun hi => hm i (mem_filter.mpr ⟨mem_univ _, hi⟩), ?_⟩⟩
  intro hi
  obtain ⟨z, hz⟩ := (h.2 (insert i (D.inNbrs y))).mpr
    ⟨t, ht, (Finset.forall_mem_insert _ _ _).mpr ⟨hi, hm⟩⟩
  have hyz : D.inNbrs y ⊆ D.inNbrs z :=
    fun u hu => mem_filter.mpr ⟨mem_univ _, hz u (mem_insert_of_mem hu)⟩
  have he := eq_of_subset_of_card_le hyz (hmax z (mem_filter.mpr ⟨mem_univ _, hs.trans hyz⟩))
  have hi' : i ∈ D.inNbrs z := mem_filter.mpr ⟨mem_univ _, hz i (mem_insert_self _ _)⟩
  rw [← he] at hi'
  exact (mem_filter.mp hi').2

/-- Mark one point of a maximal containing face for each column, then sort the marks. -/
theorem RealNerveArcs.circular {A : Fin n → Set ℝ} (h : RealNerveArcs D A) (hn : 0 < n) :
    CircularSuccessorNerve D := by
  choose y t ht hs hm using nerve_facet_point h
  let σ := Tuple.sort t
  let p := t ∘ σ
  have hp : Monotone p := Tuple.monotone_sort t
  let g (k : ℕ) := if hk : k < n then y (σ ⟨k, hk⟩) else ⟨0, hn⟩
  have eg (k : Fin n) : g k.val = y (σ k) := by simp [g, k.isLt]
  refine ⟨n, g, fun j => ⟨(σ.symm j).val, (σ.symm j).isLt, fun i hij => ?_⟩, fun i => ?_⟩
  · rw [eg, Equiv.apply_symm_apply]
    exact (mem_filter.mp (hs j (mem_filter.mpr ⟨mem_univ _, hij⟩))).2
  obtain ⟨a, b, hab, ha⟩ := h.1 i
  obtain ⟨l, hl, el⟩ := nerve_sorted_cut hp a
  obtain ⟨u, hu, eu⟩ := nerve_sorted_cut hp b
  have hlu : l ≤ u := by
    by_contra! hlt
    let k : Fin n := ⟨u, by omega⟩
    exact (lt_irrefl u) ((eu k).mp (((el k).mpr hlt).trans_le hab))
  have cut (k : ℕ) (hk : k < n) :
      (a ≤ p ⟨k, hk⟩ ∧ p ⟨k, hk⟩ < b) ↔ k < u ∧ ¬k < l := by
    rw [← not_lt, el, eu, and_comm]
  have em (k : ℕ) (hk : k < n) : D.adj i (g k) = true ↔ p ⟨k, hk⟩ ∈ A i := by
    rw [show g k = y (σ ⟨k, hk⟩) from eg ⟨k, hk⟩]
    exact hm _ _
  refine ⟨l, u, hlu, hu, ?_⟩
  rcases ha with hrun | hrun
  · left
    ext k
    simp only [mem_filter, mem_range, mem_sdiff]
    by_cases hk : k < n
    · rw [and_iff_right hk, em k hk, hrun (p ⟨k, hk⟩) (ht (σ ⟨k, hk⟩)), cut k hk]
    · omega
  · right
    ext k
    simp only [mem_filter, mem_range, mem_sdiff]
    by_cases hk : k < n
    · rw [and_iff_right hk, and_iff_right hk, em k hk, hrun (p ⟨k, hk⟩) (ht (σ ⟨k, hk⟩)), cut k hk]
    · simp [hk]

theorem RealNerveArcs.weightedCH {A : Fin n → Set ℝ} (h : RealNerveArcs D A)
    (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q) : BinaryWeightedCH q D :=
  circularNerve_implies_weightedCH hn hf (h.circular hn)

end CircularNerve

/-! ## Directed periods and the killed Laplacian (DATG 12, Theorem 6.1) -/

section DirectedPeriods

variable {n q : ℕ} {D : OrientedDigraph n} {π : Fin n → ℝ}

/-- Positive left nullvector of the out-Laplacian. Scaling is immaterial. -/
def IsDATGPeriod (D : OrientedDigraph n) (π : Fin n → ℝ) : Prop :=
  (∀ v, 0 < π v) ∧ ∀ v, ∑ i ∈ D.inNbrs v, π i = D.outDeg v * π v

/-- A probability on rows whose expected load on every column is at most one. -/
def IsPeriodDual (q : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
    ∀ v, p v + q * ∑ i ∈ D.inNbrs v, p i ≤ 1

private lemma period_swap (D : OrientedDigraph n) (p w : Fin n → ℝ) :
    ∑ i, p i * ∑ j ∈ D.outNbrs i, w j =
      ∑ j, (∑ i ∈ D.inNbrs j, p i) * w j := by
  simp only [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, sum_filter, mul_sum, sum_mul,
    mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]

theorem IsPeriodDual.weightedCH {p : Fin n → ℝ} (h : IsPeriodDual q D p) :
    BinaryWeightedCH q D := by
  intro w hw
  by_contra! bad
  obtain ⟨v, hv⟩ : ∃ i, 0 < p i := by
    by_contra! hle
    linarith [sum_nonpos (s := univ) (fun i _ => hle i), h.2.1]
  have hlt := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (bad i).le (h.1 i))
    ⟨v, mem_univ _, mul_lt_mul_of_pos_left (bad v) hv⟩
  have hu := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right (h.2.2 j) (hw j)
  simp only [mul_add, mul_left_comm (p _) (q : ℝ), sum_add_distrib, ← mul_sum] at hlt
  rw [← sum_mul, h.2.1, one_mul, period_swap] at hlt
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, one_mul] at hu
  exact hlt.not_ge hu

private lemma period_normalize {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hpos : 0 < ∑ i, p i) (h : ∀ v, p v + q * ∑ i ∈ D.inNbrs v, p i ≤ ∑ i, p i) :
    IsPeriodDual q D (fun i => p i / ∑ j, p j) := by
  refine ⟨fun i => div_nonneg (hp i) hpos.le, ?_, fun v => ?_⟩
  · rw [← sum_div, div_self hpos.ne']
  · rw [← sum_div, ← mul_div_assoc, ← add_div]
    exact (div_le_one hpos).mpr (h v)

/-- Pair the killed potential inequality with the stationary period. -/
theorem killedLaplacian_period_bound (hπ : IsDATGPeriod D π) (v : Fin n) (f : Fin n → ℝ)
    (hv : f v = 0)
    (hoff : ∀ i, i ≠ v → D.outDeg i * f i - ∑ j ∈ D.outNbrs i, f j ≤ 1)
    (hem : (q : ℝ) * D.outDeg v ≤ ∑ j ∈ D.outNbrs v, f j) :
    (1 + (q : ℝ) * D.outDeg v) * π v ≤ ∑ i, π i := by
  let L (i) := D.outDeg i * f i - ∑ j ∈ D.outNbrs i, f j
  have hz : ∑ i, π i * L i = 0 := by
    simp only [L, mul_sub, sum_sub_distrib, period_swap, hπ.2]
    apply sub_eq_zero.mpr
    exact sum_congr rfl fun i _ => by ring
  have hu := sum_le_sum (s := univ.erase v) fun i hi =>
    mul_le_mul_of_nonneg_left (show L i ≤ 1 from hoff i (mem_erase.mp hi).1) (hπ.1 i).le
  simp only [mul_one, sum_erase_eq_sub (mem_univ v), hz, L, hv, mul_zero] at hu
  linarith [mul_le_mul_of_nonneg_left hem (hπ.1 v).le]

/-- A different potential may be chosen for each root. -/
theorem rootPotential_implies_weightedCH (hn : 0 < n) (hπ : IsDATGPeriod D π)
    (h : ∀ v, ∃ f : Fin n → ℝ, f v = 0 ∧
      (∀ i, i ≠ v → D.outDeg i * f i - ∑ j ∈ D.outNbrs i, f j ≤ 1) ∧
      (q : ℝ) * D.outDeg v ≤ ∑ j ∈ D.outNbrs v, f j) :
    BinaryWeightedCH q D := by
  have hpos : 0 < ∑ i, π i := sum_pos (fun i _ => hπ.1 i) ⟨⟨0, hn⟩, mem_univ _⟩
  apply IsPeriodDual.weightedCH (p := fun i => π i / ∑ j, π j)
  apply period_normalize (fun i => (hπ.1 i).le) hpos
  intro v
  obtain ⟨f, hv, hoff, hem⟩ := h v
  rw [hπ.2]
  linarith [killedLaplacian_period_bound hπ v f hv hoff hem]

/-- Equation (25) certifies the actual normalized repaired vector. -/
theorem periodRepair_dual (hπ : IsDATGPeriod D π) (r : Fin n → ℝ) {C : ℝ} (hc : 0 < C)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ π i) (hm : ∑ i, r i ≤ (∑ i, π i) - C)
    (hpay : ∀ v, max 0 ((1 + (q : ℝ) * D.outDeg v) * π v - C) ≤
      q * ∑ i ∈ D.inNbrs v, r i) :
    IsPeriodDual q D (fun i => (π i - r i) / ∑ j, (π j - r j)) := by
  have hmass : C ≤ ∑ i, (π i - r i) := by rw [sum_sub_distrib]; linarith
  apply period_normalize (p := fun i => π i - r i) (fun i => sub_nonneg.mpr (hr i).2)
    (hc.trans_le hmass)
  intro v
  rw [sum_sub_distrib, hπ.2]
  apply le_trans _ hmass
  linarith [(le_max_right _ _).trans (hpay v), (hr v).1]

theorem periodRepair_implies_weightedCH (hπ : IsDATGPeriod D π) (r : Fin n → ℝ)
    {C : ℝ} (hc : 0 < C) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ π i)
    (hm : ∑ i, r i ≤ (∑ i, π i) - C)
    (hpay : ∀ v, max 0 ((1 + (q : ℝ) * D.outDeg v) * π v - C) ≤
      q * ∑ i ∈ D.inNbrs v, r i) : BinaryWeightedCH q D :=
  (periodRepair_dual hπ r hc hr hm hpay).weightedCH

end DirectedPeriods

end DATG.Capstone
