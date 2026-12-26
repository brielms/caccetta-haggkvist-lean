import LeanCH.DATG.BallPinTowerTwoOrbitAndCapacityCH

/-!
# Cycle conflicts, acyclic covers, numerical ranges and local group tests

Pillars 45, 46, 48 and 50. The cycle gas and the Bernoulli arc model use
finite sums. Rank conditions use the variational half-plane description.
Fractional cover bounds are expressed by feasibility of the covering LP.
The circle-group criterion works for arbitrary groups with no commutativity
assumption, and the rack criterion allows different probe words at each target.
-/

open Finset

namespace DATG.Capstone.Shearer

open scoped Classical
noncomputable section

/-! ### Finite product laws and the cycle gas

The same independence identity handles signed row weights for the gas
and Bernoulli probabilities for acyclic conditioning. -/

section ProductLaw

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

def event (K : ι → β → ℝ) (P : (ι → β) → Prop) : ℝ :=
  ∑ f, if P f then ∏ i, K i (f i) else 0

private lemma event_true (K : ι → β → ℝ) (h : ∀ i, ∑ j, K i j = 1) :
    event K (fun _ => True) = 1 := by
  simp only [event, ite_true, ← Fintype.prod_sum K, h, prod_const_one]

private lemma cylinder (K : ι → β → ℝ) (h : ∀ i, ∑ j, K i j = 1)
    (S : Finset ι) (g : ι → β) :
    event K (fun f => ∀ i ∈ S, f i = g i) = ∏ i ∈ S, K i (g i) := by
  let L (i : ι) (b : β) := if i ∈ S ∧ b ≠ g i then 0 else K i b
  have row (i) : ∑ b, L i b = if i ∈ S then K i (g i) else 1 := by
    by_cases hi : i ∈ S
    · simp [L, hi, ite_not]
    · simp [L, hi, h i]
  calc
    _ = ∑ f : ι → β, ∏ i, L i (f i) := by
      apply sum_congr rfl
      intro f _
      split_ifs with hf
      · apply prod_congr rfl
        intro i _
        exact (ite_eq_right fun hh => hh.2 (hf i hh.1)).symm
      · push Not at hf
        obtain ⟨i, hi, he⟩ := hf
        exact (prod_eq_zero (mem_univ i) (show L i (f i) = 0 from ite_eq_left ⟨hi, he⟩)).symm
    _ = _ := by rw [← Fintype.prod_sum L]; simp_rw [row]; rw [← prod_filter]; simp

private lemma independent (K : ι → β → ℝ) (h : ∀ i, ∑ j, K i j = 1)
    (S : Finset ι) (P R : (ι → β) → Prop)
    (hp : ∀ f g, (∀ i ∈ S, f i = g i) → (P f ↔ P g))
    (hr : ∀ f g, (∀ i ∉ S, f i = g i) → (R f ↔ R g)) :
    event K (fun f => P f ∧ R f) = event K P * event K R := by
  let splice (f g : ι → β) (i : ι) := if i ∈ S then f i else g i
  let e (z : (ι → β) × (ι → β)) := (splice z.1 z.2, splice z.2 z.1)
  have inv : Function.Involutive e := by
    intro z
    ext i <;> by_cases hi : i ∈ S <;> simp [e, splice, hi]
  rw [← mul_one (event K (fun f => P f ∧ R f)), ← event_true K h]
  unfold event
  rw [sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective e inv.bijective _ _ ?_
  rintro ⟨f,g⟩
  have hp' := hp f (splice f g) (by intro i hi; simp [splice, hi])
  have hr' := hr f (splice g f) (by intro i hi; simp [splice, hi])
  simp only [e, ← hp', ← hr', ite_true]
  by_cases hP : P f <;> by_cases hR : R f <;> simp [hP, hR]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [splice, hi, mul_comm]

end ProductLaw

variable {n q : ℕ} {D : OrientedDigraph n}

/-- Fix the successor off the cycle to distinguish precisely the cyclic orders. -/
def Cycle (D : OrientedDigraph n) :=
  {z : Finset (Fin n) × (Fin n → Fin n) //
    PathSimpleCycle D z.1 z.2 ∧ ∀ i ∉ z.1, z.2 i = i}

instance cycleFinite (D : OrientedDigraph n) : Fintype (Cycle D) :=
  inferInstanceAs (Fintype {z : Finset (Fin n) × (Fin n → Fin n) //
    PathSimpleCycle D z.1 z.2 ∧ ∀ i ∉ z.1, z.2 i = i})

def verts (c : Cycle D) : Finset (Fin n) := c.val.1

def succMap (c : Cycle D) : Fin n → Fin n := c.val.2

private lemma cycleSpec (c : Cycle D) : PathSimpleCycle D (verts c) (succMap c) :=
  c.property.1

private lemma stable (c : Cycle D) {i} (hi : i ∈ verts c) : succMap c i ∈ verts c := by
  have := mem_image_of_mem (succMap c) hi
  rwa [(cycleSpec c).perm] at this

private lemma cycleLarge (c : Cycle D) : 3 ≤ (verts c).card := by
  obtain ⟨i, hi⟩ := (cycleSpec c).nonempty
  have hj := stable c hi
  have hk := stable c hj
  have hi' := (cycleSpec c).edge i hi
  have hj' := (cycleSpec c).edge _ hj
  have a : i ≠ succMap c i := fun h => by rw [← h, D.irrefl] at hi'; contradiction
  have b : succMap c i ≠ succMap c (succMap c i) := fun h => by
    rw [← h, D.irrefl] at hj'; contradiction
  have d : i ≠ succMap c (succMap c i) := fun h => by
    rw [← h, D.antisymm _ _ hi'] at hj'; contradiction
  have sub : {i, succMap c i, succMap c (succMap c i)} ⊆ verts c := by
    intro j h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  simpa [a, b, d] using card_le_card sub

def Occurs (c : Cycle D) (f : Fin n → Fin n) : Prop :=
  ∀ i ∈ verts c, f i = succMap c i

private lemma cycleUnique (c d : Cycle D) (f : Fin n → Fin n)
    (hc : Occurs c f) (hd : Occurs d f) (h : ¬ Disjoint (verts c) (verts d)) : c = d := by
  obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h
  have reach (a b : Cycle D) (ha : Occurs a f) (hb : Occurs b f)
      (hia : i ∈ verts a) (hib : i ∈ verts b) : verts a ⊆ verts b := by
    intro j hj
    obtain ⟨k, rfl⟩ := (cycleSpec a).orbit i hia j hj
    have hh (k : ℕ) : (succMap a)^[k] i ∈ verts a ∧ (succMap a)^[k] i ∈ verts b := by
      induction k with
      | zero => exact ⟨hia, hib⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨stable a ih.1, by rw [← ha _ ih.1, hb _ ih.2]; exact stable b ih.2⟩
    exact (hh k).2
  have eq := Subset.antisymm (reach c d hc hd hi hi') (reach d c hd hc hi' hi)
  apply Subtype.ext
  apply Prod.ext eq
  funext j
  by_cases hj : j ∈ verts c
  · exact (hc _ hj).symm.trans (hd _ (eq ▸ hj))
  · exact (c.property.2 j hj).trans (d.property.2 j (show j ∉ verts d by rwa [← eq])).symm

/-- Restrict the cycle list to an induced vertex set. -/
def inside (D : OrientedDigraph n) (U : Finset (Fin n)) : Finset (Cycle D) :=
  univ.filter fun c => verts c ⊆ U

def rest {α : Type*} (F : α → Finset (Fin n)) (S : Finset α) (A : Finset (Fin n)) :=
  S.filter fun c => Disjoint A (F c)

def avoid (K : Fin n → Fin n → ℝ) (S : Finset (Cycle D)) :=
  event K fun f => ∀ c ∈ S, ¬ Occurs c f

def activity (K : Fin n → Fin n → ℝ) (c : Cycle D) :=
  ∏ i ∈ verts c, K i (succMap c i)

/-- The deletion recurrence and empty value uniquely specify the signed
independence polynomial on the intersection graph of the footprints. -/
structure Recurrence {α : Type*} (F : α → Finset (Fin n)) (S : Finset α)
    (p : α → ℝ) (Q : Finset α → ℝ) : Prop where
  base : Q ∅ = 1
  step : ∀ T ⊆ S, ∀ c ∈ T, Q (T.erase c) - Q T = p c * Q (rest F T (F c))

private lemma subRest {α : Type*} (F : α → Finset (Fin n)) (S : Finset α)
    (a : α) (h : (F a).Nonempty) : rest F S (F a) ⊆ S.erase a := by
  intro b hb
  obtain ⟨hb', hd⟩ := mem_filter.mp hb
  refine mem_erase.mpr ⟨?_, hb'⟩
  rintro rfl
  exact (not_disjoint_iff.mpr ⟨h.choose, h.choose_spec, h.choose_spec⟩) hd

theorem cycle_recurrence (K : Fin n → Fin n → ℝ) (h : ∀ i, ∑ j, K i j = 1)
    (S : Finset (Cycle D)) : Recurrence verts S (activity K) (avoid K) := by
  constructor
  · simpa [avoid] using event_true K h
  intro T _ c hc
  let A (f : Fin n → Fin n) := ∀ d ∈ rest verts T (verts c), ¬ Occurs d f
  have hA (f g) (he : ∀ i ∉ verts c, f i = g i) : A f ↔ A g := by
    have aux (r s) (e : ∀ i ∉ verts c, r i = s i) (hr : A r) : A s := by
      intro d hd hs
      apply hr d hd
      intro i hi
      exact (e i (fun h' => disjoint_left.mp (mem_filter.mp hd).2 h' hi)).trans (hs i hi)
    exact ⟨aux f g he, aux g f (fun _ hi => (he _ hi).symm)⟩
  have hp (f g) (he : ∀ i ∈ verts c, f i = g i) : Occurs c f ↔ Occurs c g := by
    exact ⟨fun hf i hi => (he i hi).symm.trans (hf i hi),
      fun hg i hi => (he i hi).trans (hg i hi)⟩
  have hp' : event K (Occurs c) = activity K c := cylinder K h _ _
  rw [← hp', show avoid K (rest verts T (verts c)) = event K A from rfl,
    ← independent K h (verts c) (Occurs c) A hp hA]
  unfold avoid event
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  have eq : (∀ d ∈ T, ¬ Occurs d f) ↔
      (∀ d ∈ T.erase c, ¬ Occurs d f) ∧ ¬ Occurs c f := by
    constructor
    · exact fun h => ⟨fun d hd => h d (mem_erase.mp hd).2, h c hc⟩
    · intro h d hd
      by_cases hh : d = c
      · subst d; exact h.2
      · exact h.1 d (mem_erase.mpr ⟨hh, hd⟩)
  by_cases ho : Occurs c f
  · have iff : (∀ d ∈ T.erase c, ¬ Occurs d f) ↔ A f := by
      refine ⟨fun h' d hd => h' d (subRest verts T c (cycleSpec c).nonempty hd), ?_⟩
      intro ha d hd hd'
      apply ha d _ hd'
      exact mem_filter.mpr ⟨(mem_erase.mp hd).2, by
        by_contra hh
        exact (mem_erase.mp hd).1 (cycleUnique c d f ho hd' hh).symm⟩
    simp only [eq, iff, ho, not_true_eq_false, and_false, true_and, ite_false, sub_zero]
  · simp [eq, ho]

private lemma map_has_cycle (f : Fin n → Fin n) (U : Finset (Fin n)) (hun : U.Nonempty)
    (he : ∀ i ∈ U, D.adj i (f i) = true ∧ f i ∈ U) : ∃ c : Cycle D, Occurs c f := by
  let closed (S : Finset (Fin n)) := S.Nonempty ∧ ∀ i ∈ S, f i ∈ S
  let good := U.powerset.filter closed
  have hne : good.Nonempty := ⟨U, mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _), hun, fun i hi => (he i hi).2⟩⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image good Finset.card hne
  obtain ⟨hne, hs⟩ := (mem_filter.mp hS).2
  have ss := mem_powerset.mp (mem_filter.mp hS).1
  have minimal (U : Finset (Fin n)) (hu : U ⊆ S) (hu' : closed U) : U = S :=
    eq_of_subset_of_card_le hu (hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans ss), hu'⟩))
  let s (i) := if i ∈ S then f i else i
  have hsi (i) (hi : i ∈ S) : s i = f i := ite_eq_left hi
  have pc : PathSimpleCycle D S s := by
    refine ⟨hne, ?_, fun i hi => by rw [hsi i hi]; exact (he i (ss hi)).1, ?_⟩
    · have sub : S.image s ⊆ S := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        rw [hsi _ hj]
        exact hs _ hj
      exact minimal _ sub ⟨hne.image s, fun i hi => by
        rw [← hsi i (sub hi)]; exact mem_image_of_mem _ (sub hi)⟩
    · intro i hi j hj
      let U := S.filter fun y => ∃ k : ℕ, s^[k] i = y
      have eq : U = S := by
        apply minimal _ (filter_subset _ _)
        refine ⟨⟨i, mem_filter.mpr ⟨hi, 0, rfl⟩⟩, ?_⟩
        intro y hy
        obtain ⟨hys, k, rfl⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hs _ hys, k+1,
          (Function.iterate_succ_apply' s k i).trans (hsi _ hys)⟩
      exact (mem_filter.mp (show j ∈ U by rw [eq]; exact hj)).2
  exact ⟨⟨(S, s), pc, fun i hi => ite_eq_right hi⟩, fun i hi => (hsi i hi).symm⟩

private lemma map_avoid_zero (hn : 0 < n) (K : Fin n → Fin n → ℝ)
    (he : ∀ i j, D.adj i j ≠ true → K i j = 0) :
    avoid K (univ : Finset (Cycle D)) = 0 := by
  apply sum_eq_zero
  intro f _
  split_ifs with hf
  · by_contra h
    obtain ⟨c,hc⟩ := map_has_cycle (D := D) f univ ⟨⟨0,hn⟩,mem_univ _⟩ fun i _ => by
      refine ⟨?_,mem_univ _⟩
      by_contra hh
      exact h (prod_eq_zero (mem_univ i) (he _ _ hh))
    exact hf c (mem_univ _) hc
  · rfl

/-- Closed Shearer membership, in the equivalent strict polydisc formulation.
The witness is the deletion polynomial evaluated at the shrunken point. -/
def Closed {α : Type*} (F : α → Finset (Fin n)) (S : Finset α) (p : α → ℝ) : Prop :=
  ∀ r : α → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i < p i) →
    ∃ Q, Recurrence F S r Q ∧ ∀ T ⊆ S, 0 < Q T

/-- A single finite, nonnegative deletion table at the given activities
certifies the closed region. Shrink one coordinate at a time. -/
theorem closed_of_nonnegative {α : Type*} {F : α → Finset (Fin n)} {S : Finset α}
    {p : α → ℝ} {Q : Finset α → ℝ} (hrec : Recurrence F S p Q)
    (hn : ∀ i ∈ S, (F i).Nonempty) (hnn : ∀ T ⊆ S, 0 ≤ Q T) : Closed F S p := by
  intro r hr
  let mix (U : Finset α) (i : α) := if i ∈ U then r i else p i
  have claim (U : Finset α) (hu : U ⊆ S) :
      ∃ Z, Recurrence F S (mix U) Z ∧ (∀ T ⊆ S, 0 ≤ Z T) ∧ ∀ T ⊆ U, 0 < Z T := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨Q,by simpa [mix] using hrec,hnn,?_⟩
      intro T ht
      rw [subset_empty.mp ht,hrec.base]
      exact zero_lt_one
    | @insert i U hi ih =>
      have his := hu (mem_insert_self i U)
      obtain ⟨Z,hz,nn,pos⟩ := ih ((subset_insert _ _).trans hu)
      have hp := (hr i his).1.trans_lt (hr i his).2
      let t := r i / p i
      have ht : 0 ≤ t := div_nonneg (hr i his).1 hp.le
      have ht' : 0 < 1-t := sub_pos.mpr ((div_lt_one hp).mpr (hr i his).2)
      let W (T : Finset α) := t * Z T + (1-t) * Z (T.erase i)
      refine ⟨W,⟨?_,?_⟩,?_,?_⟩
      · simp [W,hz.base]
      · intro T htS c hc
        have e := hz.step T htS c hc
        by_cases hci : c = i
        · subst c
          have er : (rest F T (F i)).erase i = rest F T (F i) :=
            erase_eq_of_notMem (fun hm => (mem_erase.mp (subRest F T i (hn i his) hm)).1 rfl)
          have prod : t * mix U i = mix (insert i U) i := by
            simp [mix,hi,t,div_mul_cancel₀ _ hp.ne']
          unfold W
          rw [erase_idem,er,← prod]
          linear_combination t * e
        · have e' := hz.step (T.erase i) ((erase_subset i T).trans htS) c
            (mem_erase.mpr ⟨hci,hc⟩)
          have eq : mix (insert i U) c = mix U c := by simp [mix,hci]
          have re : rest F (T.erase i) (F c) = (rest F T (F c)).erase i :=
            filter_erase _ _ _
          rw [re] at e'
          unfold W
          rw [eq,erase_right_comm (a := c) (b := i)]
          linear_combination t * e + (1-t) * e'
      · intro T htS
        exact add_nonneg (mul_nonneg ht (nn T htS))
          (mul_nonneg ht'.le (nn _ ((erase_subset _ _).trans htS)))
      · intro T htU
        apply add_pos_of_nonneg_of_pos (mul_nonneg ht (nn T (htU.trans hu)))
        apply mul_pos ht'
        apply pos
        intro j hj
        exact (mem_insert.mp (htU (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  obtain ⟨Z,hz,_,pos⟩ := claim S (Subset.refl _)
  refine ⟨Z,⟨hz.base,?_⟩,pos⟩
  intro T ht i hi
  simpa only [mix,ite_eq_left (ht hi)] using hz.step T ht i hi

private theorem ratio {α : Type*} {F : α → Finset (Fin n)} {S : Finset α}
    {p : α → ℝ} {Q : Finset α → ℝ} (hrec : Recurrence F S p Q)
    (hp : ∀ b ∈ S, 0 ≤ p b) (hn : ∀ b ∈ S, (F b).Nonempty)
    (hq : ∀ T ⊆ S, 0 < Q T) (A : Finset α → ℝ)
    (ha : ∀ T ⊆ S, ∀ b ∈ T, A (T.erase b) - A T ≤ p b * A (rest F T (F b))) :
    ∀ T ⊆ S, ∀ U ⊆ T, A U / Q U ≤ A T / Q T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht U hu
    by_cases he : T ⊆ U
    · rw [Subset.antisymm hu he]
    obtain ⟨b,hb,hbu⟩ := not_subset.mp he
    have sub := erase_subset b T
    have ih' := ih _ (erase_ssubset hb) (sub.trans ht)
    refine (ih' U (subset_erase.mpr ⟨hu, hbu⟩)).trans ?_
    let R := rest F T (F b)
    have sr : R ⊆ T.erase b := subRest F T b (hn b (ht hb))
    have pq := hq _ (sub.trans ht)
    have cmp := (div_le_div_iff₀ (hq R ((sr.trans sub).trans ht)) pq).mp (ih' R sr)
    apply (div_le_div_iff₀ pq (hq T ht)).mpr
    have h1 := mul_le_mul_of_nonneg_left cmp (hp b (ht hb))
    have h2 := mul_le_mul_of_nonneg_right (ha T ht b hb) pq.le
    have h3 := congrArg (fun x => A (T.erase b) * x) (hrec.step T ht b hb)
    dsimp [R] at h1 h3
    linarith only [h1,h2,h3]

private theorem monotone_delete {α : Type*} {F : α → Finset (Fin n)} {S : Finset α}
    {p : α → ℝ} {Q : Finset α → ℝ} (hrec : Recurrence F S p Q)
    (hp : ∀ b ∈ S, 0 ≤ p b) (hn : ∀ b ∈ S, (F b).Nonempty)
    (hq : ∀ T ⊂ S, 0 ≤ Q T) :
    ∀ T ⊆ S, ∀ U ⊆ T, Q T ≤ Q U := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht U hu
    by_cases he : T ⊆ U
    · rw [Subset.antisymm hu he]
    obtain ⟨b,hb,hbu⟩ := not_subset.mp he
    refine le_trans ?_ (ih _ (erase_ssubset hb) ((erase_subset b T).trans ht) U
      (subset_erase.mpr ⟨hu,hbu⟩))
    apply sub_nonneg.mp
    rw [hrec.step T ht b hb]
    exact mul_nonneg (hp b (ht hb)) (hq _ (Finset.ssubset_of_subset_of_ssubset
      (subRest F T b (hn b (ht hb))) (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hb) ht)))

private theorem batch_delete {S : Finset (Cycle D)} {p : Cycle D → ℝ}
    {Q : Finset (Cycle D) → ℝ} (hrec : Recurrence verts S p Q)
    (hp : ∀ c ∈ S, 0 ≤ p c) (hq : ∀ T ⊂ S, 0 ≤ Q T)
    (U R : Finset (Cycle D)) (T : Finset (Cycle D)) (ht : T ⊆ S)
    (hu : U ⊆ T) (hr : R ⊆ U)
    (hd : ∀ a ∈ T, a ∉ U → ∀ c ∈ R, Disjoint (verts a) (verts c)) :
    Q U - Q T ≤ (∑ c ∈ T \ U, p c) * Q R := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T ⊆ U
    · rw [Subset.antisymm he hu]; simp
    obtain ⟨b, hb, hbu⟩ := not_subset.mp he
    have sub := erase_subset b T
    have eq : T \ U = insert b (T.erase b \ U) := by
      ext c
      by_cases h : c = b <;> simp [h, hb, hbu]
    rw [eq, sum_insert (by simp), add_mul]
    have hh := ih _ (erase_ssubset hb) (sub.trans ht) (subset_erase.mpr ⟨hu,hbu⟩)
      (fun a ha => hd a (sub ha))
    have m := monotone_delete hrec hp (fun c _ => (cycleSpec c).nonempty) hq
      (rest verts T (verts b)) ((filter_subset _ _).trans ht) R
      (fun c hc => mem_filter.mpr ⟨hu (hr hc), hd b hb hbu c hc⟩)
    have h' := mul_le_mul_of_nonneg_left m (hp b (ht hb))
    linarith only [hh, h', hrec.step T ht b hb]

/-- Bag footprints may overlap arbitrarily. The proof works by deleting
one bag at a time and comparing avoidance ratios on smaller sets. -/
theorem grouped_positive {β : Type*} (F : β → Finset (Fin n)) (B : Finset β)
    (b : Cycle D → β) (S : Finset (Cycle D))
    (hB : ∀ c ∈ S, b c ∈ B) (hF : ∀ c ∈ S, verts c ⊆ F (b c))
    (hn : ∀ i ∈ B, (F i).Nonempty)
    (p : Cycle D → ℝ) (Q : Finset (Cycle D) → ℝ)
    (hrec : Recurrence verts S p Q) (hp : ∀ c ∈ S, 0 ≤ p c)
    (H : β → ℝ) (hs : Closed F B H)
    (hlt : ∀ i ∈ B, ∑ c ∈ S with b c = i, p c < H i) :
    ∀ T ⊆ S, 0 < Q T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht
    let r (i : β) := ∑ c ∈ T with b c = i, p c
    have hr (i) (_ : i ∈ B) : 0 ≤ r i := sum_nonneg fun c hc => hp c (ht (mem_filter.mp hc).1)
    have lt (i) (hi : i ∈ B) : r i < H i := by
      refine lt_of_le_of_lt ?_ (hlt i hi)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht)
        (fun c hc _ => hp c (mem_filter.mp hc).1)
    obtain ⟨Z, hz, hzpos⟩ := hs r (fun i hi => ⟨hr i hi, lt i hi⟩)
    let X (A : Finset β) := T.filter fun c => b c ∈ A
    have he : X ∅ = ∅ := by simp [X]
    have hfull : X B = T := filter_true_of_mem (fun c hc => hB c (ht hc))
    have restricted : Recurrence verts T p Q :=
      ⟨hrec.base, fun U hu => hrec.step U (hu.trans ht)⟩
    have smaller (U) (hu : U ⊂ T) := (ih U hu (hu.1.trans ht)).le
    have step (A) (hA : A ⊆ B) (i) (hi : i ∈ A) :
        Q (X (A.erase i)) - Q (X A) ≤ r i * Q (X (rest F A (F i))) := by
      let U := X (A.erase i)
      let R := X (rest F A (F i))
      have sub : U ⊆ X A := by
        intro c hc
        exact mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_erase.mp (mem_filter.mp hc).2).2⟩
      have sub' : R ⊆ U :=
        by
          intro c hc
          exact mem_filter.mpr ⟨(mem_filter.mp hc).1,
            subRest F A i (hn i (hA hi)) (mem_filter.mp hc).2⟩
      have subT : X A ⊆ T := filter_subset _ _
      have hdel := batch_delete restricted (fun c hc => hp c (ht hc)) smaller U R (X A)
        subT sub sub' (by
          intro a ha hau c hc
          have eq : b a = i := by
            by_contra heq
            exact hau (mem_filter.mpr ⟨subT ha, mem_erase.mpr ⟨heq, (mem_filter.mp ha).2⟩⟩)
          have hh : Disjoint (F i) (F (b c)) := (mem_filter.mp (mem_filter.mp hc).2).2
          rw [← eq] at hh
          exact hh.mono (hF _ (ht (subT ha))) (hF _ (ht (mem_filter.mp hc).1)))
      have eq : X A \ U = T.filter fun c => b c = i := by
        ext c
        by_cases h : b c = i <;> simp [X, U, h, hi]
      rw [eq] at hdel
      exact hdel
    have a := ratio hz hr hn hzpos (fun A => Q (X A)) step
      B (Subset.refl _) ∅ (empty_subset _)
    rw [he, hrec.base, hz.base, hfull, div_one] at a
    have aux := (le_div_iff₀ (hzpos B (Subset.refl _))).mp a
    exact (mul_pos zero_lt_one (hzpos B (Subset.refl _))).trans_le aux

/-- Activity (31) for a simple directed cycle. -/
def height (q : ℕ) (c : Cycle D) := ((q : ℝ) / ((verts c).card - 1)) ^ (verts c).card

def odds (a : ℝ) (w : Fin n → ℝ) (i : Fin n) := a * w i / (1 - w i)

def weight (a : ℝ) (w : Fin n → ℝ) (c : Cycle D) :=
  ∏ i ∈ verts c, odds a w i

private lemma cardPos (c : Cycle D) : 0 < ((verts c).card : ℝ) - 1 := by
  have : (3:ℝ) ≤ (verts c).card := by exact_mod_cast cycleLarge c
  linarith

private lemma amgm_cycle (S : Finset (Fin n)) (hs : 0 < (S.card : ℝ) - 1)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i ∈ S, w i ≤ 1) :
    ∏ i ∈ S, w i ≤ ∏ i ∈ S, (1 - w i) / ((S.card : ℝ) - 1) := by
  let m := (S.card : ℝ) - 1
  let g (i j) := if j = i then (1:ℝ) else w j ^ (1/m)
  have card (i) (hi : i ∈ S) : ((S.erase i).card : ℝ) = m := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  have col (j) (hj : j ∈ S) : ∏ i ∈ S, g i j = w j := by
    rw [← mul_prod_erase S _ hj, show g j j = 1 from ite_eq_left rfl, one_mul]
    calc
      _ = ∏ _i ∈ S.erase j, (w j ^ (1/m)) := by
        apply prod_congr rfl
        intro i hi
        exact ite_eq_right (mem_erase.mp hi).1.symm
      _ = _ := by
        rw [prod_const, ← Real.rpow_natCast, card j hj, ← Real.rpow_mul (hw j),
          one_div_mul_cancel (show m ≠ 0 from hs.ne'), Real.rpow_one]
  have row (i) (hi : i ∈ S) : ∏ j ∈ S, g i j ≤ (1 - w i) / m := by
    rw [← mul_prod_erase S _ hi, show g i i = 1 from ite_eq_left rfl, one_mul]
    have h := Real.geom_mean_le_arith_mean_weighted (S.erase i) (fun _ => 1/m) w
      (fun _ _ => div_nonneg zero_le_one hs.le)
      (by rw [sum_const, nsmul_eq_mul, card i hi, mul_one_div_cancel hs.ne'])
      (fun j _ => hw j)
    rw [← mul_sum, one_div_mul_eq_div] at h
    refine le_trans ?_ (h.trans (div_le_div_of_nonneg_right ?_ hs.le))
    · apply le_of_eq
      apply prod_congr rfl
      exact fun _ hj => ite_eq_right (mem_erase.mp hj).1
    · linarith [sum_erase_add S w hi]
  calc
    _ = ∏ j ∈ S, ∏ i ∈ S, g i j := (prod_congr rfl col).symm
    _ = ∏ i ∈ S, ∏ j ∈ S, g i j := prod_comm
    _ ≤ _ := prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => by
      unfold g; split
      · exact zero_le_one
      · exact Real.rpow_nonneg (hw j) _) row

/-- The product estimate (33) only needs a subprobability on the cycle. -/
theorem weight_le_height (c : Cycle D) (q : ℕ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i ∈ verts c, w i ≤ 1) :
    weight q w c ≤ height q c := by
  have hm' := amgm_cycle _ (cardPos c) w hw hm
  have le (i) (hi : i ∈ verts c) : w i ≤ 1 :=
    (single_le_sum (f := w) (fun j _ => hw j) hi).trans hm
  have h := mul_le_mul_of_nonneg_left hm' (pow_nonneg (Nat.cast_nonneg (α := ℝ) q)
    (verts c).card)
  rw [prod_div_distrib, prod_const] at h
  by_cases hz : ∏ i ∈ verts c, (1 - w i) = 0
  · simp only [weight, odds, prod_div_distrib, hz, div_zero]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (cardPos c).le) _
  have hp : 0 < ∏ i ∈ verts c, (1 - w i) :=
    lt_of_le_of_ne (prod_nonneg (fun i hi => sub_nonneg.mpr (le i hi))) (Ne.symm hz)
  rw [weight, height]
  simp only [odds, prod_div_distrib, prod_mul_distrib, prod_const, div_pow]
  apply (div_le_iff₀ hp).mpr
  exact h.trans_eq (by ring)

private lemma odds_nn {w : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : PathProbability w) (i) : 0 ≤ odds a w i :=
  div_nonneg (mul_nonneg ha (hw.1 i)) (sub_nonneg.mpr
    ((single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2))

/-- The core may be empty. A one-cycle bag can therefore always be used. -/
structure Sunflower (S : Finset (Cycle D)) (K : Finset (Fin n)) : Prop where
  core : ∀ c ∈ S, K ⊆ verts c
  petal : ∀ c ∈ S, (verts c \ K).Nonempty
  separate : Set.PairwiseDisjoint (↑S : Set (Cycle D)) fun c => verts c \ K

private lemma petal_bound (q : ℕ) (c : Cycle D) (K : Finset (Fin n)) (hk : K ⊆ verts c)
    (hp : (verts c \ K).Nonempty) (w : Fin n → ℝ) (hw : PathProbability w) :
    weight q w c ≤ height q c * ((∑ i ∈ verts c \ K, w i) / (1 - ∑ i ∈ K, w i)) := by
  let P := verts c \ K
  let x := ∑ i ∈ P, w i
  let X := 1 - ∑ i ∈ K, w i
  have hx : 0 ≤ x := sum_nonneg fun i _ => hw.1 i
  have hxX : x ≤ X := by
    apply le_sub_iff_add_le.mpr
    rw [show x = ∑ i ∈ verts c \ K, w i from rfl, sum_sdiff hk]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i)).trans_eq hw.2
  obtain ⟨j,hj⟩ := hp
  rcases eq_or_lt_of_le hx with hz|hx'
  · have hj' : w j = 0 := le_antisymm
      ((single_le_sum (f := w) (fun i _ => hw.1 i) hj).trans_eq hz.symm) (hw.1 j)
    have ew : weight q w c = 0 :=
      prod_eq_zero (mem_sdiff.mp hj).1 (by simp [odds, hj'])
    rw [ew]
    exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (cardPos c).le) _)
      (div_nonneg hx (hx.trans hxX))
  let t := X / x
  have ht : 1 ≤ t := (one_le_div hx').mpr hxX
  let u (i) := if i ∈ P then t * w i else w i
  have wu (i) : w i ≤ u i := by
    unfold u
    split
    · exact le_mul_of_one_le_left (hw.1 i) ht
    · exact le_rfl
  have hu (i) := (hw.1 i).trans (wu i)
  have hu1 : ∑ i ∈ verts c, u i = 1 := by
    rw [← sum_sdiff hk]
    have hP : ∑ i ∈ verts c \ K, u i = X := by
      calc
        _ = ∑ i ∈ P, t * w i := sum_congr rfl fun _ hi => ite_eq_left hi
        _ = X := by rw [← mul_sum]; exact div_mul_cancel₀ _ hx'.ne'
    have hK : ∑ i ∈ K, u i = ∑ i ∈ K, w i := sum_congr rfl fun i hi =>
      ite_eq_right (fun h => (mem_sdiff.mp h).2 hi)
    rw [hP, hK]
    exact sub_add_cancel _ _
  by_cases zero : ∃ i ∈ verts c, w i = 0
  · obtain ⟨i,hi,hz⟩ := zero
    have ew : weight q w c = 0 := prod_eq_zero hi (by simp [odds, hz])
    rw [ew]
    exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (cardPos c).le) _)
      (div_nonneg hx (hx.trans hxX))
  have pu (i) (hi : i ∈ verts c) : u i < 1 := by
    have nz : ((verts c).erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi]
      have := cycleLarge c
      omega
    obtain ⟨k,hk'⟩ := nz
    have pos : 0 < w k := lt_of_le_of_ne (hw.1 _) (fun h => zero ⟨k,(mem_erase.mp hk').2,h.symm⟩)
    have aux := single_le_sum (f := u) (fun i _ => hu i) hk'
    linarith [sum_erase_add _ u hi, wu k]
  have hu' (i) (hi : i ∈ verts c) : odds q w i ≤ odds q u i :=
    div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (hu i))
      (mul_le_mul_of_nonneg_left (wu i) (Nat.cast_nonneg _)) (sub_pos.mpr (pu i hi))
      (sub_le_sub_left (wu i) 1)
  have hj' := (mem_sdiff.mp hj).1
  have pj : t * odds q w j ≤ odds q u j := by
    rw [odds, odds, ← mul_div_assoc]
    apply div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (hu j)) _
      (sub_pos.mpr (pu j hj')) (sub_le_sub_left (wu j) 1)
    rw [show u j = t * w j from ite_eq_left hj]
    exact le_of_eq (by ring)
  have cmp : t * weight q w c ≤ weight q u c := by
    rw [weight, weight, ← mul_prod_erase (verts c) (odds q w) hj',
      ← mul_prod_erase (verts c) (odds q u) hj', ← mul_assoc]
    exact mul_le_mul pj (prod_le_prod₀ (fun i _ => odds_nn (Nat.cast_nonneg _) hw i)
      (fun i hi => hu' i (mem_erase.mp hi).2)) (prod_nonneg
      fun i _ => odds_nn (Nat.cast_nonneg _) hw i)
      ((odds_nn (Nat.cast_nonneg _) hw j).trans (hu' j hj'))
  have final := cmp.trans (weight_le_height c q u hu hu1.le)
  change weight q w c ≤ height q c * (x / X)
  rw [← mul_div_assoc, le_div_iff₀ (hx'.trans_le hxX), mul_comm]
  rw [show t = X / x from rfl, div_mul_eq_mul_div, div_le_iff₀ hx'] at final
  exact final

/-- Sunflower estimate (34), including bags with zero product or zero
remaining mass. One may take H to be the maximum of the heights. -/
theorem sunflower_bound {S : Finset (Cycle D)} {K : Finset (Fin n)} (h : Sunflower S K)
    (q : ℕ) (w : Fin n → ℝ) (hw : PathProbability w) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ c ∈ S, height q c ≤ H) : ∑ c ∈ S, weight q w c ≤ H := by
  let X := 1 - ∑ i ∈ K, w i
  have hX : 0 ≤ X := sub_nonneg.mpr
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i)).trans_eq hw.2)
  have hsum : ∑ c ∈ S, ∑ i ∈ verts c \ K, w i ≤ X := by
    rw [← sum_biUnion h.separate]
    apply le_sub_iff_add_le.mpr
    have dis : Disjoint (S.biUnion fun c => verts c \ K) K := by
      apply disjoint_left.mpr
      intro i hi hk
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hc).2 hk
    rw [← sum_union dis]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i)).trans_eq hw.2
  calc
    _ ≤ ∑ c ∈ S, H * ((∑ i ∈ verts c \ K, w i) / X) := by
      apply sum_le_sum
      intro c hc
      exact (petal_bound q c K (h.core c hc) (h.petal c hc) w hw).trans
        (mul_le_mul_of_nonneg_right (hb c hc)
          (div_nonneg (sum_nonneg fun i _ => hw.1 _) hX))
    _ ≤ H := by
      rw [← mul_sum, ← sum_div]
      apply mul_le_of_le_one_right hH
      rcases eq_or_lt_of_le hX with he|hp
      · simp [← he]
      · exact (div_le_one hp).mpr hsum

/-- Filling the diagonal by the signed remainder makes the row sums
one, without changing any of the cycle products. -/
def signedRows (D : OrientedDigraph n) (a : ℝ) (w : Fin n → ℝ) (i j : Fin n) :=
  (if D.adj i j = true then odds a w j else 0) +
    (if j = i then 1 - ∑ k ∈ D.outNbrs i, odds a w k else 0)

def gas (a : ℝ) (w : Fin n → ℝ) (T : Finset (Cycle D)) := avoid (signedRows D a w) T

private lemma gas_rec (a : ℝ) (w : Fin n → ℝ) (S : Finset (Cycle D)) :
    Recurrence verts S (weight a w) (gas a w) := by
  have h (i) : ∑ j, signedRows D a w i j = 1 := by
    simp [signedRows, sum_add_distrib, OrientedDigraph.outNbrs, sum_filter]
  have eq : (activity (signedRows D a w) : Cycle D → ℝ) = weight a w := by
    funext c
    have inj := card_image_iff.mp (congrArg Finset.card (cycleSpec c).perm)
    calc
      _ = ∏ i ∈ verts c, odds a w (succMap c i) := by
        apply prod_congr rfl
        intro i hi
        have he := (cycleSpec c).edge i hi
        have hne : succMap c i ≠ i := fun hh => by rw [hh,D.irrefl] at he; contradiction
        simp [signedRows,he,hne]
      _ = _ := by rw [← prod_image inj, (cycleSpec c).perm]; rfl
  rw [← eq]
  exact cycle_recurrence _ h S

def support (w : Fin n → ℝ) := univ.filter fun i => 0 < w i

def PairCovered (D : OrientedDigraph n) (U : Finset (Fin n)) : Prop :=
  2 ≤ U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
    ∃ c ∈ inside D U, i ∈ verts c ∧ j ∈ verts c

private def drop (S : Finset (Cycle D)) (x : Fin n) :=
  S.filter fun c => x ∉ verts c

private def merge (w : Fin n → ℝ) (x y : Fin n) (i : Fin n) :=
  if i = x then w x + w y else if i = y then 0 else w i

private lemma merge_law {w : Fin n → ℝ} (hw : PathProbability w)
    {x y : Fin n} (hxy : x ≠ y) : PathProbability (merge w x y) := by
  constructor
  · intro i
    unfold merge
    split_ifs
    · exact add_nonneg (hw.1 x) (hw.1 y)
    · exact le_rfl
    · exact hw.1 i
  · have eq (i) : merge w x y i =
        w i + (if i = x then w y else 0) - (if i = y then w y else 0) := by
      by_cases hi : i = x
      · simp [merge,hi,hxy]
      by_cases hj : i = y <;> simp [merge,hi,hj,Ne.symm hxy]
    simp_rw [eq]
    simp [sum_sub_distrib, sum_add_distrib, hw.2]

private lemma merge_support {w : Fin n → ℝ} {x y : Fin n}
    (hx : x ∈ support w) (hy : y ∈ support w) (hxy : x ≠ y) :
    support (merge w x y) ⊂ support w := by
  refine ⟨?_, fun hh => ?_⟩
  · intro i hi
    by_cases h : i = x
    · rwa [h]
    have pos := (mem_filter.mp hi).2
    by_cases h' : i = y
    · simp [merge,h',hxy.symm] at pos
    · exact mem_filter.mpr ⟨mem_univ _,by simpa [merge,h,h'] using pos⟩
  · have := (mem_filter.mp (hh hy)).2
    simp [merge,hxy.symm] at this

private lemma gas_merge_drop (w : Fin n → ℝ) (a : ℝ) (x y : Fin n) (hxy : x ≠ y)
    (S : Finset (Cycle D)) (hx : ∀ c ∈ S, x ∉ verts c) :
    gas a (merge w x y) S = gas a w (drop S y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|⟨c,hc⟩
    · subst S
      simp only [drop, filter_empty, (gas_rec a (merge w x y) (∅ : Finset (Cycle D))).base,
        (gas_rec a w (∅ : Finset (Cycle D))).base]
    have rec' := (gas_rec a (merge w x y) S).step S (Subset.refl _) c hc
    have sub := erase_subset c S
    have cut := ih _ (erase_ssubset hc) (fun d hd => hx d (sub hd))
    rw [cut] at rec'
    by_cases hy : y ∈ verts c
    · have zero : weight a (merge w x y) c = 0 :=
        prod_eq_zero hy (by simp [odds,merge,hxy.symm])
      have eq : drop (S.erase c) y = drop S y := by
        ext d
        by_cases h : d = c <;> simp [drop,h,hy]
      rw [zero, zero_mul, eq] at rec'
      exact (sub_eq_zero.mp rec').symm
    · have eq : weight a (merge w x y) c = weight a w c := by
        apply prod_congr rfl
        intro i hi
        have hx' : i ≠ x := fun hh => hx c hc (hh ▸ hi)
        have hy' : i ≠ y := fun hh => hy (hh ▸ hi)
        simp [odds,merge,hx',hy']
      have restsub := subRest verts S c (cycleSpec c).nonempty
      have ht := ih _ (Finset.ssubset_of_subset_of_ssubset restsub (erase_ssubset hc))
        (fun d hd => hx d (sub (restsub hd)))
      have del : drop (S.erase c) y = (drop S y).erase c := by
        ext d; simp [drop,and_assoc]
      have dr : drop (rest verts S (verts c)) y = rest verts (drop S y) (verts c) := by
        ext d; simp [drop,rest,and_assoc,and_left_comm,and_comm]
      rw [eq,ht,del,dr] at rec'
      have orig := (gas_rec a w (drop S y)).step _ (Subset.refl _) c
        (mem_filter.mpr ⟨hc,hy⟩)
      linarith only [rec',orig]

private def fraction (u v : ℝ) := (u / (u + v)) * ((1 - (u + v)) / (1 - u))

private lemma transfer_bound {a : ℝ} {w : Fin n → ℝ} (ha : 0 ≤ a) (hw : PathProbability w)
    {x y : Fin n} (hxy : x ≠ y) (hx : 0 < w x) (hy : 0 < w y) (hs : w x + w y < 1)
    {S : Finset (Cycle D)} (hne : ∀ T ⊂ S, 0 < gas a w T)
    (hnc : ∀ c ∈ S, x ∈ verts c → y ∉ verts c)
    (T : Finset (Cycle D)) (ht : T ⊆ S) :
    gas a w (drop T x) - gas a w T ≤
      fraction (w x) (w y) * (gas a (merge w x y) (drop T x) - gas a (merge w x y) T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : ∀ c ∈ T, x ∉ verts c
    · rw [show drop T x = T from filter_true_of_mem he]; simp
    push Not at he
    obtain ⟨c,hc,hcx⟩ := he
    have hcy := hnc c (ht hc) hcx
    have sub := erase_subset c T
    have hh := ih _ (erase_ssubset hc) (sub.trans ht)
    have del : drop (T.erase c) x = drop T x := by
      ext d; by_cases h : d = c <;> simp [drop,h,hcx]
    rw [del] at hh
    have eq : weight a w c = fraction (w x) (w y) * weight a (merge w x y) c := by
      rw [weight,weight,← mul_prod_erase (verts c) _ hcx,
        ← mul_prod_erase (verts c) (odds a (merge w x y)) hcx, ← mul_assoc]
      congr 1
      · simp only [odds, merge, ite_true, fraction]
        have h1 : 0 < 1 - w x := by linarith
        have h2 : 0 < 1 - (w x + w y) := by linarith
        have h3 := add_pos hx hy
        field_simp
      · apply prod_congr rfl
        intro i hi
        have hy' : i ≠ y := fun e => hcy (e ▸ (mem_erase.mp hi).2)
        simp [odds,merge,(mem_erase.mp hi).1,hy']
    let R := rest verts T (verts c)
    have rsub : R ⊆ T := filter_subset _ _
    have abs : ∀ d ∈ R, x ∉ verts d := fun d hd hd' =>
      disjoint_left.mp (mem_filter.mp hd).2 hcx hd'
    have nonneg (d : Cycle D) : 0 ≤ weight a w d :=
      prod_nonneg fun i _ => odds_nn ha hw i
    have cmp : gas a w R ≤ gas a (merge w x y) R := by
      rw [gas_merge_drop w a x y hxy R abs]
      exact monotone_delete (gas_rec a w S) (fun d _ => nonneg d)
        (fun d _ => (cycleSpec d).nonempty) (fun U hu => (hne U hu).le)
        R (rsub.trans ht) _ (filter_subset _ _)
    have left := (gas_rec a w T).step T (Subset.refl _) c hc
    have right := (gas_rec a (merge w x y) T).step T (Subset.refl _) c hc
    have aux := mul_le_mul_of_nonneg_left cmp (nonneg c)
    rw [← left, eq, mul_assoc, ← right] at aux
    linarith only [aux,hh]

private lemma fraction_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v < 1) :
    fraction u v < u / (u + v) :=
  mul_lt_of_lt_one_right (by positivity)
    ((div_lt_one (by linarith : 0 < 1 - u)).mpr (by linarith))

private lemma minimal_set {a : ℝ} {w : Fin n → ℝ} (hw : PathProbability w)
    (h : ∃ S : Finset (Cycle D), gas a w S ≤ 0) :
    ∃ S : Finset (Cycle D), S.Nonempty ∧ S ⊆ inside D (support w) ∧
      gas a w S ≤ 0 ∧ ∀ T ⊂ S, 0 < gas a w T := by
  obtain ⟨U,hu⟩ := h
  let bad := univ.filter fun S : Finset (Cycle D) => gas a w S ≤ 0
  obtain ⟨S,hs,hmin⟩ := exists_min_image bad Finset.card
    ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hle := (mem_filter.mp hs).2
  have sm (T) (ht : T ⊂ S) : 0 < gas a w T := by
    by_contra! he
    exact (not_lt.mpr (hmin T (mem_filter.mpr ⟨mem_univ _,he⟩))) (card_lt_card ht)
  refine ⟨S, ?_, ?_, hle, sm⟩
  · by_contra! he
    rw [he,(gas_rec a w S).base] at hle
    norm_num at hle
  · intro c hc
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    by_contra! hni
    have zero : weight a w c = 0 := prod_eq_zero hi (by simp [odds,le_antisymm hni (hw.1 i)])
    have eq := (gas_rec a w S).step S (Subset.refl _) c hc
    rw [zero,zero_mul] at eq
    linarith [sm _ (erase_ssubset hc)]

/-- The two-coordinate transfer works even at a first failure of positivity.
Only the nonnegativity on strictly smaller supports is needed. -/
theorem pair_covered_of_first_failure {a : ℝ} {w : Fin n → ℝ} (ha : 0 ≤ a)
    (hw : PathProbability w) (h : ∃ S : Finset (Cycle D), gas a w S ≤ 0)
    (hmin : ∀ u, PathProbability u → support u ⊂ support w →
      ∀ T : Finset (Cycle D), 0 ≤ gas a u T) : PairCovered D (support w) := by
  obtain ⟨S,⟨c,hc⟩,hs,hbad,sm⟩ := minimal_set hw h
  have sub (d) (hd : d ∈ S) : verts d ⊆ support w := (mem_filter.mp (hs hd)).2
  have card := (cycleLarge c).trans (card_le_card (sub c hc))
  have covered (x) (hx : x ∈ support w) (hx' : ∃ d ∈ S, x ∈ verts d)
      (y) (hy : y ∈ support w) (hxy : x ≠ y) : ∃ d ∈ S, x ∈ verts d ∧ y ∈ verts d := by
    by_contra! hnc
    have px := (mem_filter.mp hx).2
    have py := (mem_filter.mp hy).2
    have lt : w x + w y < 1 := by
      have no : ¬ support w ⊆ ({x,y} : Finset (Fin n)) := by
        intro h'
        have q' := card_le_card h'
        simp [hxy] at q'
        omega
      obtain ⟨z,hz,hne⟩ := not_subset.mp no
      have ub := sum_le_sum_of_subset_of_nonneg (subset_univ ({z,x,y} : Finset (Fin n)))
        (f := w) (fun i _ _ => hw.1 i)
      rw [sum_insert hne, sum_insert (by simp [hxy]),sum_singleton,hw.2] at ub
      linarith [(mem_filter.mp hz).2]
    let R := drop (drop S x) y
    have hr : 0 < gas a w R := by
      obtain ⟨d,hd,hxd⟩ := hx'
      refine sm _ ⟨(filter_subset _ _).trans (filter_subset _ _), ?_⟩
      exact fun h' => (mem_filter.mp (mem_filter.mp (h' hd)).1).2 hxd
    have est {i j} (hi : i ∈ support w) (hj : j ∈ support w) (hne : i ≠ j)
        (hlt : w i + w j < 1) (hc' : ∀ d ∈ S, i ∈ verts d → j ∉ verts d)
        (T) (ht : T ⊆ S) :
        gas a w (drop T i) - gas a w T ≤ fraction (w i) (w j) * gas a w (drop (drop T i) j) := by
      have pi' := (mem_filter.mp hi).2
      have pj' := (mem_filter.mp hj).2
      have htr := transfer_bound ha hw hne pi' pj' hlt sm hc' T ht
      rw [gas_merge_drop w a i j hne (drop T i) (fun _ hh => (mem_filter.mp hh).2)] at htr
      have hfrac : 0 ≤ fraction (w i) (w j) := by
        unfold fraction
        have : 0 < 1 - w i := by linarith
        exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hlt.le) this.le)
      exact htr.trans (mul_le_mul_of_nonneg_left (sub_le_self _
        (hmin _ (merge_law hw hne) (merge_support hi hj hne) T)) hfrac)
    have one := est hx hy hxy lt hnc S (Subset.refl _)
    have two := est hy hx hxy.symm (by linarith) (fun d hd hdy hdx => hnc d hd hdx hdy)
      (drop S x) (filter_subset _ _)
    have idrop : drop R x = R := filter_true_of_mem
      fun _ hd => (mem_filter.mp (mem_filter.mp hd).1).2
    change gas a w R - gas a w (drop S x) ≤ fraction (w y) (w x) * gas a w (drop R x) at two
    rw [idrop] at two
    have hsum : fraction (w x) (w y) + fraction (w y) (w x) < 1 := by
      have t := add_lt_add (fraction_lt px py lt) (fraction_lt py px (by linarith))
      rwa [add_comm (w y) (w x), ← add_div, div_self (add_pos px py).ne'] at t
    exact (not_le_of_gt (mul_lt_of_lt_one_left hr hsum)) (by
      change gas a w (drop S x) - gas a w S ≤ fraction (w x) (w y) * gas a w R at one
      linarith only [one,two,hbad])
  refine ⟨by omega, ?_⟩
  obtain ⟨r,hr⟩ := (cycleSpec c).nonempty
  intro x hx y hy hxy
  have hit : ∃ d ∈ S, x ∈ verts d := by
    by_cases h : r = x
    · exact ⟨c,hc,h ▸ hr⟩
    obtain ⟨d, hd, _, hdx⟩ := covered r (sub c hc hr) ⟨c,hc,hr⟩ x hx h
    exact ⟨d,hd,hdx⟩
  obtain ⟨d,hd,hdx,hdy⟩ := covered x hx hit y hy hxy
  exact ⟨d,hs hd,hdx,hdy⟩

private lemma all_positive (D : OrientedDigraph n) {a : ℝ} (ha : 0 ≤ a)
    (test : ∀ U, PairCovered D U → ∀ w, PathProbability w →
      ∀ S ⊆ inside D U, 0 < gas a w S) :
    ∀ w, PathProbability w → ∀ T : Finset (Cycle D), 0 < gas a w T := by
  have main (U : Finset (Fin n)) : ∀ w, PathProbability w → support w = U →
      ∀ T : Finset (Cycle D), 0 < gas a w T := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro w hw eq T
      by_contra! bad
      have hm (u) (hu : PathProbability u) (hh : support u ⊂ support w) (V : Finset (Cycle D)) :=
        (ih _ (eq ▸ hh) u hu rfl V).le
      have pc := pair_covered_of_first_failure ha hw ⟨T,bad⟩ hm
      obtain ⟨S,_,hs,hb,_⟩ := minimal_set hw ⟨T,bad⟩
      exact (test _ pc w hw S hs).not_ge hb
  exact fun w hw => main _ w hw rfl

private lemma dominates (K : Fin n → Fin n → ℝ) (hk : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, ∑ j, K i j = 1) {w : Fin n → ℝ} (hw : PathProbability w)
    {a : ℝ} (ha : 0 ≤ a) (dom : ∀ c : Cycle D, activity K c ≤ weight a w c)
    (pos : ∀ T : Finset (Cycle D), 0 < gas a w T) :
    0 < avoid K (univ : Finset (Cycle D)) := by
  have step (T : Finset (Cycle D)) (_ : T ⊆ univ) (c) (hc : c ∈ T) :
      avoid K (T.erase c) - avoid K T ≤ weight a w c * avoid K (rest verts T (verts c)) := by
    rw [(cycle_recurrence K hr T).step T (Subset.refl _) c hc]
    apply mul_le_mul_of_nonneg_right (dom c)
    apply sum_nonneg
    intro f _
    split
    · exact prod_nonneg fun _ _ => hk _ _
    · exact le_rfl
  have h := gas_rec a w (univ : Finset (Cycle D))
  have cmp := ratio h (fun c _ => prod_nonneg fun i _ => odds_nn ha hw i)
    (fun c _ => (cycleSpec c).nonempty) (fun T _ => pos T) (avoid K) step
    univ (Subset.refl _) ∅ (empty_subset _)
  rw [h.base,(cycle_recurrence K hr (univ : Finset (Cycle D))).base,div_one] at cmp
  exact (mul_pos zero_lt_one (pos univ)).trans_le ((le_div_iff₀ (pos univ)).mp cmp)

private lemma activity_eq {K : Fin n → Fin n → ℝ} {u v : Fin n → ℝ} (c : Cycle D)
    (he : ∀ i ∈ verts c, K i (succMap c i) = u (succMap c i) / v i) :
    activity K c = ∏ i ∈ verts c, u i / v i := by
  have inj := card_image_iff.mp (congrArg Finset.card (cycleSpec c).perm)
  rw [activity,prod_congr rfl he,prod_div_distrib, prod_div_distrib,
    ← prod_image inj, (cycleSpec c).perm]

/-- The random mapping chooses a successor proportionally to its mass.
A strict game failure forces a zero or negative cycle polynomial below q. -/
theorem weighted_of_gas (hn : 0 < n) (_hq : 2 ≤ q)
    (test : ∀ a : ℝ, 0 ≤ a → a < q → ∀ U, PairCovered D U → ∀ w, PathProbability w →
      ∀ S ⊆ inside D U, 0 < gas a w S) : WeightedBinaryCH q D := by
  apply (pathGameValue_le_one_iff hn).mp
  by_contra! hv
  obtain ⟨w,hw,hscore⟩ := (binaryGame_attains q D hn).1
  let m (i) := ∑ j ∈ D.outNbrs i, w j
  have hi (i) : 1 < w i + (q : ℝ) * m i := hv.trans_le (hscore i)
  have le (i) : w i ≤ 1 :=
    (single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2
  have mp (i) : 0 < m i := by
    by_contra! h
    linarith [hi i,le i,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) h]
  have lt (i) : w i < 1 := by
    have hh : D.outNbrs i ⊆ univ.erase i := by
      apply subset_erase.mpr
      exact ⟨subset_univ _,by simp [OrientedDigraph.outNbrs,D.irrefl]⟩
    have ub := sum_le_sum_of_subset_of_nonneg hh (f := w) (fun j _ _ => hw.1 j)
    have hsum := sum_erase_add univ w (mem_univ i)
    rw [hw.2] at hsum
    linarith [show 0 < ∑ j ∈ univ.erase i, w j from (mp i).trans_le ub]
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun i => (1 - w i)/m i)
    ⟨⟨0,hn⟩,mem_univ _⟩
  let a := (1-w r) / m r
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (le _)) (mp _).le
  have hq' : a < q := (div_lt_iff₀ (mp r)).mpr (by linarith [hi r])
  let K (i j) := if D.adj i j = true then w j / m i else 0
  have hk (i j) : 0 ≤ K i j := by
    unfold K; split
    · exact div_nonneg (hw.1 _) (mp _).le
    · exact le_rfl
  have row (i) : ∑ j, K i j = 1 := by
    unfold K
    rw [← sum_filter, ← sum_div]
    exact div_self (mp i).ne'
  have dom (c : Cycle D) : activity K c ≤ weight a w c := by
    rw [activity_eq (u := w) (v := m) c (fun i hi' => ite_eq_left ((cycleSpec c).edge i hi'))]
    apply prod_le_prod₀ (fun i _ => div_nonneg (hw.1 i) (mp i).le)
    intro i _
    have aux : (1-w i) / m i ≤ a := hr i (mem_univ _)
    rw [odds,div_le_div_iff₀ (mp i) (sub_pos.mpr (lt i))]
    have aux' := (div_le_iff₀ (mp i)).mp aux
    exact (mul_le_mul_of_nonneg_left aux' (hw.1 i)).trans_eq (by ring)
  have pos := dominates K hk row hw ha dom (all_positive D ha (test a ha hq') w hw)
  exact pos.ne' (map_avoid_zero hn K fun i j h => ite_eq_right h)

private lemma weight_shrink (c : Cycle D) (w : Fin n → ℝ) (hw : PathProbability w)
    {a : ℝ} (ha : 0 ≤ a) (hlt : a < q) :
    weight a w c ≤ (a / q) * weight q w c := by
  have hq := ha.trans_lt hlt
  have eq (i) : odds a w i = a / q * odds q w i := by
    rw [odds,odds,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hq.ne']
  rw [weight,weight]
  simp_rw [eq]
  rw [prod_mul_distrib,prod_const]
  have t : 0 ≤ a / q := div_nonneg ha hq.le
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one t ((div_le_one hq).mpr hlt.le)
    (card_pos.mpr (cycleSpec c).nonempty).ne') (prod_nonneg fun i _ =>
      odds_nn (Nat.cast_nonneg _) hw i)

/-- The bag graph uses the unions of the petals and cores as footprints. -/
structure BagTest (q : ℕ) (S : Finset (Cycle D)) where
  bags : Finset (Cycle D)
  label : Cycle D → Cycle D
  core : Cycle D → Finset (Fin n)
  footprint : Cycle D → Finset (Fin n)
  maps : ∀ c ∈ S, label c ∈ bags
  covers : ∀ c ∈ S, verts c ⊆ footprint (label c)
  nonempty : ∀ i ∈ bags, (footprint i).Nonempty
  flower : ∀ i ∈ bags, Sunflower (S.filter fun c => label c = i) (core i)
  maximum : ∀ i ∈ bags, ∀ c ∈ S, label c = i → height q c ≤ height q i
  shearer : Closed footprint bags (height q)

private lemma bag_positive {S : Finset (Cycle D)} (h : BagTest q S) (w : Fin n → ℝ)
    (hw : PathProbability w) {a : ℝ} (ha : 0 ≤ a) (hlt : a < q) :
    ∀ T ⊆ S, 0 < gas a w T := by
  refine grouped_positive h.footprint h.bags h.label S h.maps h.covers h.nonempty
    _ _ (gas_rec a w S) (fun c _ => prod_nonneg fun i _ => odds_nn ha hw i)
    _ h.shearer ?_
  intro i hi
  have hq := ha.trans_lt hlt
  have H : 0 < height q i := pow_pos (div_pos hq (cardPos i)) _
  have ub := sunflower_bound (h.flower i hi) q w hw (height q i) H.le
    (fun c hc => h.maximum i hi c (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  refine lt_of_le_of_lt (sum_le_sum (fun c _ => weight_shrink c w hw ha hlt)) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ub (div_nonneg ha hq.le)).trans_lt
    (mul_lt_of_lt_one_left H ((div_lt_one hq).mpr hlt))

private def single_bags {S : Finset (Cycle D)} (h : Closed verts S (height q)) : BagTest q S where
  bags := S
  label := id
  core := fun _ => ∅
  footprint := verts
  maps := fun _ hc => hc
  covers := fun _ _ => Subset.refl _
  nonempty := fun i _ => (cycleSpec i).nonempty
  flower := by
    intro i _
    refine ⟨fun _ _ => empty_subset _,?_,?_⟩
    · intro c _
      simpa using (cycleSpec c).nonempty
    · intro c hc d hd hne
      exact (hne ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm)).elim
  maximum := by intro i _ c _ h'; change c = i at h'; rw [h']
  shearer := h

/-- The sunflower criterion can be checked separately on pair-covered supports. -/
theorem sunflower_weighted (hn : 0 < n) (hq : 2 ≤ q)
    (test : ∀ U, PairCovered D U → Nonempty (BagTest q (inside D U))) :
    WeightedBinaryCH q D := by
  apply weighted_of_gas hn hq
  intro a ha hlt U hu w hw
  exact bag_positive (test U hu).some w hw ha hlt

theorem cycle_conflict_weighted (hn : 0 < n) (hq : 2 ≤ q)
    (test : ∀ U, PairCovered D U → Closed verts (inside D U) (height q)) :
    WeightedBinaryCH q D := by
  exact sunflower_weighted hn hq fun U hu => ⟨single_bags (test U hu)⟩

theorem sunflower_full_weighted (hn : 0 < n) (hq : 2 ≤ q)
    (h : BagTest q (univ : Finset (Cycle D))) : WeightedBinaryCH q D := by
  apply weighted_of_gas hn hq
  exact fun _ ha hlt _ _ w hw S _ => bag_positive h w hw ha hlt S (subset_univ _)

theorem cycle_conflict_full_weighted (hn : 0 < n) (hq : 2 ≤ q)
    (h : Closed verts (univ : Finset (Cycle D)) (height q)) : WeightedBinaryCH q D :=
  sunflower_full_weighted hn hq (single_bags h)

/-- Finite-table version of the closed Shearer certificate (31). -/
theorem cycle_conflict_of_table (hn : 0 < n) (hq : 2 ≤ q)
    (Q : Finset (Cycle D) → ℝ) (hrec : Recurrence verts univ (height q) Q)
    (hnn : ∀ T, 0 ≤ Q T) : WeightedBinaryCH q D :=
  cycle_conflict_full_weighted hn hq (closed_of_nonnegative hrec
    (fun i _ => (cycleSpec i).nonempty) (fun T _ => hnn T))

/-! ### Maximizing supports in the Collatz–Wielandt formulation

The lower characterization ranges over all nonzero nonnegative vectors
(we normalize them to mass one). No irreducibility assumption is needed. -/

open Matrix

def transfer (D : OrientedDigraph n) (a : ℝ) (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if D.adj i j = true then odds a w j else 0

def SubEigen (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v, PathProbability v ∧ ∀ i, v i ≤ (M *ᵥ v) i

/-- Here a is q divided by the positive maximal radius. Equivalently,
a is the first scale at which some law has a nonnegative subeigenvector
of eigenvalue one. -/
structure Maximizing (D : OrientedDigraph n) (a : ℝ) (w : Fin n → ℝ) : Prop where
  pos : 0 < a
  law : PathProbability w
  attained : SubEigen (transfer D a w)
  optimal : ∀ u, PathProbability u → ∀ b : ℝ, 0 < b → b < a → ¬ SubEigen (transfer D b u)

private lemma alternative (M : Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (h : ¬ SubEigen Mᵀ) : ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (M *ᵥ v) i < v i := by
  by_contra hn
  have no (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) : ∃ i, ((1 - M) *ᵥ v) i ≤ 0 := by
    by_contra! hh
    simp only [sub_mulVec,one_mulVec,Pi.sub_apply,sub_pos] at hh
    exact hn ⟨v,fun i => lt_of_le_of_lt (sum_nonneg (s := univ) (fun j _ => mul_nonneg (hm i j) (hv j)))
      (hh i), hh⟩
  obtain ⟨p,hp,he,hd⟩ := datgConeDual (1-M) no
  apply h
  refine ⟨p,⟨hp,he⟩,fun i => ?_⟩
  specialize hd i
  rwa [← mulVec_transpose,transpose_sub,transpose_one,sub_mulVec,one_mulVec,
    Pi.sub_apply,sub_nonpos] at hd

private lemma subcritical (M : Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (h : ¬ SubEigen M) : ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (M *ᵥ v) i < v i := by
  obtain ⟨z,hz,hz'⟩ := alternative Mᵀ (fun i j => hm j i) (by rwa [transpose_transpose])
  apply alternative M hm
  rintro ⟨u,hu,hs⟩
  obtain ⟨j,hj,pj⟩ := (sum_pos_iff_of_nonneg (fun i _ => hu.1 i)).mp
    (show 0 < ∑ i, u i by rw [hu.2]; norm_num)
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun i => u i / z i) ⟨j,hj⟩
  have pr := (div_pos pj (hz j)).trans_le (hr j hj)
  have ub : (Mᵀ *ᵥ u) r ≤ u r / z r * (Mᵀ *ᵥ z) r := by
    simp only [mulVec,dotProduct,mul_sum]
    apply sum_le_sum
    intro i hi
    have le := (div_le_iff₀ (hz i)).mp (hr i hi)
    exact (mul_le_mul_of_nonneg_left le (hm i r)).trans_eq (by rw [transpose_apply]; ring)
  have hh := (hs r).trans_lt (ub.trans_lt (mul_lt_mul_of_pos_left (hz' r) pr))
  rw [div_mul_cancel₀ _ (hz r).ne'] at hh
  exact lt_irrefl _ hh

private lemma gas_eq_avoid {a : ℝ} {w : Fin n → ℝ} {K : Fin n → Fin n → ℝ}
    (hr : ∀ i, ∑ j, K i j = 1)
    (he : ∀ c : Cycle D, activity K c = weight a w c) (S : Finset (Cycle D)) :
    gas a w S = avoid K S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨c,hc⟩
    · rw [h,(gas_rec a w S).base,(cycle_recurrence K hr S).base]
    have h := (gas_rec a w S).step S (Subset.refl _) c hc
    rw [ih _ (erase_ssubset hc), ih _ (Finset.ssubset_of_subset_of_ssubset
      (subRest verts S c (cycleSpec c).nonempty) (erase_ssubset hc)),← he] at h
    linarith only [h,(cycle_recurrence K hr S).step S (Subset.refl _) c hc]

private lemma transfer_nn {w : Fin n → ℝ} (hw : PathProbability w) {a : ℝ}
    (ha : 0 ≤ a) (i j : Fin n) : 0 ≤ transfer D a w i j := by
  simp only [transfer,of_apply]
  split
  · exact odds_nn ha hw _
  · exact le_rfl

private lemma gas_nonneg {a : ℝ} {w : Fin n → ℝ} (ha : 0 ≤ a)
    (hw : PathProbability w) (h : ¬ SubEigen (transfer D a w)) (S : Finset (Cycle D)) :
    0 ≤ gas a w S := by
  let M := transfer D a w
  have hm (i j) : 0 ≤ M i j := transfer_nn hw ha _ _
  obtain ⟨v,hv,hv'⟩ := subcritical M hm h
  let K (i j) := M i j * v j / v i + if j = i then 1 - (M *ᵥ v) i / v i else 0
  have row (i) : ∑ j, K i j = 1 := by
    simp [K,sum_add_distrib,← sum_div,mulVec,dotProduct]
  have nn (i j) : 0 ≤ K i j := by
    apply add_nonneg (div_nonneg (mul_nonneg (hm i j) (hv j).le) (hv i).le)
    split
    · exact sub_nonneg.mpr ((div_le_one (hv i)).mpr (hv' i).le)
    · exact le_rfl
  have eq (c : Cycle D) : activity K c = weight a w c := by
    rw [activity_eq (u := fun j => odds a w j * v j) (v := v) c ?_]
    · exact prod_congr rfl fun i _ => mul_div_cancel_right₀ _ (hv i).ne'
    · intro i hi
      have he := (cycleSpec c).edge i hi
      have hne : succMap c i ≠ i := fun hh => by rw [hh,D.irrefl] at he; contradiction
      simp [M,K,transfer,he,hne]
  rw [gas_eq_avoid row eq S]
  apply sum_nonneg
  intro f _
  split
  · exact prod_nonneg fun _ _ => nn _ _
  · exact le_rfl

private lemma gas_nonpos {a : ℝ} {w : Fin n → ℝ} (ha : 0 ≤ a)
    (hw : PathProbability w) (h : SubEigen (transfer D a w)) :
    ∃ S : Finset (Cycle D), gas a w S ≤ 0 := by
  obtain ⟨v,hv,he⟩ := h
  let M := transfer D a w
  let m (i) := (M *ᵥ v) i
  let K (i j) := if 0 < v i then M i j * v j / m i else if i = j then 1 else 0
  have mp (i) (hi : 0 < v i) : 0 < m i := hi.trans_le (he i)
  have nn (i j) : 0 ≤ K i j := by
    unfold K
    split_ifs with hi
    · exact div_nonneg (mul_nonneg (transfer_nn (D := D) hw ha i j) (hv.1 j)) (mp i hi).le
    · exact zero_le_one
    · exact le_rfl
  have row (i) : ∑ j, K i j = 1 := by
    by_cases hi : 0 < v i
    · simp only [K,ite_eq_left hi,← sum_div]
      exact div_self (mp i hi).ne'
    · simp [K,hi]
  have zero : avoid K (univ : Finset (Cycle D)) = 0 := by
    apply sum_eq_zero
    intro f _
    split_ifs with hf
    · by_contra nz
      have kn (i) : K i (f i) ≠ 0 := fun eq => nz (prod_eq_zero (mem_univ i) eq)
      obtain ⟨i,hi,hpi⟩ := (sum_pos_iff_of_nonneg (fun j _ => hv.1 j)).mp
        (show 0 < ∑ j, v j by rw [hv.2]; norm_num)
      obtain ⟨c,hc⟩ := map_has_cycle (D := D) f (support v)
        ⟨i,mem_filter.mpr ⟨hi,hpi⟩⟩ fun j hj => by
          have pv := (mem_filter.mp hj).2
          have kne := kn j
          constructor
          · by_contra ne
            simp [K,pv,M,transfer,ne] at kne
          · refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hv.1 _) ?_⟩
            intro eq
            simp [K,pv,← eq] at kne
      exact hf c (mem_univ _) hc
    · rfl
  have dom (c : Cycle D) : activity K c ≤ weight a w c := by
    by_cases all : ∀ i ∈ verts c, 0 < v i
    · rw [activity_eq (u := fun j => odds a w j * v j) (v := m) c ?_]
      · apply prod_le_prod₀ (fun i hi => div_nonneg
          (mul_nonneg (odds_nn ha hw _) (hv.1 _)) (mp i (all i hi)).le)
        intro i hi
        exact (div_le_iff₀ (mp i (all i hi))).mpr
          (mul_le_mul_of_nonneg_left (he i) (odds_nn ha hw _))
      · intro i hi
        simp [K,M,transfer,all i hi,(cycleSpec c).edge i hi]
    · push Not at all
      obtain ⟨i,hi,hn⟩ := all
      have he' := (cycleSpec c).edge i hi
      have hne : i ≠ succMap c i := fun hh => by rw [← hh,D.irrefl] at he'; contradiction
      have zk : K i (succMap c i) = 0 := by simp [K,not_lt.mpr hn,hne]
      rw [activity,prod_eq_zero hi zk]
      exact prod_nonneg fun _ _ => odds_nn ha hw _
  by_contra! pos
  exact (dominates K nn row hw ha dom pos).ne' zero

/-- Every maximizing law of positive radius has pair-covered support.
Acyclic graphs have no positive maximizing radius. -/
theorem maximizing_support {a : ℝ} {w : Fin n → ℝ} (h : Maximizing D a w) :
    PairCovered D (support w) := by
  apply pair_covered_of_first_failure h.pos.le h.law (gas_nonpos h.pos.le h.law h.attained)
  intro u hu _ S
  have cont : Continuous (fun b : ℝ => gas b u S) := by
    unfold gas avoid event signedRows odds
    apply continuous_finsetSum
    intro f _
    by_cases hf : ∀ c ∈ S, ¬ Occurs c f
    · simp only [ite_eq_left hf]
      apply continuous_finsetProd
      intro i _
      split_ifs <;> fun_prop
    · simp only [ite_eq_right hf]
      exact continuous_const
  have sub : Set.Ioo 0 a ⊆ {b : ℝ | 0 ≤ gas b u S} := fun b hb =>
    gas_nonneg hb.1.le hu (h.optimal u hu b hb.1 hb.2) S
  have hc := closure_minimal sub (isClosed_le continuous_const cont)
  rw [closure_Ioo h.pos.ne] at hc
  exact hc (Set.right_mem_Icc.mpr h.pos.le)

/-- A pair-covered Shearer test excludes a subeigenvalue greater than one
for every price. -/
theorem spectral_bound (test : ∀ U, PairCovered D U → Nonempty (BagTest q (inside D U)))
    {a : ℝ} (ha : 0 ≤ a) (hlt : a < q) (w : Fin n → ℝ) (hw : PathProbability w) :
    ¬ SubEigen (transfer D a w) := by
  intro h
  obtain ⟨T,ht⟩ := gas_nonpos ha hw h
  exact (all_positive D ha (fun U hu u h' => bag_positive (test U hu).some u h' ha hlt)
    w hw T).not_ge ht

/-- Collatz–Wielandt lower test for the matrix with entries
A(i,j) times q w(j)/(1-w(j)). -/
def Rate (q : ℕ) (D : OrientedDigraph n) (w : Fin n → ℝ) (r : ℝ) : Prop :=
  ∃ v, PathProbability v ∧ ∀ i, r * v i ≤ (transfer D q w *ᵥ v) i

private lemma rate_iff {r : ℝ} (hr : 0 < r) (w : Fin n → ℝ) :
    Rate q D w r ↔ SubEigen (transfer D ((q : ℝ)/r) w) := by
  have eq (v : Fin n → ℝ) (i : Fin n) :
      (transfer D ((q : ℝ)/r) w *ᵥ v) i = (transfer D q w *ᵥ v) i / r := by
    rw [mulVec,dotProduct,mulVec,dotProduct,sum_div]
    apply sum_congr rfl
    intro j _
    simp only [transfer,Matrix.of_apply,odds]
    split <;> ring
  unfold Rate SubEigen
  simp_rw [eq, le_div_iff₀ hr, mul_comm r]

private lemma cycle_rate (hq : 2 ≤ q) (c : Cycle D) :
    ∃ u r, PathProbability u ∧ 0 < r ∧ Rate q D u r := by
  let U := verts c
  let m := (U.card : ℝ)
  have hm : 0 < m - 1 := cardPos c
  have mp : 0 < m := by linarith
  let u := uniformPathCycle U
  have hu : PathProbability u := by
    constructor
    · intro i
      simp only [u,uniformPathCycle]
      split <;> positivity
    · have eq : univ.filter (fun i => i ∈ U) = U := by ext; simp
      unfold u uniformPathCycle
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ mp.ne']
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨u, (q : ℝ) / (m - 1), hu, div_pos hqp hm, u, hu, ?_⟩
  intro i
  have nn (j : Fin n) (_ : j ∈ univ) : 0 ≤ transfer D q u i j * u j :=
    mul_nonneg (transfer_nn hu hqp.le i j) (hu.1 j)
  by_cases hi : i ∈ U
  · have hj : succMap c i ∈ U := stable c hi
    refine le_trans ?_ (single_le_sum nn (mem_univ (succMap c i)))
    have e : transfer D q u i (succMap c i) = q / (m - 1) := by
      simp only [transfer,of_apply,ite_eq_left ((cycleSpec c).edge i hi),
        odds,u,uniformPathCycle,ite_eq_left hj]
      change (q : ℝ) * (1/m) / (1-1/m) = q / (m-1)
      rw [show 1-1/m = (m-1)/m by field_simp,← mul_div_assoc,mul_one]
      field_simp
    rw [e]
    simp [u,uniformPathCycle,hi,hj]
  · have ez : u i = 0 := ite_eq_right hi
    rw [ez,mul_zero]
    exact sum_nonneg nn

/-- Every maximizing support for the positive spectral relaxation on a
cyclic graph is pair-covered. Rates are specified variationally, so this
statement does not require choosing eigenvectors on irreducible blocks. -/
theorem pair_covered_maximizing_support (hq : 2 ≤ q) (cyclic : Nonempty (Cycle D))
    {w : Fin n → ℝ} {R : ℝ} (hw : PathProbability w) (attains : Rate q D w R)
    (maximal : ∀ u r, PathProbability u → Rate q D u r → r ≤ R) :
    PairCovered D (support w) := by
  obtain ⟨u,r,hu,hr,h⟩ := cycle_rate hq cyclic.some
  have hR := hr.trans_le (maximal u r hu h)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine maximizing_support (a := (q : ℝ)/R)
    ⟨div_pos hq' hR, hw, (rate_iff hR w).mp attains, ?_⟩
  intro v hv b hb hlt hsub
  have rate : Rate q D v ((q : ℝ)/b) := by
    rw [rate_iff (div_pos hq' hb),div_div_cancel₀ hq'.ne']
    exact hsub
  have hi := (div_le_iff₀ hb).mp (maximal _ _ hv rate)
  exact (not_lt.mpr hi) (by rw [mul_comm]; exact (lt_div_iff₀ hR).mp hlt)

/-! ### Acyclic conditioning

Bits on ordered pairs outside the graph are ignored. Consequently the same
Bernoulli product space works for every induced subgraph. -/

def acyclic (D : OrientedDigraph n) (U : Finset (Fin n))
    (f : Fin n × Fin n → Bool) : Prop :=
  ∀ c ∈ inside D U, ¬ ∀ i ∈ verts c, f (i, succMap c i) = true

def bits (t : ℝ) (_ : Fin n × Fin n) (b : Bool) := if b then t else 1 - t

def acyclicProb (D : OrientedDigraph n) (U : Finset (Fin n)) (t : ℝ) :=
  event (bits t) (acyclic D U)

def arcs (D : OrientedDigraph n) (U : Finset (Fin n)) :=
  (U ×ˢ U).filter fun e => D.adj e.1 e.2 = true

def acyclicPolynomial (D : OrientedDigraph n) (U : Finset (Fin n)) (z : ℝ) :=
  ∑ f : Fin n × Fin n → Bool,
    if (∀ e ∉ arcs D U, f e = false) ∧ acyclic D U f then
      ∏ e, (if f e then z else 1) else 0

def exits (D : OrientedDigraph n) (i : Fin n) := ({i} : Finset _) ×ˢ D.outNbrs i

def sinkEvent (D : OrientedDigraph n) (i : Fin n) (f : Fin n × Fin n → Bool) :=
  ∀ e ∈ exits D i, f e = false

def sinkWeight (D : OrientedDigraph n) (t : ℝ) (i : Fin n) :=
  (1-t) ^ D.outDeg i * acyclicProb D (univ.erase i) t

private lemma bits_sum (t : ℝ) (e : Fin n × Fin n) : ∑ b, bits t e b = 1 := by
  simp [bits]

private lemma acyclic_dep (D : OrientedDigraph n) (U : Finset (Fin n))
    (f g : Fin n × Fin n → Bool) (h : ∀ e ∈ arcs D U, f e = g e) :
    acyclic D U f ↔ acyclic D U g := by
  have eq (c) (hc : c ∈ inside D U) (i) (hi : i ∈ verts c) :
      f (i,succMap c i) = g (i,succMap c i) := by
    have s := (mem_filter.mp hc).2
    exact h _ (mem_filter.mpr ⟨mem_product.mpr ⟨s hi,s (stable c hi)⟩,(cycleSpec c).edge i hi⟩)
  exact ⟨fun hf c hc hg => hf c hc fun i hi => (eq c hc i hi).trans (hg i hi),
    fun hg c hc hf => hg c hc fun i hi => (eq c hc i hi).symm.trans (hf i hi)⟩

theorem acyclic_polynomial_eval (D : OrientedDigraph n) (U : Finset (Fin n))
    {t : ℝ} (ht : t < 1) :
    acyclicProb D U t = (1-t) ^ (arcs D U).card * acyclicPolynomial D U (t/(1-t)) := by
  let S := (arcs D U)ᶜ
  let P := fun f : Fin n × Fin n → Bool => ∀ e ∈ S, f e = false
  have hP (f g) (h : ∀ e ∈ S, f e = g e) : P f ↔ P g :=
    ⟨fun hf e he => (h e he).symm.trans (hf e he),fun hg e he => (h e he).trans (hg e he)⟩
  have h := independent (bits t) (bits_sum t) S P (acyclic D U) hP (by
    intro f g he
    exact acyclic_dep _ _ _ _ fun e hh => he e (by simpa [S] using hh))
  have hprob : event (bits t) P = (1-t) ^ S.card := by
    unfold P
    rw [cylinder (bits t) (bits_sum t) S (fun _ => false)]
    simp [bits]
  rw [hprob] at h
  have pos := sub_pos.mpr ht
  apply mul_left_cancel₀ (pow_pos pos S.card).ne'
  unfold acyclicProb
  rw [← h,← mul_assoc,← pow_add, show S.card + (arcs D U).card =
    (univ : Finset (Fin n × Fin n)).card by
      rw [card_univ]; exact card_compl_add_card _]
  unfold event acyclicPolynomial
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  have ep : P f ↔ ∀ e ∉ arcs D U, f e = false := by simp [P,S]
  simp only [ep]
  split_ifs
  · rw [← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro e _
    cases f e
    · simp [bits]
    · simp only [bits,ite_true]
      exact (mul_div_cancel₀ _ pos.ne').symm
  · exact (mul_zero _).symm

theorem acyclic_prob_pos (D : OrientedDigraph n) (U : Finset (Fin n))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : 0 < acyclicProb D U t := by
  have pos := sub_pos.mpr ht'
  apply sum_pos'
  · intro f _
    split
    · apply prod_nonneg
      intro e _
      unfold bits; split
      · exact ht
      · exact pos.le
    · exact le_rfl
  · have h : acyclic D U (fun _ => false) := by
      intro c _ hc
      obtain ⟨i,hi⟩ := (cycleSpec c).nonempty
      exact Bool.false_ne_true (hc i hi)
    refine ⟨fun _ => false,mem_univ _,?_⟩
    rw [ite_eq_left h]
    exact prod_pos fun _ _ => pos

/-- Formula (35). Removing a sink releases its incoming bits. -/
theorem sink_joint (D : OrientedDigraph n) (i : Fin n) (t : ℝ) :
    event (bits t) (fun f => sinkEvent D i f ∧ acyclic D univ f) = sinkWeight D t i := by
  have eq : (fun f => sinkEvent D i f ∧ acyclic D univ f) =
      (fun f => sinkEvent D i f ∧ acyclic D (univ.erase i) f) := by
    funext f
    apply propext
    constructor
    · exact fun ⟨h,h'⟩ => ⟨h,fun c _ => h' c (mem_filter.mpr ⟨mem_univ _,subset_univ _⟩)⟩
    · rintro ⟨h,h'⟩
      refine ⟨h,?_⟩
      intro c _ hc
      by_cases hi : i ∈ verts c
      · have he : (i,succMap c i) ∈ exits D i :=
          mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr
            ⟨mem_univ _,(cycleSpec c).edge _ hi⟩⟩
        exact Bool.false_ne_true ((h _ he).symm.trans (hc _ hi))
      exact h' c (mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨subset_univ _,hi⟩⟩) hc
  have hp (f g) (h : ∀ e ∈ exits D i, f e = g e) : sinkEvent D i f ↔ sinkEvent D i g :=
    ⟨fun hf e he => (h e he).symm.trans (hf e he),fun hg e he => (h e he).trans (hg e he)⟩
  have hr (f g) (h : ∀ e ∉ exits D i, f e = g e) :
      acyclic D (univ.erase i) f ↔ acyclic D (univ.erase i) g := by
    apply acyclic_dep
    intro e he
    apply h
    exact fun hh => (mem_erase.mp (mem_product.mp (mem_filter.mp he).1).1).1
      (mem_singleton.mp (mem_product.mp hh).1)
  have hprob : event (bits t) (sinkEvent D i) = (1-t) ^ D.outDeg i := by
    unfold sinkEvent
    rw [cylinder (bits t) (bits_sum t) (exits D i) (fun _ => false)]
    simp [bits,exits,OrientedDigraph.outDeg]
  rw [eq,independent (bits t) (bits_sum t) (exits D i) _ _ hp hr,hprob]
  rfl

theorem sink_conditional (D : OrientedDigraph n) (i : Fin n) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    0 < acyclicProb D univ t ∧
    event (bits t) (fun f => sinkEvent D i f ∧ acyclic D univ f) / acyclicProb D univ t =
      sinkWeight D t i / acyclicProb D univ t :=
  ⟨acyclic_prob_pos D _ ht.le ht', by rw [sink_joint]⟩

private lemma arc_card (D : OrientedDigraph n) (i : Fin n) :
    (arcs D univ).card = (arcs D (univ.erase i)).card + D.outDeg i + D.inDeg i := by
  let A := arcs D (univ.erase i)
  let B := D.inNbrs i ×ˢ ({i} : Finset (Fin n))
  have eq : arcs D univ = A ∪ exits D i ∪ B := by
    ext ⟨x,y⟩
    by_cases hx : x = i <;> by_cases hy : y = i <;>
      simp [A,B,exits,arcs,OrientedDigraph.inNbrs,OrientedDigraph.outNbrs,hx,hy,D.irrefl]
    grind
  have ab : Disjoint A (exits D i) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h h'
    exact (mem_erase.mp (mem_product.mp (mem_filter.mp h).1).1).1
      (mem_singleton.mp (mem_product.mp h').1)
  have ac : Disjoint (A ∪ exits D i) B := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h h'
    have hy : y = i := mem_singleton.mp (mem_product.mp h').2
    rcases mem_union.mp h with h|h
    · exact (mem_erase.mp (mem_product.mp (mem_filter.mp h).1).2).1 hy
    · have he : D.adj i y = true := (mem_filter.mp (mem_product.mp h).2).2
      rw [hy,D.irrefl] at he
      contradiction
  rw [eq,card_union_of_disjoint ac,card_union_of_disjoint ab]
  simp [A,B,exits,OrientedDigraph.inDeg,OrientedDigraph.outDeg]

theorem sink_polynomial (D : OrientedDigraph n) (i : Fin n) {t : ℝ} (ht : t < 1) :
    sinkWeight D t i = (1-t) ^ (arcs D univ).card * (1 + t/(1-t)) ^ D.inDeg i *
      acyclicPolynomial D (univ.erase i) (t/(1-t)) := by
  have eq : (1-t) * (1 + t/(1-t)) = 1 := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (sub_pos.mpr ht).ne']; ring
  rw [sinkWeight,acyclic_polynomial_eval D _ ht,arc_card,pow_add,pow_add,
    mul_assoc _ ((1-t) ^ D.inDeg i),← mul_pow,eq,one_pow]
  ring

/-- The marked adjugate argument of module 64, for the strict part of (36). -/
private theorem sinkMarked (D : OrientedDigraph n) (hq : 2 ≤ q) (v : Fin n) :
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

private lemma sinkEqualizer (hq : 2 ≤ q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, binaryRowScore q D w i = 1) (v : Fin n) : 0 < w v := by
  by_contra! hn
  have hz := le_antisymm hn (hw v)
  obtain ⟨p,hp,hz'⟩ := sinkMarked (binaryReverse D) hq v
  have hb := binary_score_pairing D q p w
  change (∑ i, p i * binaryRowScore q D w i) = _ at hb
  simp only [he, mul_one] at hb
  apply hp.ne
  refine hb.trans (sum_eq_zero ?_)
  intro i _
  by_cases h : i = v
  · simp [h,hz]
  · exact mul_eq_zero_of_left (hz' i h) _

private lemma full_dual (hn : 0 < n) (hq : 2 ≤ q) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (b : ℝ) (hb : ∀ i, binaryColumnLoad q D s i ≤ b) :
    pathGameValue q D hn ≤ b / ∑ i, s i ∧
    ((∃ i, binaryColumnLoad q D s i < b) → pathGameValue q D hn < b / ∑ i, s i) := by
  let v := pathGameValue q D hn
  obtain ⟨w,hw,ho⟩ := (binaryGame_attains q D hn).1
  have hp : 0 < ∑ i, s i := sum_pos (fun i _ => hs i) ⟨⟨0,hn⟩,mem_univ _⟩
  have pair := binary_score_pairing D q s w
  change ∑ i, s i * binaryRowScore q D w i = ∑ j, binaryColumnLoad q D s j * w j at pair
  have lower : (∑ i, s i) * v ≤ ∑ i, s i * binaryRowScore q D w i := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ho i) (hs i).le
  have upper : ∑ j, binaryColumnLoad q D s j * w j ≤ b := by
    calc
      _ ≤ ∑ j, b * w j := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hw.1 i)
      _ = b := by rw [← mul_sum,hw.2,mul_one]
  have le := lower.trans (pair.le.trans upper)
  refine ⟨(le_div_iff₀ hp).mpr (by rwa [mul_comm]),?_⟩
  rintro ⟨j,hj⟩
  apply (lt_div_iff₀ hp).mpr
  rw [mul_comm]
  by_contra! bad
  have eq : ∀ i, binaryRowScore q D w i = v := by
    intro i
    apply le_antisymm _ (ho i)
    by_contra! gt
    have aux := sum_lt_sum (s := univ) (fun k _ => mul_le_mul_of_nonneg_left (ho k) (hs k).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left gt (hs i)⟩
    rw [← sum_mul,pair] at aux
    exact (bad.trans_lt aux).not_ge upper
  have vp : 0 < v := binaryGame_pos q D hn
  have pos : 0 < w j / v := by
    refine sinkEqualizer (D := D) hq (fun i => w i / v)
      (fun i => div_nonneg (hw.1 _) vp.le) ?_ j
    intro i
    have row := eq i
    unfold binaryRowScore at row ⊢
    rw [← sum_div,← mul_div_assoc,← add_div,row,div_self vp.ne']
  have pj : 0 < w j := (div_pos_iff_of_pos_right vp).mp pos
  have aux := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hb i) (hw.1 i))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_right hj pj⟩
  rw [← mul_sum,hw.2,mul_one] at aux
  exact aux.not_ge (bad.trans (lower.trans pair.le))

/-- The maximum unnormalized column charge in (36). -/
def maxSinkLoad (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) (t : ℝ) :=
  univ.sup' ⟨⟨0,hn⟩,mem_univ _⟩ (binaryColumnLoad q D (sinkWeight D t))

/-- The sink-distribution dual (36), with strictness if a column is slack. -/
theorem sink_distribution_dual (D : OrientedDigraph n) (hn : 0 < n) (hq : 2 ≤ q)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    pathGameValue q D hn ≤ maxSinkLoad q D hn t / ∑ i, sinkWeight D t i ∧
    ((∃ j, binaryColumnLoad q D (sinkWeight D t) j < maxSinkLoad q D hn t) →
      pathGameValue q D hn < maxSinkLoad q D hn t / ∑ i, sinkWeight D t i) := by
  exact full_dual hn hq _ (fun _ => mul_pos (pow_pos (sub_pos.mpr ht') _)
    (acyclic_prob_pos _ _ ht.le ht')) _ (fun i => le_sup' _ (mem_univ i))

theorem sink_weighted (hn : 0 < n) (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : ∀ j, binaryColumnLoad q D (sinkWeight D t) j ≤ ∑ i, sinkWeight D t i) :
    WeightedBinaryCH q D := by
  have hs (i) : 0 < sinkWeight D t i := mul_pos (pow_pos (sub_pos.mpr ht') _)
    (acyclic_prob_pos _ _ ht.le ht')
  have hp : 0 < ∑ i, sinkWeight D t i := sum_pos (fun _ _ => hs _) ⟨⟨0,hn⟩,mem_univ _⟩
  apply (pathGameValue_le_one_iff hn).mp
  simpa [div_self hp.ne'] using (full_dual hn hq _ hs _ h).1

end

end DATG.Capstone.Shearer

namespace DATG.Capstone.RankMargin

noncomputable section

open Matrix

variable {n q r : ℕ} {D : OrientedDigraph n}
  {B L R P Q : Matrix (Fin n) (Fin n) ℝ} {γ s : ℝ}

/-- Squared Euclidean length in complex coordinates. -/
def energy {m : ℕ} (x : Fin m → ℂ) : ℝ := ∑ i, ‖x i‖^2

def length₂ (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- For the transpose problem use the conjugate direction. -/
def action (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, (B j i : ℂ) * x j

/-- Courant–Fischer form of a certified lower bound on the directional
eigenvalue λ_(n-r). Every (r+1)-plane has a unit-direction witness. -/
def Directional (B : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (γ : ℝ) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
    ∀ F : (Fin (r+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ), Function.Injective F →
      ∃ v, v ≠ 0 ∧ γ * energy (F v) ≤
        ∑ i, (ζ * star (F v i) * action B (F v) i).re

/-- A low singular plane and its complementary retained singular directions.
The low plane and retained space overlap at the cutoff value. -/
structure SingularCut (B : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  low : ∃ F : (Fin (r+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ), Function.Injective F ∧
    ∀ v, energy (action B (F v)) ≤ s^2 * energy (F v)
  symmetric : Pᵀ = P
  intertwine : Bᵀ * P = Q * Bᵀ
  retained : ∀ x, P *ᵥ x = x → s * length₂ x ≤ length₂ (Bᵀ *ᵥ x)

private lemma energy_pos {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma directional_cs {x y : Fin n → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hg : 0 < γ)
    (h : γ * energy x ≤ ∑ i, (ζ * star (x i) * y i).re) :
    γ^2 * energy x ≤ energy y := by
  have e (i : Fin n) : 2 * γ * (ζ * star (x i) * y i).re ≤
      γ^2 * ‖x i‖^2 + ‖y i‖^2 := by
    have h₁ := Complex.re_le_norm (ζ * star (x i) * y i)
    rw [norm_mul, norm_mul, hζ, one_mul, norm_star] at h₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ hg.le, sq_nonneg (γ * ‖x i‖ - ‖y i‖)]
  have a := sum_le_sum (s := univ) fun i _ => e i
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum] at a
  unfold energy at *
  nlinarith [mul_le_mul_of_nonneg_left h hg.le]

/-- The rank margin (30), valid for every positive directional floor. -/
theorem singular_floor (hg : 0 < γ) (hd : Directional B r γ)
    (hc : SingularCut B r P Q s) : γ ≤ s := by
  obtain ⟨ζ,hζ,h⟩ := hd
  obtain ⟨F,hF,hv⟩ := hc.low
  obtain ⟨v,hn,he⟩ := h F hF
  have e : γ^2 ≤ s^2 := le_of_mul_le_mul_right ((directional_cs hζ hg he).trans (hv v))
    (energy_pos (fun eq => hn (hF (eq.trans (map_zero F).symm))))
  nlinarith [hc.nonneg]

/-- The residual after transforming both the matrix and the ones vector. -/
def residual (B R : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  Rᵀ *ᵥ 1 - Bᵀ *ᵥ z

private lemma repair {e : Fin n → ℝ} (hb : IsUnit Bᵀ) (hg : 0 < γ) (hd : Directional B r γ)
    (hc : SingularCut B r P Q s) (he : Q *ᵥ e = e) :
    ∃ u, Bᵀ *ᵥ u = e ∧ ∀ a, -(length₂ e / γ * length₂ (P *ᵥ a)) ≤ u ⬝ᵥ a := by
  obtain ⟨u,hu⟩ := mulVec_surjective_iff_isUnit.mpr hb e
  have hp : P *ᵥ u = u := by
    apply mulVec_injective_iff_isUnit.mpr hb
    rw [mulVec_mulVec,hc.intertwine,← mulVec_mulVec,hu,he]
  have hlen : length₂ u ≤ length₂ e / γ := by
    apply (le_div_iff₀' hg).mpr
    have hh := hc.retained u hp
    rw [hu] at hh
    exact (mul_le_mul_of_nonneg_right (singular_floor hg hd hc) (Real.sqrt_nonneg _)).trans hh
  refine ⟨u,hu,fun a => ?_⟩
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => -u i) (P *ᵥ a)
  simp only [neg_sq,neg_mul,sum_neg_distrib] at cs
  change -(u ⬝ᵥ (P *ᵥ a)) ≤ length₂ u * length₂ (P *ᵥ a) at cs
  have eq : u ⬝ᵥ (P *ᵥ a) = u ⬝ᵥ a := by
    rw [← dotProduct_transpose_mulVec, hc.symmetric, hp, dotProduct_comm]
  rw [eq] at cs
  linarith [cs.trans (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))]

private lemma from_packing (hn : 0 < n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hm : 1 ≤ ∑ i, p i) (he : (SinkhornGame.score q D)ᵀ *ᵥ p = 1) :
    WeightedBinaryCH q D := by
  apply (pathGameValue_le_one_iff hn).mp
  have hcol (j : Fin n) : ∑ i, p i * SinkhornGame.score q D i j ≤ 1 := by
    rw [mulVec_transpose] at he
    exact (congrFun he j).le
  have h := (SinkhornGame.reciprocal_bounds hn p 1 hp (fun _ => zero_lt_one)
    hcol (fun j => by
      simp [SinkhornGame.score, Matrix.one_apply, sum_add_distrib, ← Finset.mul_sum,
        D.adjMat_row_sum]
      positivity)).1
  simpa using (le_div_iff₀ (binaryGame_pos q D hn)).mp (hm.trans h)

/-- Preconditioned rank-margin packing (31). The retained projections
are expressed by their action on the residual and the marked vectors. -/
theorem preconditioned_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (hl : IsUnit L) (hr₀ : IsUnit R) (hf : B = L * SinkhornGame.score q D * R)
    (hg : 0 < γ) (hd : Directional B r γ) (hc : SingularCut B r P Q s)
    (z : Fin n → ℝ) (he : Q *ᵥ residual B R z = residual B R z)
    (hcoord : ∀ j, length₂ (residual B R z) / γ * length₂ (P *ᵥ (L *ᵥ Pi.single j 1)) ≤
      (Lᵀ *ᵥ z) j)
    (htotal : 1 + length₂ (residual B R z) / γ * length₂ (P *ᵥ (L *ᵥ 1)) ≤
      ∑ i, (Lᵀ *ᵥ z) i) : WeightedBinaryCH q D := by
  have hm : IsUnit (SinkhornGame.score q D) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact det_one_add_m_adjMat_ne_zero hq D
  have hb : IsUnit Bᵀ := by
    rw [Matrix.isUnit_transpose,hf]
    exact (hl.mul hm).mul hr₀
  have hr : IsUnit Rᵀ := by rwa [Matrix.isUnit_transpose]
  obtain ⟨u,hu,hdot⟩ := repair hb hg hd hc he
  have pair (a : Fin n → ℝ) :
      -(length₂ (residual B R z) / γ * length₂ (P *ᵥ (L *ᵥ a))) ≤ a ⬝ᵥ (Lᵀ *ᵥ u) := by
    rw [dotProduct_transpose_mulVec]
    exact hdot _
  apply from_packing hn (p := Lᵀ *ᵥ (z + u))
  · intro i
    have h := pair (Pi.single i 1)
    rw [single_dotProduct,one_mul] at h
    rw [mulVec_add, Pi.add_apply]
    linarith [hcoord i]
  · have h := pair 1
    simp only [dotProduct,Pi.one_apply,one_mul] at h
    rw [mulVec_add]
    simp only [Pi.add_apply,sum_add_distrib]
    linarith
  · apply mulVec_injective_iff_isUnit.mpr hr
    rw [mulVec_mulVec,mulVec_mulVec, Matrix.mul_assoc,← transpose_mul,← transpose_mul,
      hf.symm,mulVec_add,hu,residual,add_sub_cancel]

end

end DATG.Capstone.RankMargin

namespace DATG.Capstone.ForwardCompression

noncomputable section

open scoped Classical

variable {n q g k : ℕ} {D : OrientedDigraph n} {t : Fin n} {B : Finset (Fin n)}

/-- Every nonempty induced restriction has a sink. -/
def HasSinks (D : OrientedDigraph n) (B : Finset (Fin n)) : Prop :=
  ∀ S ⊆ B, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, D.adj i j ≠ true

def Contains (D : OrientedDigraph n) (B : Finset (Fin n)) (t : Fin n) (g : ℕ) : Prop :=
  ∀ i, 0 < i → i < g → ∀ x, D.hasWalk i t x → x ∈ B

/-- Safe for i steps, including the starting point, inside the reachable part. -/
def safe (D : OrientedDigraph n) (B : Finset (Fin n)) (t : Fin n) (i : ℕ) :=
  univ.filter fun x => (∃ l, D.hasWalk l t x) ∧
    ∀ j, j < i → ∀ y, D.hasWalk j x y → y ∈ B

private lemma nested {i j : ℕ} (h : i ≤ j) : safe D B t j ⊆ safe D B t i := by
  intro x hx
  obtain ⟨hu,hr,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu,hr,fun l hl => he l (hl.trans_le h)⟩

private lemma inside {i : ℕ} (hi : 0 < i) : safe D B t i ⊆ B := by
  intro x hx
  exact (mem_filter.mp hx).2.2 0 hi x rfl

private lemma step {i : ℕ} {x y : Fin n} (hx : x ∈ safe D B t (i+1))
    (h : D.adj x y = true) : y ∈ safe D B t i := by
  obtain ⟨_,⟨l,hl⟩,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,⟨l+1,binaryWalkAppend hl
    (show D.hasWalk 1 x y from ⟨_,h,rfl⟩)⟩,fun j hj z hz =>
    he (j+1) (by omega) z ⟨y,h,hz⟩⟩

/-- Acyclicity lets us choose disjoint open rows. The root occupies the
last level and the other rows come from sinks of nested safe sets. -/
theorem disjoint_rows (hg : 0 < g) (ht : t ∉ B) (hs : ∀ x, (∃ l, D.hasWalk l t x) → (D.outNbrs x).Nonempty)
    (hb : Contains D B t g) (ha : HasSinks D B) :
    ∃ R : Finset (Fin n), t ∈ R ∧ R.card = g ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (D.outNbrs x) (D.outNbrs y) := by
  cases g with
  | zero => omega
  | succ g =>
    have top : D.outNbrs t ⊆ safe D B t g := by
      intro x hx
      have e := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,⟨1,x,e,rfl⟩,fun j hj y hy =>
        hb (j+1) (by omega) (by omega) y ⟨x,e,hy⟩⟩
    have each (i : Fin g) : ∃ x ∈ safe D B t (i.val+1),
        ∀ y ∈ safe D B t (i.val+1), D.adj x y ≠ true :=
      ha _ (inside (by omega)) ((hs t ⟨0,rfl⟩).mono (top.trans (nested (by omega))))
    choose x hx he using each
    have low (i : Fin g) : D.outNbrs (x i) ⊆ safe D B t i.val :=
      fun _ e => step (hx i) (mem_filter.mp e).2
    have miss (i : Fin g) : Disjoint (D.outNbrs (x i)) (safe D B t (i.val+1)) :=
      disjoint_left.mpr fun y a b => he i y b (mem_filter.mp a).2
    have inj : Function.Injective x := by
      intro i j e
      have aux (a b : Fin g) (hlt : a < b) (eq : x a = x b) : False := by
        have ha' : x a ∈ safe D B t (b.val+1) := eq.symm ▸ hx b
        obtain ⟨u,hu⟩ := hs (x a) (mem_filter.mp ha').2.1
        have hy := (mem_filter.mp hu).2
        exact he a _ (nested (by omega) (step ha' hy)) hy
      rcases lt_trichotomy i j with h|h|h
      · exact (aux _ _ h e).elim
      · exact h
      · exact (aux _ _ h e.symm).elim
    have hn : t ∉ univ.image x := by
      intro a
      obtain ⟨i,_,hi⟩ := mem_image.mp a
      exact ht (hi ▸ inside (by omega) (hx i))
    refine ⟨insert t (univ.image x), mem_insert_self _ _, ?_, ?_⟩
    · rw [card_insert_of_notMem hn, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    have topDis (i : Fin g) : Disjoint (D.outNbrs (x i)) (D.outNbrs t) :=
      (miss i).mono_right (top.trans (nested (by omega)))
    intro a ha' b hb' hne
    simp only [mem_insert,mem_image,mem_univ,true_and] at ha' hb'
    rcases ha' with rfl|⟨i,rfl⟩ <;> rcases hb' with rfl|⟨j,rfl⟩
    · contradiction
    · exact (topDis j).symm
    · exact topDis i
    · rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; contradiction) with e|e
      · exact (miss i).mono_right ((low j).trans (nested (by omega)))
      · exact ((miss j).mono_right ((low i).trans (nested (by omega)))).symm

theorem row_bound (hn : 0 < n) {R : Finset (Fin n)} (hr : R.Nonempty)
    (hd : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (D.outNbrs x) (D.outNbrs y)) :
    pathGameValue q D hn ≤ (q + 1 : ℝ) / R.card ∧
      ∀ d : ℕ, (∀ i, d ≤ D.outDeg i) → R.card*d ≤ n := by
  classical
  have hdis : (↑R : Set (Fin n)).PairwiseDisjoint D.outNbrs := fun _ a _ b e => hd _ a _ b e
  constructor
  · obtain ⟨w,hw,he⟩ := (binaryGame_attains q D hn).1
    have hm (S : Finset (Fin n)) : ∑ i ∈ S, w i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i)).trans_eq hw.2
    apply (le_div_iff₀' (by exact_mod_cast card_pos.mpr hr : 0 < (R.card : ℝ))).mpr
    have h := sum_le_sum (s := R) fun i _ => he i
    simp only [sum_const,nsmul_eq_mul,binaryRowScore,sum_add_distrib,← Finset.mul_sum,
      ← sum_biUnion hdis] at h
    linarith [hm R,mul_le_mul_of_nonneg_left (hm (R.biUnion D.outNbrs)) (Nat.cast_nonneg q : 0 ≤ (q : ℝ))]
  · intro d hd'
    have h := sum_le_sum (s := R) fun i _ => hd' i
    simp only [sum_const,smul_eq_mul,OrientedDigraph.outDeg,← card_biUnion hdis] at h
    exact h.trans (by simpa using card_le_univ (R.biUnion D.outNbrs))

/-- Both bounds in (21) hold for any floor on the first positive exit time. -/
theorem forward_game (hn : 0 < n) (hg : 0 < g) (ht : t ∉ B)
    (hs : ∀ x, (∃ l, D.hasWalk l t x) → (D.outNbrs x).Nonempty)
    (hb : Contains D B t g) (ha : HasSinks D B) :
    pathGameValue q D hn ≤ (q + 1 : ℝ) / g ∧
      ∀ d : ℕ, (∀ i, d ≤ D.outDeg i) → g*d ≤ n := by
  obtain ⟨R,hR,he,hd⟩ := disjoint_rows hg ht hs hb ha
  exact he ▸ row_bound (q := q) hn ⟨t,hR⟩ hd

theorem forward_weightedCH (ht : t ∉ B) (hb : Contains D B t (q+1)) (ha : HasSinks D B) :
    WeightedBinaryCH q D := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) t.isLt
  by_cases hs : ∀ x, (∃ l, D.hasWalk l t x) → (D.outNbrs x).Nonempty
  · apply (pathGameValue_le_one_iff hn).mp
    apply (forward_game (q := q) hn (by omega) ht hs hb ha).1.trans
    push_cast
    exact div_le_one_of_le₀ le_rfl (by positivity)
  · push Not at hs
    obtain ⟨x,_,hx⟩ := hs
    exact weightedBinaryCH_of_sink hx

/-- The real vectors suffice for the diagonal metric test. The condition
is the exclusion of the pole from the quadratic quotient on the ball. -/
def MetricExclusion (q : ℕ) (D : OrientedDigraph n) (B : Finset (Fin n))
    (d : Fin n → ℝ) : Prop :=
  (∀ i ∈ B, 0 < d i) ∧ ∀ v : Fin n → ℝ, (∀ i, i ∉ B → v i = 0) → v ≠ 0 →
    ∑ i, d i * v i * binaryRowScore q D v i ≠ 0

theorem metric_sinks (hq : 2 ≤ q) {d : Fin n → ℝ} (h : MetricExclusion q D B d) :
    HasSinks D B := by
  intro S hs hn
  obtain ⟨i,hi,hmax⟩ := exists_max_image S d hn
  refine ⟨i,hi,fun j hj e => ?_⟩
  have ne : i ≠ j := by rintro rfl; simp [D.irrefl] at e
  have hdi := h.1 i (hs hi)
  have hdj := h.1 j (hs hj)
  let f := fun u : ℝ => d i * u * (u-q) + d j
  have h0 : 0 ≤ f 0 := by simpa [f] using hdj.le
  have h1 : f 1 ≤ 0 := by
    unfold f
    nlinarith [hmax j hj, show (2 : ℝ) ≤ q by exact_mod_cast hq]
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn f _ from (by unfold f; fun_prop)) ⟨h1,h0⟩
  let v : Fin n → ℝ := fun x => if i=x then u else if j=x then -1 else 0
  have vi : v i = u := by simp [v]
  have vj : v j = -1 := by simp [v, ne]
  have vz (x) (hx : x ∉ B) : v x = 0 := by
    simp [v,show i ≠ x from fun a => hx (a ▸ hs hi),show j ≠ x from fun a => hx (a ▸ hs hj)]
  apply h.2 v vz (by intro hv; simp [hv] at vj)
  have row (x) : ∑ y ∈ D.outNbrs x, v y =
      (if D.adj x i then u else 0) + (if D.adj x j then -1 else 0) := by
    have eq (y) : v y = (if i=y then u else 0) + (if j=y then -1 else 0) := by
      unfold v
      by_cases a : i = y
      · subst y
        simp [ne.symm]
      · simp [a]
    simp [eq,sum_add_distrib,OrientedDigraph.outNbrs]
  rw [← sum_subset (subset_univ ({i,j} : Finset (Fin n))) (by
    intro x _ hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    simp [v,Ne.symm hx.1,Ne.symm hx.2])]
  rw [sum_pair ne,vi,vj,binaryRowScore,binaryRowScore,vi,vj,row,row,D.irrefl,D.irrefl,e,
    D.antisymm i j e]
  simp
  unfold f at hu
  linarith

theorem metric_weightedCH (hq : 2 ≤ q) (ht : t ∉ B) (hb : Contains D B t (q+1))
    {d : Fin n → ℝ} (h : MetricExclusion q D B d) : WeightedBinaryCH q D :=
  forward_weightedCH ht hb (metric_sinks hq h)

/-! ### Directional exclusion on a forward ball

We use the half-plane description (3) in Courant–Fischer form. A shortest
cycle contains an induced path on twice the desired rank. Completing a
square on the odd coordinates of that path avoids diagonalizing the cycle.
-/

private lemma induced_path (hf : ¬ D.hasDirectedCycleLe q) (h : ¬ HasSinks D B) :
    ∃ p : ℕ → Fin n, (∀ i, p i ∈ B) ∧
      (∀ i ≤ q, ∀ j ≤ q, p i = p j → i = j) ∧
      ∀ i < q, ∀ j < q, D.adj (p i) (p j) = true ↔ i+1 = j := by
  let good := fun S : Finset (Fin n) => S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, D.adj x y = true
  unfold HasSinks at h
  push Not at h
  obtain ⟨T,ht,hn,he⟩ := h
  obtain ⟨S,hs,hmin⟩ := exists_min_image (B.powerset.filter good) Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,hn,he⟩⟩
  obtain ⟨hb,⟨⟨x,hx⟩,hnext⟩⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hb
  let x₀ : S := ⟨x,hx⟩
  have unique (f : S → S) (e : ∀ a : S, D.adj a (f a) = true) : Function.Injective f := by
    let A := univ.image fun a : S => (f a).val
    have a : A ⊆ S := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact (f z).property
    have ha : good A := by
      refine ⟨⟨_,mem_image.mpr ⟨x₀,mem_univ _,rfl⟩⟩,?_⟩
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact ⟨_,mem_image.mpr ⟨f z,mem_univ _,rfl⟩,e _⟩
    have eq := eq_of_subset_of_card_le a (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr (a.trans sub),ha⟩))
    apply Finite.injective_iff_surjective.mpr
    intro y
    have hy : y.val ∈ A := eq.symm ▸ y.property
    obtain ⟨z,_,hz⟩ := mem_image.mp hy
    exact ⟨z,Subtype.ext hz⟩
  have a (u : S) : ∃ v : S, D.adj u v = true := by
    obtain ⟨v,hv,e⟩ := hnext _ u.property
    exact ⟨⟨v,hv⟩,e⟩
  choose f ef using a
  have only (u v : S) (e : D.adj u v = true) : f u = v := by
    obtain ⟨z,rfl⟩ := Finite.injective_iff_surjective.mp (unique f ef) v
    by_cases h : z = u
    · rw [h]
    let g := fun a : S => if a = u then f z else f a
    have eg (a : S) : D.adj a (g a) = true := by
      unfold g
      split
      · subst a
        exact e
      · exact ef _
    exact (h (unique g eg (by simp [g]))).elim
  let p := fun i : ℕ => f^[i] x₀
  have walk (i j : ℕ) : D.hasWalk j (p i) (p (i+j)) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [show i+(j+1) = i+1+j by omega]
      refine ⟨p (i+1),?_,ih (i+1)⟩
      simp only [p,Function.iterate_succ_apply']
      exact ef _
  have neq (i j : ℕ) (hij : i < j) (hj : j ≤ q) : (p i).val ≠ (p j).val := by
    intro e
    have hw := walk i (j-i)
    rw [Nat.add_sub_of_le hij.le,e] at hw
    exact hf ⟨_,by omega,by omega,_,hw⟩
  have inj (i) (hi : i ≤ q) (j) (hj : j ≤ q) (e : (p i).val = (p j).val) : i = j := by
    rcases lt_trichotomy i j with l|l|l
    · exact (neq i j l hj e).elim
    · exact l
    · exact (neq j i l hi e.symm).elim
  refine ⟨fun i => p i,fun i => sub (p i).property,inj,?_⟩
  intro i hi j hj
  have eq : p (i+1) = f (p i) := Function.iterate_succ_apply' _ _ _
  constructor
  · intro e
    exact inj _ hi _ hj.le (congrArg Subtype.val (eq.trans (only _ _ e)))
  · rintro rfl
    change D.adj (p i) (p (i+1)) = true
    rw [eq]
    exact ef _

/-- The directional quadratic form of the principal score matrix on an
arbitrary ordered subset, evaluated on a complex vector. -/
def projected {I : Type} [Fintype I] (q : ℕ) (D : OrientedDigraph n)
    (ζ : ℂ) (p : I → Fin n) (x : I → ℂ) : ℝ :=
  ζ.re * (∑ i, ‖x i‖^2) + q * ∑ i,
    (ζ * star (x i) * ∑ j, if D.adj (p i) (p j) then x j else 0).re

/-- Strict separation from the rank-k range in the half-plane model (3).
The index type gives coordinates for vectors extended by zero in B. -/
def NullExclusion (q : ℕ) (D : OrientedDigraph n) (B : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ (I : Type) [Fintype I] (p : I → Fin n),
    Function.Injective p → (∀ i, p i ∈ B) →
    ∀ F : (Fin k → ℂ) →ₗ[ℂ] (I → ℂ), Function.Injective F →
      ∃ v, v ≠ 0 ∧ 0 < projected q D ζ p (F v)

private def extend (x : Fin k → ℂ) (i : ℕ) : ℂ := if h : i < k then x ⟨i,h⟩ else 0

private def diff (ζ : ℂ) (x : Fin k → ℂ) (i : Fin k) : ℂ :=
  star ζ * x i + ζ * extend x (i.val+1)

private lemma estimate {ζ : ℂ} (hz : ‖ζ‖ = 1) (x : Fin k → ℂ) :
    ∑ i, ‖x i‖^2 ≤ (k : ℝ)^2 * ∑ i, ‖diff ζ x i‖^2 := by
  let d (j : ℕ) := ‖star ζ * extend x j + ζ * extend x (j+1)‖
  have ht (j : ℕ) : ‖extend x j‖ ≤ ‖extend x (j+1)‖ + d j := by
    have h := norm_sub_le (star ζ * extend x j + ζ * extend x (j+1)) (ζ * extend x (j+1))
    rw [add_sub_cancel_right,norm_mul,norm_star,hz,one_mul,norm_mul,hz,one_mul] at h
    exact h.trans_eq (add_comm _ _)
  have bound (i : Fin k) : ‖x i‖ ≤ ∑ j, ‖diff ζ x j‖ := by
    have aux (m : ℕ) : ‖extend x i‖ ≤ ‖extend x (i.val+m)‖ + ∑ j ∈ range (i.val+m), d j := by
      induction m with
      | zero => exact le_add_of_nonneg_right (sum_nonneg fun j _ => norm_nonneg _)
      | succ m ih =>
        rw [← Nat.add_assoc,sum_range_succ]
        linarith [ht (i.val+m)]
    have h := aux (k-i.val)
    rw [Nat.add_sub_of_le i.isLt.le, ← Fin.sum_univ_eq_sum_range] at h
    simpa [extend,d,diff] using h
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1 : ℝ)) (fun i => ‖diff ζ x i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
  have e := sum_le_sum (s := univ) fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (bound i) 2).trans cs
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq] at e
  exact e

private def plane (k : ℕ) (ζ : ℂ) : (Fin k → ℂ) →ₗ[ℂ] (Fin k ⊕ Fin k → ℂ) where
  toFun x := Sum.elim x (fun i => -(k : ℂ) * diff ζ x i)
  map_add' x y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      simp only [Sum.elim_inr,Pi.add_apply,diff,extend]
      split <;> ring
  map_smul' c x := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      simp only [Sum.elim_inr,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,diff,extend]
      split <;> ring

private lemma pair_eval (ζ x y : ℂ) (k : ℕ) :
    let d := star ζ * x + ζ * y
    let b := -(k : ℂ) * d
    (ζ * star x * b).re + (ζ * star b * y).re = -(k : ℝ) * ‖d‖^2 := by
  dsimp only
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.natCast_re,
    Complex.natCast_im]
  ring

private lemma plane_nonpos (hq : 2*k ≤ q) {ζ : ℂ} (hz : ‖ζ‖ = 1)
    (p : Fin k ⊕ Fin k → Fin n)
    (aa : ∀ i j, D.adj (p (.inl i)) (p (.inl j)) ≠ true)
    (ab : ∀ i j, D.adj (p (.inl i)) (p (.inr j)) = true ↔ i = j)
    (ba : ∀ i j, D.adj (p (.inr i)) (p (.inl j)) = true ↔ i.val+1 = j.val)
    (bb : ∀ i j, D.adj (p (.inr i)) (p (.inr j)) ≠ true)
    (x : Fin k → ℂ) : projected q D ζ p (plane k ζ x) ≤ 0 := by
  let y := plane k ζ x
  let E := ∑ i, ‖diff ζ x i‖^2
  have left (i : Fin k) :
      (∑ j, if D.adj (p (.inl i)) (p j) then y j else 0) = y (.inr i) := by
    rw [Fintype.sum_sum_type]
    simp [aa,ab]
  have right (i : Fin k) :
      (∑ j, if D.adj (p (.inr i)) (p j) then y j else 0) = extend x (i.val+1) := by
    rw [Fintype.sum_sum_type]
    simp only [bb,ba,Bool.false_eq_true,ite_false,sum_const_zero,add_zero]
    unfold extend
    by_cases hi : i.val+1 < k
    · rw [dite_eq_left hi,sum_eq_single (⟨i.val+1,hi⟩ : Fin k)]
      · exact ite_eq_left rfl
      · intro j _ hj
        exact ite_eq_right (fun a => hj (Fin.ext a.symm))
      · simp
    · rw [dite_eq_right hi]
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  have pair (i : Fin k) :
      (ζ * star (y (.inl i)) * y (.inr i)).re +
      (ζ * star (y (.inr i)) * extend x (i.val+1)).re =
        -(k : ℝ) * ‖diff ζ x i‖^2 :=
    pair_eval ζ (x i) (extend x (i.val+1)) k
  have off : (∑ i, (ζ * star (y i) *
      ∑ j, if D.adj (p i) (p j) then y j else 0).re) = -(k : ℝ) * E := by
    rw [Fintype.sum_sum_type,← sum_add_distrib]
    simp only [left,right,pair,← Finset.mul_sum,E]
  have diag : (∑ i, ‖y i‖^2) = (∑ i, ‖x i‖^2) + (k : ℝ)^2 * E := by
    rw [Fintype.sum_sum_type]
    change _ + (∑ i, ‖-(k : ℂ) * diff ζ x i‖^2) = _
    simp only [norm_mul,norm_neg,Complex.norm_natCast,mul_pow,← Finset.mul_sum]
    rfl
  unfold projected
  rw [off,diag]
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hL : ζ.re * ((∑ i, ‖x i‖^2) + (k : ℝ)^2 * E) ≤ 2 * (k : ℝ)^2 * E := by
    apply (mul_le_of_le_one_left (by positivity) ((Complex.re_le_norm ζ).trans_eq hz)).trans
    have h := estimate hz x
    unfold E
    linarith
  have hq' : 2*(k : ℝ) ≤ q := by exact_mod_cast hq
  linarith [mul_le_mul_of_nonneg_right hq' (mul_nonneg (Nat.cast_nonneg k) hE)]

/-- A sinkless restriction contradicts separation for every k with 2k ≤ q. -/
theorem null_sinks (hf : ¬ D.hasDirectedCycleLe q) (hq : 2*k ≤ q)
    (h : NullExclusion q D B k) : HasSinks D B := by
  by_contra bad
  obtain ⟨p,hb,hi,he⟩ := induced_path hf bad
  obtain ⟨ζ,hz,h⟩ := h
  let f : Fin k ⊕ Fin k → Fin n := Sum.elim (fun i => p (2*i.val)) (fun i => p (2*i.val+1))
  have inj : Function.Injective f := by
    intro a b e
    cases a <;> cases b <;> simp only [f,Sum.elim_inl,Sum.elim_inr] at e
    all_goals
      have hh := hi _ (by omega) _ (by omega) e
      first | omega | congr 1; exact Fin.ext (by omega)
  have sub (i) : f i ∈ B := by cases i <;> exact hb _
  have pinj : Function.Injective (plane k ζ) := by
    intro x y a
    exact funext fun i => congrFun a (.inl i)
  obtain ⟨x,_,hx⟩ := h _ f inj sub _ pinj
  refine (not_le.mpr hx) (plane_nonpos hq hz f ?_ ?_ ?_ ?_ x)
  all_goals
    intro i j
    simp only [f,Sum.elim_inl,Sum.elim_inr]
    first | rw [Ne,he _ (by omega) _ (by omega)] | rw [he _ (by omega) _ (by omega)]
    omega

/-- Local forward-ball null-compression criterion (20), with the full diagonal. -/
theorem null_weightedCH (hf : ¬ D.hasDirectedCycleLe q)
    (ht : t ∉ B) (hb : Contains D B t (q+1)) (h : NullExclusion q D B (q/2)) :
    WeightedBinaryCH q D :=
  forward_weightedCH ht hb (null_sinks hf (by omega) h)

/-- The least positive escape time exists if no reachable row is a sink.
Taking that time in the preceding bound proves (21) with its exact g. -/
theorem first_exit (hn : 0 < n) (ht : t ∉ B) (hb : Contains D B t (q+1))
    (hs : ∀ x, (∃ l, D.hasWalk l t x) → (D.outNbrs x).Nonempty)
    (ha : HasSinks D B) :
    ∃ g, q < g ∧ (∃ y, y ∉ B ∧ D.hasWalk g t y) ∧ Contains D B t g ∧
      pathGameValue q D hn ≤ (q + 1 : ℝ) / g ∧
      ∀ d : ℕ, (∀ i, d ≤ D.outDeg i) → g*d ≤ n := by
  let exits (g : ℕ) := 0 < g ∧ ∃ y, y ∉ B ∧ D.hasWalk g t y
  have hex : ∃ g, exits g := by
    by_contra h
    let S := univ.filter fun x => ∃ i, 0 < i ∧ D.hasWalk i t x
    have sub : S ⊆ B := by
      intro x hx
      obtain ⟨i,hi,hw⟩ := (mem_filter.mp hx).2
      exact of_not_not fun e => h ⟨i,hi,x,e,hw⟩
    obtain ⟨x,hx⟩ := hs t ⟨0,rfl⟩
    have hxs : x ∈ S := mem_filter.mpr ⟨mem_univ _,1,by decide,x,(mem_filter.mp hx).2,rfl⟩
    obtain ⟨y,hy,hy'⟩ := ha S sub ⟨x,hxs⟩
    obtain ⟨i,hi,hw⟩ := (mem_filter.mp hy).2
    obtain ⟨z,hz⟩ := hs y ⟨i,hw⟩
    have e := (mem_filter.mp hz).2
    exact hy' z (mem_filter.mpr ⟨mem_univ _,i+1,by omega,
      binaryWalkAppend hw (show D.hasWalk 1 y z from ⟨_,e,rfl⟩)⟩) e
  obtain ⟨hg,y,hy,hw⟩ := Nat.find_spec hex
  have safe' : Contains D B t (Nat.find hex) :=
    fun i hi hlt x hx => of_not_not fun e => Nat.find_min hex hlt ⟨hi,x,e,hx⟩
  exact ⟨_,lt_of_not_ge (fun h => hy (hb _ hg (by omega) y hw)),⟨y,hy,hw⟩,safe',
    forward_game hn hg ht hs safe' ha⟩

/-- Either separation test in (20) gives the first-exit estimate (21). -/
theorem compression_game (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (ht : t ∉ B) (hb : Contains D B t (q+1))
    (hs : ∀ x, (∃ l, D.hasWalk l t x) → (D.outNbrs x).Nonempty)
    (h : NullExclusion q D B (q/2) ∨ ∃ d, MetricExclusion q D B d) :
    ∃ g, q < g ∧ (∃ y, y ∉ B ∧ D.hasWalk g t y) ∧ Contains D B t g ∧
      pathGameValue q D hn ≤ (q + 1 : ℝ) / g ∧
      ∀ d : ℕ, (∀ i, d ≤ D.outDeg i) → g*d ≤ n := by
  apply first_exit hn ht hb hs
  rcases h with a|⟨d,a⟩
  · exact null_sinks hf (by omega) a
  · exact metric_sinks hq a

/-! ### Explicit totally isotropic planes

The following second construction uses a real basis of an actual null
compression. It does not require identifying the range with its supporting
half-planes. On a path the generalized eigenvectors of (M,Mᵀ) with
eigenvalues at most -1 give the desired plane.
-/

open Real Matrix

/-- The basis vectors use the coordinates of an induced submatrix and
extend by zero elsewhere. Vanishing for every ordered pair is basis
independent, so no choice of orthonormalization is needed. -/
def NullPlane (q : ℕ) (D : OrientedDigraph n) (B : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (f : Fin m → Fin n), Function.Injective f ∧ (∀ i, f i ∈ B) ∧
    ∃ v : Fin k → Fin m → ℝ, LinearIndependent ℝ v ∧
      ∀ i j, v i ⬝ᵥ (SinkhornGame.score q (binaryInduce D f) *ᵥ v j) = 0

private def angle (i : Fin k) : ℝ := (i.val+1 : ℝ) * π / (2*k+1 : ℝ)

private lemma angle_bounds (i : Fin k) :
    0 < angle i ∧ angle i < π ∧ 1 ≤ (2*k : ℝ) * cos (angle i) := by
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  let a : ℝ := 3/(2*k+1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpos : 0 < angle i := by unfold angle; positivity
  have hle : angle i ≤ π/2 - a * (π/6) := by
    unfold angle a
    field_simp
    linarith
  have hp : π/2 - a * (π/6) ≤ π := by
    linarith [mul_nonneg ha.le (show 0 ≤ π/6 by positivity),pi_pos]
  have hp' : angle i < π := by
    linarith [mul_nonneg ha.le (show 0 ≤ π/6 by positivity),pi_pos]
  have hcos := Real.antitoneOn_cos ⟨hpos.le,hp'.le⟩ ⟨hpos.le.trans hle,hp⟩ hle
  rw [Real.cos_pi_div_two_sub] at hcos
  have hsin : a/2 ≤ sin (a * (π/6)) := by
    have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
      ⟨show 0 ≤ π/6 by positivity,show π/6 ≤ π by linarith [pi_pos]⟩
      (sub_nonneg.mpr ha') ha.le (by ring)
    simpa only [smul_eq_mul,Real.sin_zero,Real.sin_pi_div_six,mul_zero,zero_add,mul_one_div] using h
  refine ⟨hpos,hp',le_trans ?_ (mul_le_mul_of_nonneg_left (hsin.trans hcos)
    (show (0:ℝ) ≤ 2*k by positivity))⟩
  unfold a
  field_simp
  linarith

private lemma roots (hq : 2*k ≤ q) :
    ∃ u : Fin k → ℝ, (∀ i, 1 ≤ u i) ∧ Function.Injective u ∧
      ∀ i, 1 + u i ^ 2 = 2 * q * cos (angle i) * u i := by
  let c := fun i : Fin k => q * cos (angle i)
  have hc (i) : 1 ≤ c i := by
    have h := (angle_bounds i).2.2
    have hq' : (2*k : ℝ) ≤ q := by exact_mod_cast hq
    apply h.trans
    apply mul_le_mul_of_nonneg_right hq'
    by_contra! e
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2*k) e.le
    linarith
  let u := fun i => c i + √(c i^2 - 1)
  have hu (i) : 1 ≤ u i := (hc i).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have he (i) : 1 + u i ^ 2 = 2 * q * cos (angle i) * u i := by
    have hv := sq_sqrt (show 0 ≤ c i ^ 2 - 1 by nlinarith [hc i])
    rw [mul_assoc (2:ℝ) (q:ℝ) (cos (angle i))]
    change 1 + (c i + _)^2 = 2 * c i * (c i + _)
    nlinarith
  refine ⟨u,hu,?_,he⟩
  intro i j h
  have hq' : 0 < (q : ℝ) := by
    have hi := i.isLt
    exact_mod_cast (show 0 < q by omega)
  have eji := he j
  rw [← h] at eji
  have e := mul_right_cancel₀ (show u i ≠ 0 by linarith [hu i]) ((he i).symm.trans eji)
  have ec := mul_left_cancel₀ (show 2*(q : ℝ) ≠ 0 by positivity) e
  obtain ⟨hi,hpi,_⟩ := angle_bounds i
  obtain ⟨hj,hpj,_⟩ := angle_bounds j
  have eq := Real.strictAntiOn_cos.injOn ⟨hi.le,hpi.le⟩ ⟨hj.le,hpj.le⟩ ec
  unfold angle at eq
  have e' := (div_left_inj' (by positivity : (2*k+1 : ℝ) ≠ 0)).mp eq
  have e'' := add_right_cancel (mul_right_cancel₀ Real.pi_pos.ne' e')
  exact Fin.ext (by exact_mod_cast e'')

private def sine (u θ : ℝ) (j : ℕ) := (-u)^j * sin (j*θ)

private lemma sine_rule (u θ : ℝ) (h : 1 + u^2 = 2*q*cos θ*u) (j : ℕ) :
    sine u θ (j+1) + q * sine u θ (j+2) =
      -(u^2) * (sine u θ (j+1) + q * sine u θ j) := by
  have hs : sin (((j : ℝ)+2)*θ) + sin (j*θ) =
      2 * cos θ * sin (((j : ℝ)+1)*θ) := by
    rw [show ((j : ℝ)+2)*θ = ((j : ℝ)+1)*θ+θ by ring,
      show (j:ℝ)*θ = ((j : ℝ)+1)*θ-θ by ring,Real.sin_add,Real.sin_sub]
    ring
  unfold sine
  push_cast
  rw [pow_succ,show (-u)^(j+2) = (-u)^j*u^2 by rw [pow_add]; ring]
  linear_combination (-u)^j * (q:ℝ) * u^2 * hs - (-u)^j * u * sin (((j:ℝ)+1)*θ) * h

private lemma wave {E : OrientedDigraph (2*k)}
    (he : ∀ i j, E.adj i j = true ↔ i.val+1 = j.val)
    (i : Fin k) {u : ℝ} (hu : 1 + u^2 = 2*q*cos (angle i)*u) :
    let v := fun j : Fin (2*k) => sine u (angle i) (j.val+1)
    SinkhornGame.score q E *ᵥ v = (-(u^2)) • ((SinkhornGame.score q E)ᵀ *ᵥ v) := by
  intro v
  have hz : sine u (angle i) (2*k+1) = 0 := by
    unfold sine angle
    push_cast
    rw [mul_div_cancel₀ _ (by positivity : (2*k+1 : ℝ) ≠ 0),
      show (i.val+1 : ℝ) = ((i.val+1 : ℕ) : ℝ) by simp,Real.sin_nat_mul_pi,mul_zero]
  funext j
  have up : ∑ z ∈ E.outNbrs j, v z = sine u (angle i) (j.val+2) := by
    simp only [OrientedDigraph.outNbrs,sum_filter,he]
    by_cases h : j.val+1 < 2*k
    · rw [sum_eq_single (⟨j.val+1,h⟩ : Fin (2*k))]
      · exact ite_eq_left rfl
      · intro z _ hne
        exact ite_eq_right fun e => hne (Fin.ext e.symm)
      · simp
    · rw [show j.val+2 = 2*k+1 by omega,hz]
      exact sum_eq_zero fun z _ => ite_eq_right (by omega)
  have down : ∑ z ∈ E.inNbrs j, v z = sine u (angle i) j.val := by
    simp only [OrientedDigraph.inNbrs,sum_filter,he]
    by_cases h : 0 < j.val
    · let a : Fin (2*k) := ⟨j.val-1,by omega⟩
      have ha : a.val+1 = j.val := Nat.sub_add_cancel h
      rw [sum_eq_single a]
      · rw [ite_eq_left ha]
        exact congrArg (sine u (angle i)) ha
      · intro z _ hne
        exact ite_eq_right fun e => hne (Fin.ext (by omega))
      · simp
    · rw [sum_eq_zero (fun z _ => ite_eq_right (by omega))]
      simp [sine,show j.val = 0 by omega]
  have back : (SinkhornGame.score q E)ᵀ = SinkhornGame.score q (binaryReverse E) := by
    unfold SinkhornGame.score
    rw [transpose_add,transpose_one,transpose_smul]
    rfl
  rw [Pi.smul_apply,smul_eq_mul,back]
  unfold SinkhornGame.score
  rw [allQ_op_mulVec_apply,allQ_op_mulVec_apply,up]
  change _ = -(u^2) * (v j + q * ∑ z ∈ E.inNbrs j, v z)
  rw [down]
  exact sine_rule u (angle i) hu j.val

private lemma orthogonal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin k → Fin m → ℝ) (u : Fin k → ℝ) (hu : ∀ i, 1 ≤ u i)
    (hinj : Function.Injective u)
    (he : ∀ i, A *ᵥ v i = (-(u i^2)) • (Aᵀ *ᵥ v i)) (i j : Fin k) :
    v i ⬝ᵥ (A *ᵥ v j) = 0 := by
  have h (a b : Fin k) : v a ⬝ᵥ (A *ᵥ v b) = -(u b^2) * (v b ⬝ᵥ (A *ᵥ v a)) := by
    rw [he b,dotProduct_smul,smul_eq_mul,dotProduct_transpose_mulVec]
  by_cases eq : i = j
  · subst j
    have hp : 0 < 1 + u i^2 := by positivity
    apply (mul_eq_zero.mp (show (1+u i^2) * (v i ⬝ᵥ (A *ᵥ v i)) = 0 by
      linarith [h i i])).resolve_left hp.ne'
  have hmul : 1 < u i ^ 2 * u j ^ 2 := by
    have hi : 1 ≤ u i ^ 2 := by nlinarith [hu i]
    have hj : 1 ≤ u j ^ 2 := by nlinarith [hu j]
    rcases lt_or_gt_of_ne (hinj.ne eq) with hij|hij
    · exact one_lt_mul_of_le_of_lt hi (by nlinarith [hu i])
    · rw [mul_comm]
      exact one_lt_mul_of_le_of_lt hj (by nlinarith [hu j])
  have eq' : (u i ^ 2 * u j ^ 2 - 1) * (v i ⬝ᵥ (A *ᵥ v j)) = 0 := by
    linear_combination -(h i j) + (u j ^ 2) * (h j i)
  exact (mul_eq_zero.mp eq').resolve_left (sub_pos.mpr hmul).ne'

/-- A sinkless restriction contains an actual rank-k null compression. -/
theorem null_plane (hq : 2 ≤ q) (hk : 2*k ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (h : ¬ HasSinks D B) : NullPlane q D B k := by
  obtain ⟨p,hb,hi,he⟩ := induced_path hf h
  let f := fun i : Fin (2*k) => p i.val
  let E := binaryInduce D f
  let A := SinkhornGame.score q E
  have he' (i j) : E.adj i j = true ↔ i.val+1 = j.val :=
    he i.val (by omega) j.val (by omega)
  obtain ⟨u,hu,hinj,hroot⟩ := roots hk
  let v := fun (i : Fin k) (j : Fin (2*k)) => sine (u i) (angle i) (j.val+1)
  have hw (i) : A *ᵥ v i = (-(u i^2)) • (Aᵀ *ᵥ v i) := wave he' i (hroot i)
  refine ⟨_,f,fun i j e => Fin.ext (hi _ (by omega) _ (by omega) e),fun i => hb _,v,?_,
    orthogonal A v u hu hinj hw⟩
  have hm : IsUnit Aᵀ.det := by
    rw [det_transpose,isUnit_iff_ne_zero]
    exact det_one_add_m_adjMat_ne_zero hq E
  have hin : Function.Injective (fun i => -(u i^2)) := by
    intro i j e
    apply hinj
    nlinarith [hu i,hu j]
  refine Module.End.eigenvectors_linearIndependent' ((Aᵀ)⁻¹ * A).mulVecLin _ hin v ?_
  intro i
  constructor
  · rw [Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply,← mulVec_mulVec,hw,
      Matrix.mulVec_smul,mulVec_mulVec,Matrix.nonsing_inv_mul _ hm,one_mulVec]
  · intro hz
    have hi := i.isLt
    have h₀ := congrFun hz (⟨0,by omega⟩ : Fin (2*k))
    have hsin := Real.sin_pos_of_pos_of_lt_pi (angle_bounds i).1 (angle_bounds i).2.1
    simp [v,sine,hsin.ne',show u i ≠ 0 by linarith [hu i]] at h₀

theorem no_null_plane_weightedCH (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (ht : t ∉ B) (hb : Contains D B t (q+1)) (h : ¬ NullPlane q D B (q/2)) :
    WeightedBinaryCH q D :=
  forward_weightedCH ht hb (of_not_not fun bad => h (null_plane hq (by omega) hf bad))

end

end DATG.Capstone.ForwardCompression

namespace DATG.Capstone.Dichromatic

open ForwardCompression
open scoped Classical
noncomputable section
variable {n q : ℕ} {D : OrientedDigraph n}

abbrev Sample (n : ℕ) := Finset (Fin n)

/-- The fractional dichromatic LP, expressed by feasibility at a specified cost. -/
structure Cover (D : OrientedDigraph n) (t : Sample n → ℝ) : Prop where
  nn : ∀ S, 0 ≤ t S
  dag : ∀ S, 0 < t S → HasSinks D S
  hits : ∀ j, 1 ≤ ∑ S, if j ∈ S then t S else 0

def AtMost (D : OrientedDigraph n) (c : ℝ) :=
  ∃ t, Cover D t ∧ ∑ S, t S ≤ c

def omission (p : Sample n → ℝ) (j : Fin n) := ∑ S, if j ∈ S then 0 else p S

structure Law (D : OrientedDigraph n) (p : Sample n → ℝ) : Prop where
  nn : ∀ S, 0 ≤ p S
  mass : ∑ S, p S = 1
  dag : ∀ S, 0 < p S → HasSinks D S

variable {p : Sample n → ℝ} {w : Fin n → ℝ}

private lemma split_mass (p : Sample n → ℝ) (j : Fin n) :
    (∑ S, if j ∈ S then p S else 0) + omission p j = ∑ S, p S := by
  rw [omission,← sum_add_distrib]
  exact sum_congr rfl fun S _ => by split <;> simp

theorem normalize (hn : 0 < n) (hq : 2 ≤ q)
    (h : AtMost D ((q : ℝ) / (q-1 : ℝ))) :
    ∃ p, Law D p ∧ ∀ j, q * omission p j ≤ 1 := by
  obtain ⟨t,c,hc⟩ := h
  let m := ∑ S, t S
  have low (j) : 1 + omission t j ≤ m :=
    (add_le_add_left (c.hits j) _).trans_eq (split_mass t j)
  have hm : 0 < m := by
    have hj : 0 ≤ omission t ⟨0,hn⟩ := sum_nonneg fun S _ => by split <;> simp [c.nn]
    linarith [low ⟨0,hn⟩]
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have cap : m * (q-1 : ℝ) ≤ q := (le_div_iff₀ (by linarith)).mp hc
  refine ⟨fun S => t S / m,⟨fun S => div_nonneg (c.nn S) hm.le,?_,fun S hs =>
    c.dag S ((div_pos_iff_of_pos_right hm).mp hs)⟩,fun j => ?_⟩
  · rw [← sum_div]; exact div_self hm.ne'
  have e : omission (fun S => t S / m) j = omission t j / m := by
    simp [omission,sum_div,ite_div]
  rw [e,← mul_div_assoc,div_le_one hm]
  linarith [mul_le_mul_of_nonneg_left (low j) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

private lemma source {A : Sample n} (h : HasSinks D A)
    (S : Sample n) (hs : S ⊆ A) (he : S.Nonempty) :
    ∃ j ∈ S, ∀ i ∈ S, D.adj i j ≠ true := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,hex⟩ := h S hs he
    rcases (S.erase x).eq_empty_or_nonempty with e | e
    · refine ⟨x,hx,fun y hy => ?_⟩
      have a : y = x := by
        by_contra ne
        have r := mem_erase.mpr ⟨ne,hy⟩
        simp [e] at r
      subst y; exact hex x hx
    obtain ⟨y,hy,k⟩ := ih _ (erase_ssubset hx) ((erase_subset _ _).trans hs) e
    have yy := (mem_erase.mp hy).2
    refine ⟨y,yy,fun i hi => ?_⟩
    by_cases eq : i = x
    · subst i; exact hex _ yy
    exact k i (mem_erase.mpr ⟨eq,hi⟩)

private lemma sink_choice (hp : Law D p) (A : Sample n) (he : A.Nonempty) :
    ∃ X : Sample n → Fin n, (∀ S, X S ∈ A) ∧
      ∀ S, 0 < p S → ∀ j ∈ A, D.adj (X S) j = true → j ∉ S := by
  have ex (S : Sample n) : ∃ x ∈ A, 0 < p S → ∀ j ∈ A, D.adj x j = true → j ∉ S := by
    by_cases h : 0 < p S ∧ (S ∩ A).Nonempty
    · obtain ⟨x,hx,b⟩ := hp.dag S h.1 _ inter_subset_left h.2
      exact ⟨_,(mem_inter.mp hx).2,fun _ j hj a hs => b j (mem_inter.mpr ⟨hs,hj⟩) a⟩
    obtain ⟨x,hx⟩ := he
    exact ⟨x,hx,fun hs j hj _ hj' => h ⟨hs,j,mem_inter.mpr ⟨hj',hj⟩⟩⟩
  choose X hx b using ex
  exact ⟨X,hx,b⟩

def lawOf (p : Sample n → ℝ) (X : Sample n → Fin n) (i : Fin n) :=
  ∑ S, if X S = i then p S else 0

private lemma prob (hp : Law D p) (X : Sample n → Fin n) : PathProbability (lawOf p X) := by
  refine ⟨fun i => sum_nonneg fun S _ => by split <;> simp [hp.nn],?_⟩
  unfold lawOf
  rw [sum_comm]
  simpa using hp.mass

private lemma hits (X : Sample n → Fin n) (j : Fin n) :
    ∑ i ∈ D.inNbrs j, lawOf p X i = ∑ S, if D.adj (X S) j then p S else 0 := by
  unfold lawOf
  rw [sum_comm]
  simp [OrientedDigraph.inNbrs]

private lemma hit_le (hp : Law D p) {X : Sample n → Fin n} {j : Fin n}
    (hh : ∀ S, 0 < p S → D.adj (X S) j = true → j ∉ S) (S) :
    (if D.adj (X S) j then p S else 0) ≤ (if j ∈ S then 0 else p S) := by
  rcases (hp.nn S).eq_or_lt with hz | hz
  · simp [← hz]
  split_ifs with e h <;> first | exact le_rfl | exact hp.nn S | exact (hh S hz e h).elim

private lemma reverse_shells (hf : ¬ D.hasDirectedCycleLe q) {A : Sample n}
    {u : Fin n → ℝ} (hu : PathProbability u) (x : Fin n) (hx : x ∈ A) (px : 0 < u x)
    (inc : ∀ j ∈ A, (q : ℝ) * ∑ i ∈ D.inNbrs j, u i = 1)
    (supp : ∀ j, 0 < u j → j ∈ A)
    {S : Sample n} (hs : HasSinks D S) (eq : ∀ j ∈ A, j ∉ S → D.adj x j = true) :
    False := by
  let B (k : ℕ) := (intertwinerBall (binaryReverse D) x k) ∩ A
  have root (k) : x ∈ intertwinerBall (binaryReverse D) x k := by
    induction k with
    | zero => exact mem_singleton_self _
    | succ _ ih => exact mem_union_left _ ih
  have walk (k) (y) (hy : y ∈ intertwinerBall (binaryReverse D) x k) :
      ∃ t ≤ k, D.hasWalk t y x := by
    induction k generalizing y with
    | zero => exact ⟨0,le_rfl,mem_singleton.mp hy⟩
    | succ k ih =>
      rcases mem_union.mp hy with ht | ht
      · obtain ⟨t,h,w⟩ := ih _ ht
        exact ⟨t,by omega,w⟩
      obtain ⟨z,hz,a⟩ := mem_biUnion.mp ht
      obtain ⟨t,h,w⟩ := ih z hz
      exact ⟨t+1,by omega,z,(mem_filter.mp a).2,w⟩
  have l (k : ℕ) (hk : k ≤ q) :
      q * u x + (k : ℝ) ≤ (q : ℝ) * ∑ j ∈ B k, u j := by
    induction k with
    | zero => simp [B,intertwinerBall,hx]
    | succ k ih =>
      have sub : B k ⊆ S := by
        intro j hj
        obtain ⟨h1,h2⟩ := mem_inter.mp hj
        obtain ⟨t,ht,w⟩ := walk k _ h1
        exact of_not_not fun h => hf ⟨t+1,by omega,by omega,x,j,eq j h2 h,w⟩
      obtain ⟨j,hj,a⟩ := source hs _ sub ⟨x,mem_inter.mpr ⟨root k,hx⟩⟩
      have b : (∑ i ∈ D.inNbrs j, u i) ≤ ∑ i ∈ B (k+1) \ B k, u i := by
        have bsub : D.inNbrs j ∩ A ⊆ B (k+1) \ B k := by
          intro i hi
          obtain ⟨h1,h2⟩ := mem_inter.mp hi
          exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr
            ⟨j,(mem_inter.mp hj).1,h1⟩),h2⟩,fun h => a _ h (mem_filter.mp h1).2⟩
        rw [← sum_subset (show D.inNbrs j ∩ A ⊆ D.inNbrs j from inter_subset_left)
          (fun i hi hn => le_antisymm (not_lt.mp fun h => hn (mem_inter.mpr ⟨hi,supp i h⟩))
            (hu.1 i))]
        exact sum_le_sum_of_subset_of_nonneg bsub (fun i _ _ => hu.1 i)
      have step : B k ⊆ B (k+1) := inter_subset_inter subset_union_left Subset.rfl
      rw [sum_sdiff_eq_sub step] at b
      have c := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
      rw [inc _ (mem_inter.mp hj).2] at c
      push_cast
      linarith [ih (by omega)]
  have top := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (f := u) (subset_univ (B q)) (fun j _ _ => hu.1 j)).trans_eq hu.2) (Nat.cast_nonneg q)
  have hq : 0 < (q : ℝ) := by
    by_contra! h
    have z := le_antisymm h (Nat.cast_nonneg _)
    simpa [z] using inc x hx
  linarith [l q le_rfl,mul_pos hq px]

/-- Equality at the scalar endpoint would saturate every positive-price column.
In the reverse graph the resulting sink law must then charge q disjoint shells
as well as their positive root. -/
theorem strict_open (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (h : AtMost D ((q : ℝ) / (q-1 : ℝ))) (hw : ∀ j, 0 ≤ w j) (pos : 0 < ∑ j, w j) :
    ∃ i, (q : ℝ) * ∑ j ∈ D.outNbrs i, w j < ∑ j, w j := by
  obtain ⟨p,hp,cap⟩ := normalize hn hq h
  let A := univ.filter fun j => 0 < w j
  have ne : A.Nonempty := by
    by_contra e
    exact pos.not_ge (sum_nonpos fun j hj => not_lt.mp fun l => e ⟨j,mem_filter.mpr ⟨hj,l⟩⟩)
  obtain ⟨X,hx,hs⟩ := sink_choice hp A ne
  let u := lawOf p X
  have hu : PathProbability u := prob hp X
  have supp (j) (hj : 0 < u j) : j ∈ A := by
    by_contra neg
    have nn (S) : X S ≠ j := fun e => neg (e ▸ hx S)
    simp [u,lawOf,nn] at hj
  let b (j) := (q : ℝ) * ∑ i ∈ D.inNbrs j, u i
  have col (j) (hj : j ∈ A) : b j ≤ q * omission p j := by
    unfold b u
    rw [hits]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun S _ =>
      hit_le hp (fun S h => hs S h j hj) S) (Nat.cast_nonneg _)
  have pt (j) (_ : j ∈ univ) : b j * w j ≤ w j := by
    rcases (hw j).eq_or_lt with e | e
    · simp [← e]
    exact mul_le_of_le_one_left e.le ((col j (mem_filter.mpr ⟨mem_univ _,e⟩)).trans (cap j))
  by_contra! bad
  have lo := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (bad i) (hu.1 i)
  rw [← Finset.sum_mul,hu.2,one_mul] at lo
  have e : (∑ j, b j * w j) = ∑ j, w j := by
    apply le_antisymm (sum_le_sum pt)
    have a := binary_score_pairing D q u w
    simp only [mul_add,add_mul,sum_add_distrib,b] at a ⊢
    linarith only [lo,a]
  have inc (j) (hj : j ∈ A) : b j = 1 := by
    apply mul_right_cancel₀ (mem_filter.mp hj).2.ne'
    rw [one_mul]
    exact (sum_eq_sum_iff_of_le pt).mp e j (mem_univ _)
  obtain ⟨S,hS⟩ : ∃ S, 0 < p S := by
    by_contra! a
    have l := sum_nonpos (s := univ) fun S _ => a S
    linarith [hp.mass]
  have px : 0 < u (X S) := hS.trans_le (by
    unfold u lawOf
    rw [← sum_filter]
    exact single_le_sum (fun i _ => hp.nn i) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  refine reverse_shells hf hu _ (hx S) px inc supp (hp.dag S hS) ?_
  intro j hj hn'
  have l : (∑ i ∈ D.inNbrs j, u i) = omission p j := by
    apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by positivity)
    exact le_antisymm (col j hj) ((cap j).trans_eq (inc j hj).symm)
  unfold u at l
  rw [hits] at l
  have r := (sum_eq_sum_iff_of_le (fun T _ => hit_le hp
    (X := X) (j := j) (fun t ht => hs t ht j hj) T)).mp l S (mem_univ _)
  by_contra h'
  simp [h',hn'] at r
  exact hS.ne r

theorem literal (hn : 0 < n) (hq : 2 ≤ q) (h : AtMost D ((q : ℝ) / (q-1 : ℝ)))
    (hd : ∀ v, q * D.outDeg v ≥ n) : D.hasDirectedCycleLe q := by
  by_contra hf
  obtain ⟨i,hi⟩ := strict_open hn hq hf h (w := fun _ => 1) (fun _ => zero_le_one)
    (by simp [hn])
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at hi
  exact (hd i).not_gt (by unfold OrientedDigraph.outDeg; exact_mod_cast hi)

theorem literalAllQCH_of_covers (hq : 2 ≤ q)
    (h : ∀ n, 0 < n → ∀ E : OrientedDigraph n, ¬ E.hasDirectedCycleLe q →
      AtMost E ((q : ℝ) / (q-1 : ℝ))) : LiteralAllQCH q := by
  intro n hn E hd
  by_contra hf
  exact hf (literal hn hq (h n hn E hf) hd)

/-- A normalized rooted acyclic cover. -/
structure Rooted (q : ℕ) (D : OrientedDigraph n) (r : Fin n) (p : Sample n → ℝ)
    : Prop extends Law D p where
  root : ∀ S, 0 < p S → r ∈ S
  cap : ∀ j, (q : ℝ) * omission p j ≤ 1

theorem condition (hq : 2 ≤ q) (h : AtMost D (((q : ℝ)+1) / q)) (r : Fin n) :
    ∃ p, Rooted q D r p := by
  obtain ⟨t,c,b⟩ := h
  let m := ∑ S, if r ∈ S then t S else 0
  let v (S : Sample n) := if r ∈ S then t S else 0
  have hm : 1 ≤ m := c.hits r
  have mp : 0 < m := zero_lt_one.trans_le hm
  have nn (S) : 0 ≤ v S := by unfold v; split <;> simp [c.nn]
  have pos (S) (hs : 0 < v S / m) : r ∈ S ∧ 0 < t S := by
    have l := (div_pos_iff_of_pos_right mp).mp hs
    by_cases e : r ∈ S
    · exact ⟨e,by simpa [v,e] using l⟩
    simp [v,e] at l
  refine ⟨fun S => v S / m,⟨⟨fun S => div_nonneg (nn S) mp.le,?_,
    fun S hs => c.dag S (pos S hs).2⟩,fun S hs => (pos S hs).1,fun j => ?_⟩⟩
  · rw [← sum_div]; exact div_self mp.ne'
  have l : omission v j ≤ omission t j := by
    refine sum_le_sum fun S _ => ?_
    simp only [v]
    split_ifs <;> simp [c.nn]
  have eq : omission (fun S => v S / m) j = omission v j / m := by simp [omission,sum_div,ite_div]
  rw [eq,← mul_div_assoc,div_le_one mp]
  have hq' : (0 : ℝ) < q := by positivity
  have e := (le_div_iff₀ hq').mp b
  have d : 1 + omission v j ≤ ∑ S, t S := (add_le_add (c.hits j) l).trans_eq (split_mass t j)
  linarith [mul_le_mul_of_nonneg_left d hq'.le]

/-- The three losses in (17) are the diagonal, unused omission budget,
and the omitted vertices missed by the sink. The last is summed by columns. -/
theorem rooted_slack {r : Fin n} (c : Rooted q D r p)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≤ w r) :
    ∃ u : Fin n → ℝ, PathProbability u ∧
    (∀ j, ∑ i ∈ D.inNbrs j, u i ≤ omission p j) ∧
    (∑ j, w j) - (∑ i, u i * binaryRowScore q D w i) =
      (∑ i, u i * (w r - w i)) +
      (∑ j ∈ univ.erase r, w j * (1 - q * omission p j)) +
      q * (∑ j, w j * (omission p j - ∑ i ∈ D.inNbrs j, u i)) ∧
    (∑ i, u i * binaryRowScore q D w i) ≤ ∑ j, w j := by
  obtain ⟨X,_,hs⟩ := sink_choice c.toLaw univ ⟨r,mem_univ _⟩
  let u := lawOf p X
  have hu : PathProbability u := prob c.toLaw X
  have cap (j) : ∑ i ∈ D.inNbrs j, u i ≤ omission p j := by
    unfold u
    rw [hits]
    exact sum_le_sum fun S _ => hit_le c.toLaw (X := X)
      (fun S h => hs S h j (mem_univ j)) S
  have z : omission p r = 0 := by
    refine sum_eq_zero fun S _ => ?_
    split
    · rfl
    next e => exact le_antisymm (not_lt.mp fun h => e (c.root S h)) (c.nn S)
  have diag : (∑ i, u i * (w r - w i)) = w r - ∑ i, u i * w i := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hu.2,one_mul]
  have eq : (∑ j, w j) - (∑ i, u i * binaryRowScore q D w i) =
      (∑ i, u i * (w r - w i)) +
      (∑ j ∈ univ.erase r, w j * (1 - q * omission p j)) +
      q * (∑ j, w j * (omission p j - ∑ i ∈ D.inNbrs j, u i)) := by
    unfold binaryRowScore
    rw [diag,sum_erase_eq_sub (mem_univ r),z,binary_score_pairing]
    simp only [add_mul,mul_sub,mul_one,mul_zero,sub_zero,sum_add_distrib,sum_sub_distrib]
    simp only [Finset.mul_sum,mul_left_comm,mul_comm]
    ring
  refine ⟨u,hu,cap,eq,sub_nonneg.mp ?_⟩
  rw [eq]
  exact add_nonneg (add_nonneg (sum_nonneg fun i _ => mul_nonneg (hu.1 i) (sub_nonneg.mpr (hm i)))
    (sum_nonneg fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (c.cap j))))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ =>
      mul_nonneg (hw j) (sub_nonneg.mpr (cap j))))

theorem rooted_weightedCH (hn : 0 < n) (c : ∀ r, ∃ p, Rooted q D r p) :
    WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨r,_,hm⟩ := exists_max_image univ w ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨_,h⟩ := c r
  obtain ⟨u,hu,_,_,he⟩ := rooted_slack h hw fun i => hm i (mem_univ _)
  obtain ⟨x,hx⟩ := binary_average_witness hu.1 hu.2 (binaryRowScore q D w)
  exact ⟨x,hx.trans he⟩

theorem scalar_weightedCH (hn : 0 < n) (hq : 2 ≤ q)
    (h : AtMost D (((q : ℝ)+1) / q)) : WeightedBinaryCH q D :=
  rooted_weightedCH hn (condition hq h)

end
end DATG.Capstone.Dichromatic

namespace DATG.Capstone.Dichromatic

open ForwardCompression Matrix
open scoped Classical
noncomputable section
variable {n q : ℕ} {D : OrientedDigraph n} {w : Fin n → ℝ}

/-- The marked adjugate column argument from OperadAndTightTwinEquiv. -/
private theorem marked_direction (D : OrientedDigraph n) (hq : 2 ≤ q) (v : Fin n) :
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

private lemma saturation {T : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hq : 2 ≤ q)
    (ht : FractionalRowPacking q D T) (hw : ∀ i, 0 < w i)
    (he : ∀ i, ∑ j, w j ≤ binaryRowScore q D w i) :
    (∀ s, ∃ r, 0 < T r s) ∧ ∀ r j, (T * D.adjMat) r j = if r = j then 0 else 1 := by
  obtain ⟨π,hπ⟩ := fractionalPacking_exists_stationary hn ht
  have z : packingSlack D T π w = 0 := by
    obtain ⟨eq,nn,_⟩ := fractionalPacking_stationary_slack ht hπ w (fun i => (hw i).le) hn
    apply le_antisymm _ nn
    rw [eq,sub_nonpos]
    have l := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (he i) (hπ.nonneg i)
    rwa [← Finset.sum_mul,hπ.mass,one_mul] at l
  have load (j) : binaryColumnLoad q D π j = 1 := by
    have eq := (sub_eq_zero.mp ((packingSlack_eq hπ D w).symm.trans z)).symm
    have bound (i) (_ : i ∈ univ) :=
      mul_le_of_le_one_left (hw i).le (fractionalPacking_stationary_load ht hπ i)
    apply mul_right_cancel₀ (hw j).ne'
    rw [one_mul]
    exact (sum_eq_sum_iff_of_le bound).mp eq j (mem_univ _)
  have pos (s) : 0 < π s := by
    by_contra! neg
    have hz := le_antisymm neg (hπ.nonneg s)
    obtain ⟨a,ha,ha'⟩ := marked_direction D hq s
    have e := binary_score_pairing D q π a
    change _ = ∑ i, binaryColumnLoad q D π i * a i at e
    simp only [load,one_mul] at e
    apply ha.ne
    exact e.symm.trans (sum_eq_zero fun i _ => by
      by_cases h : i = s
      · simp [h,hz]
      · exact mul_eq_zero_of_right _ (ha' i h))
  constructor
  · intro s
    by_contra! neg
    have e := congrFun hπ.stationary s
    change (∑ i, π i * T i s) = (q : ℝ) * π s at e
    exact (mul_pos (show (0 : ℝ) < q by positivity) (pos s)).not_ge
      (e.ge.trans (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hπ.nonneg i) (neg i)))
  intro r j
  let f (i k : Fin n) := ((if i = k then 0 else 1) - (T * D.adjMat) i k) * w k
  have nn (i k) (_ : k ∈ univ) : 0 ≤ f i k :=
    mul_nonneg (sub_nonneg.mpr ((ht i).cap k)) (hw k).le
  have e : π r * ∑ k, f r k = 0 := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hπ.nonneg i) (sum_nonneg (nn i)))).mp z r (mem_univ _)
  have a := (sum_eq_zero_iff_of_nonneg (nn r)).mp
    ((mul_eq_zero.mp e).resolve_left (pos r).ne') j (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (hw j).ne')).symm

/-- Equality with positive prices forces every open out-neighborhood to
meet every directed cycle, as in (18). -/
theorem equality_acyclic (hq : 2 ≤ q) (c : ∀ r, ∃ p, Rooted q D r p)
    (hw : ∀ i, 0 < w i) (he : ∀ i, ∑ j, w j ≤ binaryRowScore q D w i) (s : Fin n) :
    HasSinks D (D.outNbrs s)ᶜ := by
  choose p hp using c
  choose X _ hs using fun r => sink_choice (hp r).toLaw univ ⟨s,mem_univ _⟩
  let T := Matrix.of fun r i => (q : ℝ) * lawOf (p r) (X r) i
  have prod (r j) : (T * D.adjMat) r j =
      (q : ℝ) * ∑ S, if D.adj (X r S) j then p r S else 0 := by
    rw [← hits,Matrix.mul_apply]
    simp [T,OrientedDigraph.adjMat,OrientedDigraph.inNbrs,sum_filter,Finset.mul_sum,mul_ite]
  have b (r j) (S) := hit_le (hp r).toLaw (X := X r) (j := j)
    (fun A h => hs r A h j (mem_univ _)) S
  have cap (r j) : (q : ℝ) * omission (p r) j ≤ if r = j then 0 else 1 := by
    split
    · next e =>
        subst j
        have z : omission (p r) r = 0 := by
          apply sum_eq_zero
          intro S _
          split
          · rfl
          next a => exact le_antisymm (not_lt.mp fun h => a ((hp r).root S h)) ((hp r).nn S)
        simp [z]
    · exact (hp r).cap j
  have ht : FractionalRowPacking q D T := by
    intro r
    have pr := prob (hp r).toLaw (X r)
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) (pr.1 i),?_,fun j => ?_⟩
    · simp only [T,Matrix.of_apply,← Finset.mul_sum,pr.2,mul_one]
    change (T * D.adjMat) r j ≤ _
    rw [prod]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => b r j S)
      (Nat.cast_nonneg q)).trans (cap r j)
  obtain ⟨supp,eq⟩ := saturation (Nat.zero_lt_of_lt s.isLt) hq ht hw he
  obtain ⟨r,hr⟩ := supp s
  obtain ⟨S,hS,eS⟩ : ∃ S, 0 < p r S ∧ X r S = s := by
    by_contra! neg
    apply hr.not_ge
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q)
    exact sum_nonpos fun U _ => by
      split
      next e => exact not_lt.mp fun hu => neg U hu e
      · exact le_rfl
  have sub : (D.outNbrs s)ᶜ ⊆ S := by
    intro j hj
    have inc : (∑ U, if D.adj (X r U) j then p r U else 0) = omission (p r) j := by
      apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by positivity)
      rw [← prod]
      refine le_antisymm ?_ ((cap r j).trans_eq (eq r j).symm)
      rw [prod]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun U _ => b r j U) (Nat.cast_nonneg q)
    have a := (sum_eq_sum_iff_of_le (fun U _ => b r j U)).mp inc S (mem_univ _)
    have no : D.adj s j ≠ true := fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_contra h
    simp [eS,no,h] at a
    exact hS.ne a
  exact fun A hA ne => (hp r).dag S hS A (hA.trans sub) ne

end
end DATG.Capstone.Dichromatic

namespace DATG.Capstone.BraceRack

noncomputable section

variable {n q k : ℕ} {D : OrientedDigraph n} {X : Type*} [Fintype X]

/-- The pushforward of a row law along a labeling, including empty fibers. -/
def push (π : X → Fin n) (μ : X → ℝ) (y : Fin n) : ℝ :=
  ∑ x, if π x = y then μ x else 0

private lemma push_prob (π : X → Fin n) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) : PathProbability (push π μ) := by
  refine ⟨fun y => sum_nonneg fun x _ => by split <;> simp [hμ], ?_⟩
  unfold push
  rw [sum_comm]
  simpa using hs

/-- The diagonal entry of the target observable at the color x. -/
def observable (q : ℕ) (D : OrientedDigraph n) (π : X → Fin n) (y : Fin n) (x : X) : ℝ :=
  (if π x = y then 1 else 0) + q * (if π x ∈ D.inNbrs y then 1 else 0 : ℝ)

theorem trace_eq_load (q : ℕ) (D : OrientedDigraph n) (π : X → Fin n) (μ : X → ℝ)
    (y : Fin n) : ∑ x, μ x * observable q D π y x = binaryColumnLoad q D (push π μ) y := by
  have e : ∑ i ∈ D.inNbrs y, push π μ i = ∑ x, if π x ∈ D.inNbrs y then μ x else 0 := by
    unfold push
    rw [sum_comm]
    simp
  rw [binaryColumnLoad, e, push, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by
    unfold observable
    split_ifs <;> ring

section Circle

variable {G : Type*} [Group G] [DecidableEq G]

private lemma product_iff {U W : Finset G} {x : G} :
    x ∈ mulFinset U W ↔ ∃ u ∈ U, ∃ w ∈ W, u*w=x := by
  simp only [mulFinset, mem_biUnion, mem_image]

/-- Scherk–Kemperman at the identity, without a commutativity assumption. -/
theorem scherk_kemperman (U W : Finset G) (hu : 1 ∈ U) (hw : 1 ∈ W)
    (h : U ∩ W.image (·⁻¹) = {1}) :
    U.card + W.card - 1 ≤ (mulFinset U W).card := by
  apply kemperman_wehn_unique_rep U W ⟨1, hu⟩ ⟨1, hw⟩ 1
  refine ⟨(1,1), by simp [hu, hw], ?_⟩
  rintro ⟨u,w⟩ ⟨a,b,c⟩
  change u*w = 1 at c
  have e : u ∈ U ∩ W.image (·⁻¹) :=
    mem_inter.mpr ⟨a, mem_image.mpr ⟨w,b,(eq_inv_of_mul_eq_one_left c).symm⟩⟩
  rw [h, mem_singleton] at e
  subst u
  simp_all only [one_mul]

/-- Products of exactly j letters. -/
def words (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | j+1 => mulFinset (words S j) S

def ball (S : Finset G) := words (insert 1 S)

private lemma ball_one (S : Finset G) (i : ℕ) : 1 ∈ ball S i := by
  induction i with
  | zero => simp [ball, words]
  | succ i ih => exact product_iff.mpr ⟨1,ih,1,mem_insert_self _ _,one_mul _⟩

private lemma trim (S : Finset G) {i : ℕ} {x : G} (hx : x ∈ ball S i) :
    ∃ j ≤ i, x ∈ words S j := by
  induction i generalizing x with
  | zero => exact ⟨0,le_rfl,hx⟩
  | succ i ih =>
    obtain ⟨u,hu,w,hw,rfl⟩ := product_iff.mp hx
    obtain ⟨j,hj,h⟩ := ih hu
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨j,by omega, by simpa⟩
    · exact ⟨j+1,by omega,product_iff.mpr ⟨u,h,w,hw,rfl⟩⟩

/-- The forbidden products are tested only at positive lengths. -/
def Avoids (q : ℕ) (S T : Finset G) : Prop :=
  ∀ j, 1 ≤ j → j ≤ q → Disjoint (words S j) T

theorem layer_growth {S T : Finset G} (h : Avoids q S T) (ht : 1 ∈ T)
    {i : ℕ} (hi : i < q) : (ball S i).card + S.card ≤ (ball S (i+1)).card := by
  have e (u : G) (hu : u ∈ ball S i) (w : G) (hw : w ∈ S) : u*w ≠ 1 := by
    obtain ⟨j,hj,hv⟩ := trim S hu
    intro he
    exact disjoint_left.mp (h (j+1) (by omega) (by omega))
      (product_iff.mpr ⟨u,hv,w,hw,he⟩) ht
  have hs : 1 ∉ S := fun a => e 1 (ball_one S _) 1 a (one_mul _)
  have hu : ball S i ∩ (insert 1 S).image (·⁻¹) = {1} := by
    ext u
    rw [mem_singleton]
    constructor
    · intro a
      obtain ⟨b,c⟩ := mem_inter.mp a
      obtain ⟨w,hw,rfl⟩ := mem_image.mp c
      rcases mem_insert.mp hw with rfl|hw
      · simp
      · exact (e _ b _ hw (inv_mul_cancel w)).elim
    · rintro rfl
      exact mem_inter.mpr ⟨ball_one S _,mem_image.mpr ⟨1,mem_insert_self _ _,inv_one⟩⟩
  have a := scherk_kemperman _ _ (ball_one S i) (mem_insert_self 1 S) hu
  rw [card_insert_of_notMem hs, ← Nat.add_assoc, Nat.add_sub_cancel] at a
  exact a

/-- The excess is counted as a natural number, with no loss to truncation by layer_growth. -/
def excess (S : Finset G) (j : ℕ) : ℕ :=
  (ball S (j+1)).card - ((ball S j).card + S.card)

private lemma telescope {S T : Finset G} (h : Avoids q S T) (ht : 1 ∈ T)
    {i : ℕ} (hi : i ≤ q) : (ball S i).card = 1 + i*S.card + ∑ j ∈ range i, excess S j := by
  induction i with
  | zero => simp [ball, words]
  | succ i ih =>
    specialize ih (by omega)
    rw [sum_range_succ, Nat.succ_mul, excess]
    have := layer_growth h ht (i := i) hi
    omega

variable [Fintype G]

def fiber (π : G → Fin n) (y : Fin n) := univ.filter fun x => π x = y

def incoming (D : OrientedDigraph n) (π : G → Fin n) (y : Fin n) :=
  univ.filter fun x => π x ∈ D.inNbrs y

/-- Only the circle group of the skew brace is used. -/
def mask (D : OrientedDigraph n) (π : G → Fin n) (y : Fin n) (a : G) :=
  (incoming D π y).image (a⁻¹ * ·)

def targets (π : G → Fin n) (y : Fin n) (a : G) :=
  insert 1 ((fiber π y).image (a⁻¹ * ·))

def uniform (G : Type*) [Fintype G] (_ : G) : ℝ := 1 / Fintype.card G

omit [DecidableEq G] in
private lemma uniform_count (q : ℕ) (D : OrientedDigraph n) (π : G → Fin n) (y : Fin n) :
    Fintype.card G * binaryColumnLoad q D (push π (uniform G)) y =
      ((fiber π y).card : ℝ) + q * (incoming D π y).card := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [← trace_eq_load, Finset.mul_sum]
  simp only [uniform, ← mul_assoc, mul_one_div_cancel hc, one_mul, observable, sum_add_distrib,
    ← Finset.mul_sum]
  simp [fiber, incoming]

/-- Exact column slack (30). The three counts on the right are nonnegative separately. -/
theorem circle_slack (π : G → Fin n) (y : Fin n) (a : G)
    (ha : (fiber π y).Nonempty → π a = y)
    (h : Avoids q (mask D π y a) (targets π y a)) :
    Fintype.card G * (1 - binaryColumnLoad q D (push π (uniform G)) y) =
      ((univ \ (ball (mask D π y a) q ∪ targets π y a)).card : ℝ) +
        (if fiber π y = ∅ then 1 else 0) + ∑ i ∈ range q, (excess (mask D π y a) i : ℝ) := by
  let S := mask D π y a
  let T := targets π y a
  have ht : 1 ∈ T := mem_insert_self _ _
  have e : ball S q ∩ T = {1} := by
    ext u
    rw [mem_singleton, mem_inter]
    constructor
    · rintro ⟨hu,hv⟩
      obtain ⟨j,hj,hx⟩ := trim S hu
      cases j with
      | zero => exact mem_singleton.mp hx
      | succ j => exact (disjoint_left.mp (h _ (by omega) hj) hx hv).elim
    · rintro rfl
      exact ⟨ball_one S _,ht⟩
  have hT : T.card = (fiber π y).card + (if fiber π y = ∅ then 1 else 0) := by
    rcases (fiber π y).eq_empty_or_nonempty with hv | hv
    · simp [T, targets, hv]
    have hm : 1 ∈ (fiber π y).image (a⁻¹ * ·) :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha hv⟩, inv_mul_cancel _⟩
    unfold T targets
    rw [insert_eq_of_mem hm, card_image_of_injective _ (mul_right_injective a⁻¹),
      ite_eq_right hv.ne_empty, Nat.add_zero]
  have hS : S.card = (incoming D π y).card := card_image_of_injective _ (mul_right_injective a⁻¹)
  have hu := card_union_add_card_inter (ball S q) T
  rw [e, card_singleton, hT, telescope h ht le_rfl] at hu
  have hc := card_sdiff_add_card_eq_card (subset_univ (ball S q ∪ T))
  rw [card_univ] at hc
  have hh : Fintype.card G = (fiber π y).card + q*(incoming D π y).card +
      (univ \ (ball S q ∪ T)).card + (if fiber π y = ∅ then 1 else 0) +
        ∑ j ∈ range q, excess S j := by
    rw [← hS]
    change (ball S q ∪ T).card + 1 = 1 + q*S.card + (∑ j ∈ range q, excess S j) +
      ((fiber π y).card + (if fiber π y = ∅ then 1 else 0)) at hu
    omega
  rw [mul_sub, mul_one, uniform_count]
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hh
  push_cast at hreal
  rw [hreal]
  simp only [S,T]
  split <;> ring

theorem local_circle_weightedCH (π : G → Fin n) (a : Fin n → G)
    (ha : ∀ y, (fiber π y).Nonempty → π (a y) = y)
    (h : ∀ y, Avoids q (mask D π y (a y)) (targets π y (a y))) : WeightedBinaryCH q D := by
  have hc : 0 < (Fintype.card G : ℝ) := by positivity
  have hp := push_prob π (μ := uniform G) (fun _ => by unfold uniform; positivity)
    (by simp [uniform, hc.ne'])
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨_, hp.1, hp.2, fun y => ?_⟩
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hc
  rw [show push π (uniform G) y + q * ∑ i ∈ D.inNbrs y, push π (uniform G) i =
    binaryColumnLoad q D (push π (uniform G)) y from rfl, circle_slack π y (a y) (ha y) (h y)]
  split <;> positivity

end Circle

section Crossings

variable [Rack X] {π : X → Fin n} {μ : X → ℝ} {C : ℝ}

/-- Mathlib writes the probe on the left of the moving color. -/
def crossing : List X → Equiv.Perm X
  | [] => 1
  | a :: w => crossing w * Rack.act' a

structure Invariant (μ : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  probe : ∀ a x, μ (Rack.act' a x) = μ x

theorem Invariant.word (h : Invariant μ) (w : List X) (x : X) :
    μ (crossing w x) = μ x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (ih _).trans (h.probe a x)

omit [Rack X] in
private lemma invariant_average (f : X → ℝ) (U : Equiv.Perm X) (h : ∀ x, μ (U x) = μ x) :
    ∑ x, μ x * f (U x) = ∑ x, μ x * f x := by
  conv_rhs => rw [← Equiv.sum_comp U (fun x => μ x * f x)]
  simp only [h]

private lemma support_average (h : Invariant μ) (f : X → ℝ)
    (hf : ∀ x, 0 < μ x → f x ≤ C) : ∑ x, μ x * f x ≤ C := by
  calc
    _ ≤ ∑ x, μ x * C := by
      apply sum_le_sum
      intro x _
      rcases (h.nonneg x).eq_or_lt with hx|hx
      · simp [← hx]
      · exact mul_le_mul_of_nonneg_left (hf x hx) hx.le
    _ = _ := by rw [← sum_mul,h.total,one_mul]

/-- Diagonal order in (32) is pointwise order on the charged colors. -/
def TraceTest (q : ℕ) (D : OrientedDigraph n) (π : X → Fin n) (μ : X → ℝ)
    (w : Fin n → Fin k → List X) (C : ℝ) : Prop :=
  ∀ y x, 0 < μ x → ∑ j, observable q D π y (crossing (w y j) x) ≤ C

theorem trace_bound {w : Fin n → Fin k → List X} (h : Invariant μ) (hk : 0 < k)
    (ht : TraceTest q D π μ w C) (y : Fin n) :
    binaryColumnLoad q D (push π μ) y ≤ C / k := by
  apply (le_div_iff₀' (by exact_mod_cast hk : 0 < (k : ℝ))).mpr
  have hs := support_average h _ (ht y)
  simp only [Finset.mul_sum] at hs
  rw [sum_comm] at hs
  have he (j : Fin k) : ∑ x, μ x * observable q D π y (crossing (w y j) x) =
      binaryColumnLoad q D (push π μ) y :=
    (invariant_average _ _ (h.word (w y j))).trans (trace_eq_load _ _ _ _ _)
  simpa only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hs

theorem rack_game (hn : 0 < n) {w : Fin n → Fin k → List X}
    (h : Invariant μ) (hk : 0 < k) (ht : TraceTest q D π μ w C) :
    pathGameValue q D hn ≤ C / k := by
  obtain ⟨v,hv,hl⟩ := (binaryGame_attains q D hn).1
  have hp := push_prob π h.nonneg h.total
  obtain ⟨i,hi⟩ := binary_average_witness hp.1 hp.2 (binaryRowScore q D v)
  refine (hl i).trans (hi.trans ?_)
  unfold binaryRowScore
  rw [binary_score_pairing]
  calc
    _ ≤ ∑ j, C / k * v j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (trace_bound h hk ht j) (hv.1 j)
    _ = _ := by rw [← mul_sum,hv.2,mul_one]

theorem rack_weightedCH {w : Fin n → Fin k → List X} (h : Invariant μ) (hk : 0 < k)
    (ht : TraceTest q D π μ w C) (hc : C ≤ k) : WeightedBinaryCH q D := by
  have hp := push_prob π h.nonneg h.total
  exact hasCHDualCert_implies_weightedBinaryCH ⟨_, hp.1, hp.2, fun y =>
    (trace_bound h hk ht y).trans (div_le_one_of_le₀ hc (by positivity))⟩

/-- Membership in the j-th translate is evaluated at the inverse image.
Only points of positive mass are tested, and no diagonal invariance is needed. -/
def Spaced (q : ℕ) (D : OrientedDigraph n) (π : X → Fin n) (μ : X → ℝ)
    (w : Fin n → List X) : Prop :=
  ∀ y x, 0 < μ x →
    let E := fun j : Fin q => π (((crossing (w y))^j.val).symm x) ∈ D.inNbrs y
    (∀ i j, E i → E j → i = j) ∧ (∀ i, E i → π x ≠ y)

theorem disjoint_powers_weightedCH {w : Fin n → List X}
    (h : Invariant μ) (ht : Spaced q D π μ w) : WeightedBinaryCH q D := by
  classical
  have hp := push_prob π h.nonneg h.total
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨_, hp.1, hp.2, fun y => ?_⟩
  let U := crossing (w y)
  let f := fun x => if π x ∈ D.inNbrs y then (1 : ℝ) else 0
  let g := fun x => if π x = y then (1 : ℝ) else 0
  have inv (i : ℕ) (x : X) : μ ((U^i) x) = μ x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (h.word _ _).trans ih
  have he (i : Fin q) : ∑ x, μ x * f ((U^i.val).symm x) = ∑ x, μ x * f x := by
    apply invariant_average
    intro x
    simpa using (inv i.val ((U^i.val).symm x)).symm
  have hs : ∑ x, μ x * (g x + ∑ i : Fin q, f ((U^i.val).symm x)) ≤ 1 := by
    apply support_average h
    intro x hx
    obtain ⟨ha,hb⟩ := ht y x hx
    by_cases e : ∃ i : Fin q, π ((U^i.val).symm x) ∈ D.inNbrs y
    · obtain ⟨i,hi⟩ := e
      rw [sum_eq_single i]
      · simp [f,g,hi,hb i hi]
      · intro j _ hj
        exact ite_eq_right (fun hj' => hj (ha _ _ hj' hi))
      · simp
    · push Not at e
      simp [f,g,e]
      split <;> norm_num
  simp only [mul_add, Finset.mul_sum, sum_add_distrib] at hs
  rw [sum_comm (f := fun x (i : Fin q) => μ x * f ((U^i.val).symm x))] at hs
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change binaryColumnLoad q D (push π μ) y ≤ 1
  rw [← trace_eq_load]
  have e (x : X) : μ x * observable q D π y x = μ x * g x + q * (μ x * f x) := by
    change μ x * (g x + q * f x) = _
    ring
  simpa only [e, sum_add_distrib, ← Finset.mul_sum] using hs

omit [Fintype X] in
private lemma crossing_append (u v : List X) :
    crossing (u ++ v) = crossing v * crossing u := by
  induction u with
  | nil => simp [crossing]
  | cons a u ih => rw [List.cons_append,crossing,ih,crossing,mul_assoc]

/-- Every inner permutation on a finite rack can be implemented with
positive crossings, even when the original expression uses inverses. -/
theorem inner_positive {U : Equiv.Perm X}
    (hu : U ∈ Subgroup.closure (Set.range (Rack.act' : X → Equiv.Perm X))) :
    ∃ w : List X, crossing w = U := by
  classical
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x,rfl⟩ := hg
    exact ⟨[x],by simp [crossing]⟩
  | one => exact ⟨[],rfl⟩
  | mul g f _ _ ihg ihf =>
    obtain ⟨u,rfl⟩ := ihg
    obtain ⟨v,rfl⟩ := ihf
    exact ⟨v ++ u,crossing_append _ _⟩
  | inv g _ ih =>
    obtain ⟨u,rfl⟩ := ih
    have pos (m : ℕ) : ∃ w : List X, crossing w = crossing u ^ m := by
      induction m with
      | zero => exact ⟨[],by rw [pow_zero]; rfl⟩
      | succ m ih =>
        obtain ⟨v,hv⟩ := ih
        exact ⟨u ++ v,by rw [crossing_append,hv,pow_succ]⟩
    obtain ⟨w,hw⟩ := pos (orderOf (crossing u) - 1)
    refine ⟨w,eq_inv_of_mul_eq_one_left ?_⟩
    rw [hw,← pow_succ,Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]

end Crossings

end

end DATG.Capstone.BraceRack

namespace DATG.Capstone.Dichromatic

open ForwardCompression
open scoped Classical
variable {n q : ℕ} {D : OrientedDigraph n}

/-- Feedback number, minimized over induced acyclic complements. -/
noncomputable def feedbackNumber (D : OrientedDigraph n) :=
  sInf {k : ℕ | ∃ F : Finset (Fin n), F.card = k ∧ HasSinks D Fᶜ}

/-- Acyclicity after one deletion places a full positive forward ball in a DAG. -/
theorem near_full_weightedCH (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (h : feedbackNumber D ≤ 1) : WeightedBinaryCH q D := by
  have ne : {k : ℕ | ∃ F : Finset (Fin n), F.card = k ∧ HasSinks D Fᶜ}.Nonempty := by
    refine ⟨_,univ,rfl,fun S hs he => ?_⟩
    obtain ⟨x,hx⟩ := he
    exact (mem_compl.mp (hs hx) (mem_univ _)).elim
  obtain ⟨F,eq,dag⟩ := Nat.sInf_mem ne
  have le : F.card ≤ 1 := eq.le.trans h
  have ex : ∃ r : Fin n, ∀ z ∈ F, z = r := by
    rcases F.eq_empty_or_nonempty with he | ⟨r,hr⟩
    · exact ⟨⟨0,hn⟩,by simp [he]⟩
    exact ⟨r,fun _ hz => card_le_one_iff.mp le hz hr⟩
  obtain ⟨r,hr⟩ := ex
  apply forward_weightedCH (t := r) (B := univ.erase r) (notMem_erase _ _)
  · intro i hi hq x w
    exact mem_erase.mpr ⟨fun e => hf ⟨i,hi,Nat.le_of_lt_succ hq,r,e ▸ w⟩,mem_univ _⟩
  intro S hs he
  exact dag S (fun z hz => mem_compl.mpr fun a => (mem_erase.mp (hs hz)).1 (hr z a)) he

end DATG.Capstone.Dichromatic
