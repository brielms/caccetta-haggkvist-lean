import checkpoints.direct_capstone.DirectCH.CycleExterior

/-! # Cross-arcs between two shortest cycles

Index each cycle by the tail of its distinguished cycle edge. Thus an
entry L i j joins the first tail i to the second head j+1. Only the
inequality from a return using two crossing arcs is needed for the
uniqueness lemma below.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

namespace CycleContacts
variable {q : ℕ}

/-- Local conditions on a pair of cycles. A cross-arc into a cycle
head requires another way out of the corresponding tail. -/
structure Pattern (q : ℕ) where
  L : Fin (q + 1) → Fin (q + 1) → Prop
  M : Fin (q + 1) → Fin (q + 1) → Prop
  sep : ∀ {i j k l}, L i j → M k l → i ≠ l → (j - k).val ≤ (i - l).val
  left : ∀ {i j}, L i j → ∃ k, M j k ∧ k ≠ i
  right : ∀ {i j}, M j i → ∃ k, L i k ∧ k ≠ j

variable {i j k l : Fin (q + 1)}

lemma dist (i j : Fin (q + 1)) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else i.val + (q + 1) - j.val := by
  have e := Fin.intCast_val_sub_eq_sub_add_ite i j
  split_ifs at * <;> omega

lemma unit (hq : 3 ≤ q) : (1 : Fin (q + 1)).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

lemma next_val (hq : 3 ≤ q) (i : Fin (q + 1)) :
    (i + 1).val = if i.val < q then i.val + 1 else 0 := by
  rw [Fin.val_add_eq_ite, unit hq]
  split_ifs <;> omega

namespace Pattern

/-- Red and blue are interchangeable. -/
def flip (P : Pattern q) : Pattern q where
  L := P.M
  M := P.L
  sep := by
    intro i j k l h m ne
    by_cases eq : k = j
    · simp [eq]
    have := P.sep m h eq
    rw [dist, dist] at this ⊢
    split_ifs at * <;> omega
  left := P.right
  right := P.left

/-- Rotate the two cycles independently. -/
def shift (P : Pattern q) (a b : Fin (q + 1)) : Pattern q where
  L i j := P.L (a + i) (b + j)
  M j i := P.M (b + j) (a + i)
  sep := by
    intro i j k l h m ne
    simpa using P.sep h m (fun e => ne (add_left_cancel e))
  left := by
    intro i j h
    obtain ⟨k, hk, ne⟩ := P.left h
    exact ⟨k - a, by rwa [add_sub_cancel], fun e => ne (by rw [← e, add_sub_cancel])⟩
  right := by
    intro i j h
    obtain ⟨k, hk, ne⟩ := P.right h
    exact ⟨k - b, by rwa [add_sub_cancel], fun e => ne (by rw [← e, add_sub_cancel])⟩

/-- A row uses every available position between the contact at the
earlier tail p and the current tail i. -/
def Full (P : Pattern q) (i j p : Fin (q + 1)) : Prop :=
  P.M j p ∧ i ≠ p ∧ ∀ u : Fin (q + 1), u.val ≤ (i - p).val → P.L i (j + u)

lemma Full.shift {P : Pattern q} {p : Fin (q + 1)} (h : P.Full i j p)
    (a b : Fin (q + 1)) : (P.shift a b).Full (i - a) (j - b) (p - a) := by
  refine ⟨?_, fun e => h.2.1 (by simpa using congrArg (fun x => x + a) e), ?_⟩
  · simpa [Pattern.shift] using h.1
  intro u hu
  simpa [Pattern.shift, ← add_assoc] using h.2.2 u (by simpa using hu)

lemma Full.first {P : Pattern q} {p : Fin (q + 1)} (h : P.Full i j p) : P.L i j := by
  simpa using h.2.2 0 (Nat.zero_le _)

lemma Full.second (hq : 3 ≤ q) {P : Pattern q} {p : Fin (q + 1)} (h : P.Full i j p) :
    P.L i (j + 1) := by
  apply h.2.2
  rw [unit hq]
  have hn : i - p ≠ 0 := sub_ne_zero.mpr h.2.1
  have hz := Fin.val_zero (n := q + 1)
  omega

/-- Two consecutive contacts force a shifted contact back. -/
lemma consecutive (P : Pattern q) (hq : 3 ≤ q) (h : P.L i j) (h' : P.L i (j + 1)) :
    P.M (j + 1) (i + 1) := by
  obtain ⟨k, hk, ne⟩ := P.left h'
  have e : j ≠ j + 1 := by have := next_val hq j; split at this <;> omega
  have d := P.flip.sep hk h e.symm
  rw [add_sub_cancel_left, unit hq] at d
  have e' : k - i ≠ 0 := sub_ne_zero.mpr ne
  have hz := Fin.val_zero (n := q + 1)
  have he : k - i = 1 := by apply Fin.ext; rw [unit hq]; omega
  rw [show i + 1 = k by rw [← he, add_sub_cancel]]
  exact hk

private lemma normal_unique (P : Pattern q) (hq : 3 ≤ q)
    {p h z : Fin (q + 1)} (hA : P.Full 0 0 p) (hB : P.Full i z h) (hi : 2 ≤ i.val) : False := by
  let a : Fin (q + 1) := ⟨2, by omega⟩
  let b : Fin (q + 1) := ⟨3, by omega⟩
  have va : a.val = 2 := rfl
  have vb : b.val = 3 := rfl
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit hq
  have e12 : (1 : Fin (q + 1)) + 1 = a := by
    apply Fin.ext; rw [next_val hq]; split <;> omega
  have e23 : a + 1 = b := by
    apply Fin.ext; rw [next_val hq]; split <;> omega
  have first : P.L 0 1 := by simpa using hA.second hq
  have m1 : P.M 1 1 := by simpa using P.consecutive hq hA.first (hA.second hq)
  have triangle (w : Fin (q + 1)) (e : P.L i w) : 1 ≤ w.val ∧ w.val ≤ i.val := by
    have d := P.sep e m1 (by omega)
    rw [dist, dist] at d
    split_ifs at d <;> omega
  obtain ⟨hz, hzi⟩ := triangle z hB.first
  have range : (i - h).val + z.val ≤ i.val := by
    by_contra! large
    let u : Fin (q + 1) := ⟨i.val + 1 - z.val, by omega⟩
    have vu : u.val = i.val + 1 - z.val := rfl
    obtain ⟨lo, up⟩ := triangle _ (hB.2.2 u (by omega))
    rw [Fin.val_add_eq_ite] at lo up
    split_ifs at lo up <;> omega
  have hzh : z.val ≤ h.val := by rw [dist] at range; split_ifs at range <;> omega
  have z1 : z = 1 := by
    have d := P.flip.sep hB.1 first
    by_contra ne
    specialize d ne
    rw [dist, dist] at d
    split_ifs at d <;> omega
  subst z
  have hp1 : h = 1 := by
    have d := P.flip.sep hB.1 hA.first (by omega)
    rw [dist, dist] at d
    split_ifs at d <;> omega
  subst h
  have la : P.L i a := e12 ▸ hB.second hq
  have ma := P.consecutive hq hB.first (hB.second hq)
  rw [e12] at ma
  have imax : i.val = q := by
    have d := P.flip.sep ma first (by omega)
    rw [dist, dist, next_val hq] at d
    split_ifs at d <;> omega
  have iz : i + 1 = 0 := by
    apply Fin.ext; rw [next_val hq]; split <;> omega
  rw [iz] at ma
  have lb : P.L i b := by
    rw [← e23, add_comm]
    apply hB.2.2
    rw [dist]
    split <;> omega
  have mb := P.consecutive hq la (show P.L i (a + 1) from e23.symm ▸ lb)
  rw [e23, iz] at mb
  have pv : p.val = q := by
    by_contra ne
    have ha : P.L 0 a := by
      have := hA.2.2 a (by
        rw [dist]; have hn := hA.2.1; split <;> omega)
      simpa using this
    have m2 := P.consecutive hq first (show P.L 0 (1 + 1) from e12.symm ▸ ha)
    rw [e12, zero_add] at m2
    have e := P.sep hB.first m2 (by omega)
    rw [dist, dist] at e
    split_ifs at e <;> omega
  obtain ⟨w, hw, _⟩ := P.right m1
  have d0 := P.sep hw hA.1 (by omega)
  have da := P.sep hw ma (by omega)
  have db := P.sep hw mb (by omega)
  rw [dist, dist] at d0 da db
  split_ifs at d0 da db <;> omega

/-- At most one tail of the first cycle can fill its entire interval.
Interchanging cycles gives the same statement on the other side. -/
theorem full_unique (P : Pattern q) (hq : 3 ≤ q)
    {i j p l z h : Fin (q + 1)} (hA : P.Full i j p) (hB : P.Full l z h) : i = l := by
  by_contra ne
  have turn {x y a b c d : Fin (q + 1)}
      (e : P.Full x a b) (e' : P.Full y c d) (far : 2 ≤ (y - x).val) : False := by
    have at0 := e.shift x a
    rw [sub_self, sub_self] at at0
    exact normal_unique _ hq at0 (e'.shift x a) far
  by_cases far : 2 ≤ (l - i).val
  · exact turn hA hB far
  apply turn hB hA
  rw [dist] at far ⊢
  split_ifs at far ⊢ <;> omega

/-- The interval cap at a previous arrival. If the cap is exceeded
by even one unit, every offset occurs. -/
theorem row_cap (P : Pattern q) [DecidableRel P.L]
    {i j p : Fin (q + 1)} [Decidable (P.Full i j p)] (h : P.M j p) (ne : i ≠ p) :
    (univ.filter fun k => P.L i k).card ≤
      (i - p).val + if P.Full i j p then 1 else 0 := by
  classical
  let S := univ.filter fun k => P.L i k
  let T := S.image (fun k => (k - j).val)
  have size : T.card = S.card := card_image_of_injOn (by
    intro x _ y _ eq
    have he : x - j = y - j := Fin.ext eq
    simpa using congrArg (fun a => a + j) he)
  have sub : T ⊆ range ((i - p).val + 1) := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.lt_succ_of_le (P.sep (mem_filter.mp hk).2 h ne))
  by_cases full : P.Full i j p
  · have H := card_le_card sub
    rw [size, card_range] at H
    simpa only [ite_eq_left full] using H
  have proper : T ⊂ range ((i - p).val + 1) := by
    refine ⟨sub, fun incl => full ⟨h, ne, ?_⟩⟩
    intro u hu
    obtain ⟨k, hk, eq⟩ := mem_image.mp (incl (mem_range.mpr (Nat.lt_succ_of_le hu)))
    have e : k - j = u := Fin.ext eq
    rw [← e, add_sub_cancel]
    exact (mem_filter.mp hk).2
  have H := card_lt_card proper
  rw [size, card_range] at H
  simp only [ite_eq_right full, add_zero]
  exact Nat.le_of_lt_succ H

private lemma sum_dist (S : Finset (Fin (q + 1))) (p : Fin (q + 1) → Fin (q + 1))
    (min : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i - p i).val ≤ (i - j).val) :
    (∑ i ∈ S, (i - p i).val) ≤ q + 1 := by
  classical
  let T := fun i : Fin (q + 1) => univ.filter fun u => (i - u).val < (i - p i).val
  have size (i) : (T i).card = (i - p i).val := by
    rw [← card_range (i - p i).val]
    apply card_bij (fun u _ => (i - u).val)
    · exact fun u hu => mem_range.mpr (mem_filter.mp hu).2
    · intro x _ y _ h
      have e : i - x = i - y := Fin.ext h
      exact sub_right_inj.mp e
    · intro k hk
      have h := mem_range.mp hk
      let w : Fin (q + 1) := ⟨k, by omega⟩
      refine ⟨i - w, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [sub_sub_cancel]; exact h
      · rw [sub_sub_cancel]
  have disj : (S : Set (Fin (q + 1))).PairwiseDisjoint T := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro u hu hv
    have lt := (mem_filter.mp hu).2.trans_le (min i hi j hj ne)
    have lt' := (mem_filter.mp hv).2.trans_le (min j hj i hi (Ne.symm ne))
    rw [show i - j = i - u - (j - u) by abel, dist (i - u) (j - u)] at lt
    rw [show j - i = j - u - (i - u) by abel, dist (j - u) (i - u)] at lt'
    split_ifs at lt lt' <;> omega
  have h := card_le_univ (S.biUnion T)
  rw [card_biUnion disj, Fintype.card_fin] at h
  simpa only [size] using h

/-- If the directed count reaches the upper bound, one interval is full,
and every other active row pays for its entire preceding gap. -/
theorem ledger (P : Pattern q) [DecidableRel P.L] (hq : 3 ≤ q)
    (active : ∀ i, (∃ j, P.L i j) → ∃ k, P.M k i) :
    (∑ i, (univ.filter (P.L i)).card) ≤ q + 2 ∧
    ((∑ i, (univ.filter (P.L i)).card) = q + 2 →
      (∃ i j p, P.Full i j p ∧
        ∀ k, (∃ x, P.L k x) → i ≠ k → (i - p).val ≤ (i - k).val) ∧
      ∀ i, (∃ x, P.L i x) → ∃ p, i ≠ p ∧ (∃ j, P.M j p) ∧
        (∀ k, (∃ x, P.L k x) → i ≠ k → (i - p).val ≤ (i - k).val) ∧
        (i - p).val ≤ (univ.filter (P.L i)).card) := by
  classical
  let S : Finset (Fin (q + 1)) := univ.filter fun i => ∃ j, P.L i j
  have pick (i : Fin (q + 1)) : ∃ p j, i ∈ S →
      P.M j p ∧ i ≠ p ∧ ∀ u ∈ S, i ≠ u → (i - p).val ≤ (i - u).val := by
    by_cases hi : i ∈ S
    · obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
      obtain ⟨k, hk, hki⟩ := P.left hj
      obtain ⟨w, hw, _⟩ := P.right hk
      have he : (S.erase i).Nonempty :=
        ⟨k, mem_erase.mpr ⟨hki, mem_filter.mpr ⟨mem_univ _, w, hw⟩⟩⟩
      obtain ⟨p, hp, near⟩ := exists_min_image (S.erase i) (fun u => (i - u).val) he
      obtain ⟨ne, h⟩ := mem_erase.mp hp
      obtain ⟨a, ha⟩ := active p (mem_filter.mp h).2
      exact ⟨p, a, fun _ => ⟨ha, ne.symm, fun u hu hne => near u
        (mem_erase.mpr ⟨hne.symm, hu⟩)⟩⟩
    exact ⟨i, i, fun h => (hi h).elim⟩
  choose p j spec using pick
  let F := fun i => P.Full i (j i) (p i)
  have budget := sum_dist S p (fun i hi => (spec i hi).2.2)
  let cost := fun i => (univ.filter (P.L i)).card
  let add := fun i => if F i then 1 else 0
  let cap := fun i => (i - p i).val + add i
  have same : (∑ i, (univ.filter (P.L i)).card) = ∑ i ∈ S, cost i := by
    symm
    apply sum_subset (subset_univ S)
    intro i _ hn
    unfold cost
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun u hu => hn (mem_filter.mpr ⟨mem_univ _, u, (mem_filter.mp hu).2⟩)
  have all (i) (hi : i ∈ S) : cost i ≤ cap i :=
    P.row_cap (spec i hi).1 (spec i hi).2.1
  have one : (∑ i ∈ S, add i) ≤ 1 := by
    unfold add
    rw [← card_filter]
    exact card_le_one.mpr fun i hi k hk =>
      P.full_unique hq (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have limit : (∑ i ∈ S, cap i) ≤ q + 2 := by
    unfold cap
    rw [sum_add_distrib]
    omega
  rw [same]
  refine ⟨(sum_le_sum all).trans limit, fun eq => ?_⟩
  have paid (i) (hi : i ∈ S) : cost i = cap i := by
    by_contra ne
    have lt := sum_lt_sum all ⟨i, hi, lt_of_le_of_ne (all i hi) ne⟩
    omega
  have near (i) (hi : i ∈ S) (k) (hk : ∃ x, P.L k x) (ne : i ≠ k) :=
    (spec i hi).2.2 k (mem_filter.mpr ⟨mem_univ _, hk⟩) ne
  constructor
  · have pos : 0 < ∑ i ∈ S, add i := by
      have e : (∑ i ∈ S, cost i) = ∑ i ∈ S, ((i - p i).val + add i) := sum_congr rfl paid
      rw [sum_add_distrib, eq] at e
      omega
    obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    have full : F i := by by_contra no; simp [add, no] at h
    exact ⟨i, j i, p i, full, near i hi⟩
  · intro i h
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
    refine ⟨p i, (spec i hi).2.1, ⟨j i, (spec i hi).1⟩, near i hi, ?_⟩
    change _ ≤ cost i
    rw [paid i hi]
    exact Nat.le_add_right _ _

/-- At most q + 2 arcs go in one direction between two cycles of
length q + 1. Charge each active tail the distance from the preceding
active tail. At most one of these charges needs an extra unit. -/
theorem cross_count (P : Pattern q) [DecidableRel P.L] (hq : 3 ≤ q)
    (active : ∀ i, (∃ j, P.L i j) → ∃ k, P.M k i) :
    (∑ i, (univ.filter fun j => P.L i j).card) ≤ q + 2 := by
  exact (P.ledger hq active).1

theorem preceding (P : Pattern q) [DecidableRel P.L] (hq : 3 ≤ q)
    (active : ∀ i, (∃ j, P.L i j) → ∃ k, P.M k i)
    (total : (∑ i, (univ.filter (P.L i)).card) = q + 2)
    (h0 : ∃ x, P.L 0 x) (i : Fin (q + 1)) (ne : i ≠ 0) (hi : ∃ x, P.L i x) :
    ∃ p : Fin (q + 1), p.val < i.val ∧ (∃ j, P.M j p) ∧
      (∀ k : Fin (q + 1), p.val < k.val → k.val < i.val → ¬ ∃ x, P.L k x) ∧
      i.val - p.val ≤ (univ.filter (P.L i)).card := by
  obtain ⟨p, hne, e, near, bound⟩ := ((P.ledger hq active).2 total).2 i hi
  have low := near 0 h0 ne
  rw [sub_zero, dist] at low
  have lp : p.val < i.val := by split at low <;> omega
  rw [dist, ite_eq_left lp.le] at bound
  refine ⟨p, lp, e, fun k l h hact => ?_, bound⟩
  have := near k hact (by omega)
  rw [dist, dist] at this
  split_ifs at this <;> omega

end Pattern

variable {V : Type*} {D : V → V → Prop} {A B : Fin (q + 1) → V}

/-- A directed cycle indexed by its tail positions. -/
def Ring (D : V → V → Prop) (A : Fin (q + 1) → V) : Prop :=
  ∀ i, D (A i) (A (i + 1))

/-- Entry (i,j) uses the head at j+1 on the other cycle. -/
def contact (D : V → V → Prop) (A B : Fin (q + 1) → V) (i j : Fin (q + 1)) : Prop :=
  D (A i) (B (j + 1))

instance instDecContact (D : V → V → Prop) [DecidableRel D] (A B : Fin (q + 1) → V) :
    DecidableRel (contact D A B) := fun i j => inferInstanceAs (Decidable (D (A i) (B (j + 1))))

lemma Ring.walk (h : Ring D A) (i j : Fin (q + 1)) :
    hasWalk D (j - i).val (A i) (A j) := by
  have step (d : ℕ) (x : Fin (q + 1)) (hd : x.val = d) :
      hasWalk D d (A i) (A (i + x)) := by
    induction d generalizing x with
    | zero =>
      have hx : x = 0 := Fin.ext hd
      rw [hx, add_zero]; rfl
    | succ d ih =>
      let y : Fin (q + 1) := ⟨d, by omega⟩
      have hx : x = y + 1 := by
        apply Fin.ext
        rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
        have hy : y.val = d := rfl
        split <;> omega
      rw [hx, ← add_assoc]
      exact hasWalk_append (ih y rfl) (show hasWalk D 1 (A (i + y)) _ from ⟨_, h _, rfl⟩)
  simpa only [add_sub_cancel] using step _ (j - i) rfl

lemma Ring.advance (h : Ring D A) (hq : 3 ≤ q) {i j : Fin (q + 1)} (ne : i ≠ j) :
    hasWalk D ((j - i).val - 1) (A (i + 1)) (A j) := by
  have w := h.walk (i + 1) j
  have e : (j - (i + 1)).val = (j - i).val - 1 := by
    rw [dist, dist, next_val hq]
    split_ifs <;> omega
  rwa [e] at w

lemma Ring.inj (h : Ring D A) (hf : IsQFree D q) : Function.Injective A := by
  intro i j he
  by_contra ne
  have w := h.walk i j
  rw [he] at w
  exact hf _ (by rw [dist]; split <;> omega) (by omega) _ w

lemma Ring.chordless (h : Ring D A) (hq : 3 ≤ q) (hf : IsQFree D q)
    (e : D (A i) (A (j + 1))) : i = j := by
  by_contra ne
  have w := h.advance hq (Ne.symm ne)
  have le : (i - j).val - 1 + 1 ≤ q := by rw [dist]; split <;> omega
  exact hf _ (by omega) le (A i) ⟨_, e, w⟩

/-- A return using the two crossing arcs and the intervening segments
of the two cycles gives a one-sided inequality on modular distances. -/
theorem cross_dist (hq : 3 ≤ q) (hf : IsQFree D q) (ha : Ring D A) (hb : Ring D B)
    (e : contact D A B i j) (f : contact D B A k l) (ne : i ≠ l) :
    (j - k).val ≤ (i - l).val := by
  by_contra! bad
  have nj : j ≠ k := by intro h; rw [h, sub_self, Fin.val_zero] at bad; omega
  have w₁ := ha.advance hq (Ne.symm ne)
  have w₂ := hb.advance hq nj
  have left : hasWalk D ((k - j).val - 1 + 1) (A i) (B k) := ⟨_, e, w₂⟩
  have right : hasWalk D ((i - l).val - 1 + 1) (B k) (A i) := ⟨_, f, w₁⟩
  have hpos : 1 ≤ (i - l).val := by rw [dist]; split <;> omega
  have rev : (k - j).val + (j - k).val = q + 1 := by
    rw [dist, dist]; split_ifs <;> omega
  have hk : 1 ≤ (k - j).val := by rw [dist]; split <;> omega
  exact hf _ (by omega) (by omega) _ (hasWalk_append left right)

/-- If a pair of cycles carries both neighborhood antichains, it has
at most q+2 cross-arcs in each direction. Extra vertices are allowed. -/
theorem count_between_cycles (hq : 3 ≤ q) (hf : IsQFree D q)
    (ha : Ring D A) (hb : Ring D B)
    (outA : ∀ i j, contact D A B i j → ∃ k, contact D B A j k ∧ k ≠ i)
    (outB : ∀ i j, contact D B A j i → ∃ k, contact D A B i k ∧ k ≠ j)
    (inA : ∀ i j, contact D A B i j → ∃ k, contact D B A k i)
    [DecidableRel D] :
    (∑ i, (univ.filter fun j => contact D A B i j).card) ≤ q + 2 := by
  let P : Pattern q := ⟨contact D A B, contact D B A, cross_dist hq hf ha hb, fun {_ _} => outA _ _,
    fun {_ _} => outB _ _⟩
  let _ : DecidableRel P.L := inferInstanceAs (DecidableRel (contact D A B))
  apply P.cross_count hq
  rintro i ⟨j, h⟩
  exact inA i j h

/-- If the two cycles cover the graph, the antichain on outgoing
neighborhoods supplies the required switch to the other cycle. -/
theorem opposite (hq : 3 ≤ q) (hf : IsQFree D q)
    (ha : Ring D A) (hb : Ring D B)
    (apart : ∀ i j, A i ≠ B j) (cover : ∀ x, (∃ i, x = A i) ∨ (∃ j, x = B j))
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (i j : Fin (q + 1)) (h : contact D A B i j) :
    ∃ k, contact D B A j k ∧ k ≠ i := by
  obtain ⟨z, hz, no⟩ := sep _ _ (apart i j).symm
  rcases cover z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k - 1, ?_, ?_⟩
    · simpa only [contact, sub_add_cancel] using hz
    · intro e
      have eq : k = i + 1 := sub_eq_iff_eq_add.mp e
      have hh : D (A i) (A k) := by
        rw [eq]
        exact ha i
      exact no hh
  · have e := hb.chordless hq hf (i := j) (j := k - 1) (by rwa [sub_add_cancel])
    rw [show k = j + 1 from (sub_eq_iff_eq_add.mp e.symm)] at no
    exact (no h).elim

theorem opposite_in (hq : 3 ≤ q) (hf : IsQFree D q)
    (ha : Ring D A) (apart : ∀ i j, A i ≠ B j)
    (cover : ∀ x, (∃ i, x = A i) ∨ (∃ j, x = B j))
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (i j : Fin (q + 1)) (h : contact D A B i j) :
    ∃ k, contact D B A k i := by
  obtain ⟨z, hz, no⟩ := rev _ _ (apart (i + 1) (j + 1))
  rcases cover z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have e := ha.chordless hq hf hz
    rw [e] at no
    exact (no h).elim
  exact ⟨k, hz⟩

end CycleContacts
end
end LeanCH.DirectCapstone
