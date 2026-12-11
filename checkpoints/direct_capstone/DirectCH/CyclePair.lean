import checkpoints.direct_capstone.DirectCH.CyclePartition
import checkpoints.direct_capstone.DirectCH.CrossRigidity
import checkpoints.direct_capstone.DirectCH.BoundaryChains

/-! # A pair of disjoint shortest cycles at order 2q + 2

At this order two disjoint cycles of length q + 1 use all vertices.
Both antichains then give switches in the two contact matrices.
The lower bound on degree excess forces equality in at least one of
the directed counts.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleContacts
variable {q m : ℕ} {V : Type*} [Fintype V] {D : V → V → Prop}

/-- Two disjoint cycles occupying all vertices. -/
structure Cover (D : V → V → Prop) (q : ℕ) where
  A : Fin (q + 1) → V
  B : Fin (q + 1) → V
  ringA : Ring D A
  ringB : Ring D B
  disj : ∀ i j, A i ≠ B j
  onto : ∀ x, (∃ i, x = A i) ∨ ∃ j, x = B j

namespace Cover
variable (C : Cover D q)

omit [Fintype V] in
def swap : Cover D q :=
  ⟨C.B, C.A, C.ringB, C.ringA, fun _ _ => (C.disj _ _).symm, fun x => (C.onto x).symm⟩

def of_order (hf : IsQFree D q) (hm : Fintype.card V = 2 * q + 2)
    (A B : Fin (q + 1) → V) (ha : Ring D A) (hb : Ring D B)
    (h : ∀ i j, A i ≠ B j) : Cover D q := by
  refine ⟨A, B, ha, hb, h, ?_⟩
  let f := Sum.elim A B
  have inj : Function.Injective f := by
    rintro (i | i) (j | j) eq
    · exact congrArg Sum.inl (ha.inj hf eq)
    · exact (h i j eq).elim
    · exact (h j i (Eq.symm eq)).elim
    · exact congrArg Sum.inr (hb.inj hf eq)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [Fintype.card_sum, Fintype.card_fin, hm]; omega⟩
  intro x
  obtain ⟨i | j, e⟩ := bij.2 x
  · exact Or.inl ⟨i, e.symm⟩
  exact Or.inr ⟨j, e.symm⟩

def rows (hf : IsQFree D q) : (Fin (q + 1) ⊕ Fin (q + 1)) ≃ V :=
  Equiv.ofBijective (Sum.elim C.A C.B) (by
    constructor
    · rintro (i | i) (j | j) eq
      · exact congrArg Sum.inl (C.ringA.inj hf eq)
      · exact (C.disj i j eq).elim
      · exact (C.disj j i (Eq.symm eq)).elim
      · exact congrArg Sum.inr (C.ringB.inj hf eq)
    intro x
    rcases C.onto x with ⟨i, e⟩ | ⟨i, e⟩
    · exact ⟨.inl i, e.symm⟩
    exact ⟨.inr i, e.symm⟩)

def cols (hf : IsQFree D q) : (Fin (q + 1) ⊕ Fin (q + 1)) ≃ V :=
  (Equiv.sumCongr (Equiv.addRight 1) (Equiv.addRight 1)).trans (C.rows hf)

lemma sum_rows (hf : IsQFree D q) (f : V → ℕ) :
    ∑ x, f x = (∑ i, f (C.A i)) + ∑ i, f (C.B i) := by
  rw [← Fintype.sum_equiv (C.rows hf) (fun i => f (C.rows hf i)) f (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

lemma sum_cols (hf : IsQFree D q) (f : V → ℕ) :
    ∑ x, f x = (∑ i, f (C.A (i + 1))) + ∑ i, f (C.B (i + 1)) := by
  rw [← Fintype.sum_equiv (C.cols hf) (fun i => f (C.cols hf i)) f (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

omit [Fintype V] in
def table (hq : 3 ≤ q) (hf : IsQFree D q) (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z) :
    Pattern q where
  L := contact D C.A C.B
  M := contact D C.B C.A
  sep := cross_dist hq hf C.ringA C.ringB
  left := fun {i j} => opposite hq hf C.ringA C.ringB C.disj C.onto sep i j
  right := fun {i j} => opposite hq hf C.ringB C.ringA C.swap.disj C.swap.onto sep j i

omit [Fintype V] in
lemma back (hq : 3 ≤ q) (hf : IsQFree D q)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (i j) (e : contact D C.A C.B i j) : ∃ k, contact D C.B C.A k i ∧ k ≠ j := by
  obtain ⟨z, hz, no⟩ := rev _ _ (C.disj (i + 1) (j + 1))
  rcases C.onto z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have eq := C.ringA.chordless hq hf hz
    rw [eq] at no
    exact (no e).elim
  exact ⟨k, hz, by rintro rfl; exact no (C.ringB _)⟩

omit [Fintype V] in
lemma incoming (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y) :
    (C.table hq hf sep).Incoming := ⟨C.back hq hf rev, C.swap.back hq hf rev⟩

variable [DecidableRel D]

lemma count_out (hq : 3 ≤ q) (hf : IsQFree D q) (i) :
    (outN D (C.A i)).card = 1 + (univ.filter (contact D C.A C.B i)).card := by
  have inner : univ.filter (contact D C.A C.A i) = {i} := by
    ext j
    simp only [mem_filter, contact, mem_univ, true_and, mem_singleton]
    exact ⟨fun e => (C.ringA.chordless hq hf e).symm, by rintro rfl; exact C.ringA _⟩
  have h := C.sum_cols hf (fun x => if D (C.A i) x then 1 else 0)
  rw [outN, card_filter, h, ← card_filter, ← card_filter]
  change (univ.filter (contact D C.A C.A i)).card + _ = _
  rw [inner, card_singleton]
  rfl

lemma count_edges (hq : 3 ≤ q) (hf : IsQFree D q) :
    (∑ x, (outN D x).card) = 2 * q + 2 + arcCount D C.A C.B + arcCount D C.B C.A := by
  rw [C.sum_rows hf]
  have b (i) : (outN D (C.B i)).card = 1 + (univ.filter (contact D C.B C.A i)).card :=
    C.swap.count_out hq hf i
  simp only [C.count_out hq hf, b, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, arcCount]
  omega

end Cover

open Pattern

/-- In a q-free digraph with both antichains, a spanning pair at
q ≥ 5 has at most 4q+5 arcs. Equality implies minimum outdegree two. -/
theorem two_cycle_count [DecidableRel D] (hq : 5 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y) (C : Cover D q) :
    (∑ x, (outN D x).card) ≤ 4 * q + 5 ∧
      (4 * q + 5 ≤ ∑ x, (outN D x).card → ∀ x, 2 ≤ (outN D x).card) := by
  have h3 : 3 ≤ q := by omega
  let P := C.table h3 hf sep
  let _ : DecidableRel P.L := instDecContact D C.A C.B
  let _ : DecidableRel P.M := instDecContact D C.B C.A
  obtain ⟨top, both⟩ := Pattern.combined_count (P := P) hq (C.incoming h3 hf sep rev)
  have count : (∑ x, (outN D x).card) =
      2 * q + 2 + Pattern.count P.L + Pattern.count P.M := C.count_edges h3 hf
  refine ⟨by omega, fun h x => ?_⟩
  obtain ⟨a, b⟩ := both (by omega)
  rcases C.onto x with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨j, e⟩ := a i
    exact one_lt_card.mpr ⟨_, mem_outN.mpr (C.ringA i), _, mem_outN.mpr e, C.disj _ _⟩
  · obtain ⟨i, e⟩ := b j
    exact one_lt_card.mpr ⟨_, mem_outN.mpr (C.ringB j), _, mem_outN.mpr e, (C.disj _ _).symm⟩

end CycleContacts
open CycleContacts

namespace PurePSDCriticalObstruction

variable {q m : ℕ} (P : PurePSDCriticalObstruction q m)

/-- Lower bound on the actual number of directed edges at order 2q+2.
If every vertex branches, the lower bound increases by one. -/
theorem pair_order_edges (hm : m = 2 * q + 2) :
    let _ := P.decAdj
    4 * q + 5 ≤ ∑ x, (outN P.adj x).card ∧
    ((∀ x, 2 ≤ (outN P.adj x).card) → 4 * q + 6 ≤ ∑ x, (outN P.adj x).card) := by
  let _ := P.decAdj
  dsimp only
  let d (x) := (outN P.adj x).card
  have eq (x) : d x + (if d x ≤ 1 then 1 else 0) = 2 + (d x - 2) := by
    have h : 0 < d x := card_pos.mpr (P.outN_nonempty x)
    split <;> omega
  have total := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
  simp only [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, d] at total
  obtain ⟨e, e'⟩ := P.edge_excess_bound
  refine ⟨by omega, fun h => ?_⟩
  have empty : (univ.filter fun x => (outN P.adj x).card ≤ 1) = ∅ := by
    ext x
    simp
    exact h x
  rw [empty, card_empty] at total
  omega

/-- Two disjoint shortest cycles are impossible in a critical obstruction
at order 2q+2, for every q ≥ 5. -/
theorem no_disjoint_large (hq : 5 ≤ q) (hm : m = 2 * q + 2)
    (A B : Fin (q + 1) → Fin m) (ha : Ring P.adj A) (hb : Ring P.adj B)
    (apart : ∀ i j, A i ≠ B j) : False := by
  let _ := P.decAdj
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  let C := Cover.of_order P.hfree (by simpa using hm) A B ha hb apart
  obtain ⟨cap, active⟩ := two_cycle_count hq P.hfree sep rev C
  obtain ⟨lower, strict⟩ := P.pair_order_edges hm
  have := strict (active lower)
  omega

end PurePSDCriticalObstruction

end
end LeanCH.DirectCapstone
