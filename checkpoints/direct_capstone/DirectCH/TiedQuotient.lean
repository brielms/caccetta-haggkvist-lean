import checkpoints.direct_capstone.DirectCH.TiedPrime

/-! # Equality and expansion survive quotienting

A class has its full mass on the quotient. The expansion bound on an
incoming subset pulls back to the union of its classes. This gives one
inequality in the balance equation. A reversed Seymour witness inside
each individual class gives the other inequality.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G]

/-- A prime 3-free equality instance of the expanding probability law.
All prices are strictly positive. -/
structure PrimeTie (G : U → U → Prop) [DecidableRel G] (w : U → ℝ) : Prop where
  many : 2 ≤ Fintype.card U
  free : IsQFree G 3
  prime : Prime G
  strong : StronglyConnected G
  paths : ∀ i j, i ≠ j → ¬G i j → ¬G j i → ∃ k, G i k ∧ G k j
  squares : ∀ i j, G i j → ∃ k l, G j k ∧ G k l ∧ G l i
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  expand : Expanding G w
  tie : ∀ i, w i + outgoing G w i + 2 * incoming G w i = 1

namespace Representation

def piece (p : V → ℝ) (c : V → U) (a : U) := (active p).filter fun i => c i = a

def price (p : V → ℝ) (c : V → U) (a : U) := ∑ i ∈ piece p c a, p i

variable {c : V → U} (P : Representation D p G c) (C : Data D r p)

omit [DecidableEq V] [Fintype U] in
lemma price_sum (S : Finset U) :
    ∑ a ∈ S, price p c a = ∑ i ∈ (active p).filter (fun i => c i ∈ S), p i := by
  simp only [price, piece, sum_filter]
  rw [sum_comm]
  simp

include P C

omit [DecidableRel G] in
lemma price_pos (a : U) : 0 < price p c a := by
  obtain ⟨i, hi, e⟩ := P.onto a
  exact sum_pos' (fun k _ => C.dual.nn k)
    ⟨i, mem_filter.mpr ⟨hi, e⟩, mem_active.mp hi⟩

omit P [DecidableRel G] in
lemma price_total (c : V → U) : ∑ a, price p c a = 1 := by
  rw [price_sum]
  simpa using (C.supported p (fun _ e => e)).trans C.dual.total

theorem expansion : Expanding G (price p c) := by
  intro b S sub
  let T := (active p).filter fun j => c j ∈ S
  obtain ⟨i, hi, eq⟩ := P.onto b
  have ok : T ⊆ inN D i := by
    intro j hj
    obtain ⟨aj, sj⟩ := mem_filter.mp hj
    exact mem_inN.mpr (P.lift aj hi (by rw [eq]; exact mem_inN.mp (sub sj)))
  have pay := C.expand i T ok
  have cut : ∑ k ∈ freshParents D T, p k = ∑ k ∈ active p ∩ freshParents D T, p k := by
    symm
    apply sum_subset inter_subset_right
    intro k hk no
    exact le_antisymm (le_of_not_gt fun pos => no (mem_inter.mpr ⟨mem_active.mpr pos, hk⟩))
      (C.dual.nn k)
  have lift : active p ∩ freshParents D T ⊆
      (active p).filter (fun k => c k ∈ freshParents G S) := by
    intro k hk
    obtain ⟨ak, f⟩ := mem_inter.mp hk
    obtain ⟨miss, j, hj, e⟩ := mem_freshParents.mp f
    obtain ⟨aj, sj⟩ := mem_filter.mp hj
    have n : c k ∉ S := fun h => miss (mem_filter.mpr ⟨ak, h⟩)
    exact mem_filter.mpr ⟨ak, mem_freshParents.mpr ⟨n, c j, sj,
      (P.join k ak j aj (fun g => n (g.symm ▸ sj))).mp e⟩⟩
  rw [price_sum, price_sum]
  rw [cut] at pay
  exact pay.trans (sum_le_sum_of_subset_of_nonneg lift (fun _ _ _ => C.dual.nn _))

theorem balance (a : U) :
    price p c a + outgoing G (price p c) a + 2 * incoming G (price p c) a = 1 := by
  have h := (P.expansion C).dual P.free (fun z => (P.price_pos C z).le) (price_total C c)
  refine le_antisymm (sub_nonneg.mp (h.slack a)) ?_
  let S := piece p c a
  obtain ⟨b, hb, ab⟩ := P.onto a
  obtain ⟨i, hi, le⟩ := ActiveInterval.reverse_inside C S
    ⟨b, mem_filter.mpr ⟨hb, ab⟩⟩ (filter_subset _ _)
  obtain ⟨act, eq⟩ := mem_filter.mp hi
  change c i = a at eq
  have conn (x) (ax : x ∈ active p) (ne : c x ≠ a) :
      (D x i ↔ G (c x) a) ∧ (D i x ↔ G a (c x)) := by
    rw [← eq] at ne ⊢
    exact ⟨P.join x ax i act ne, P.join i act x ax ne.symm⟩
  have inside : p i + (∑ x ∈ children D S i, p x) +
      2 * (∑ x ∈ parents D S i, p x) ≤ price p c a := by
    have sum := split (S := S) C.free p i
    rw [ite_eq_left hi] at sum
    change _ ≤ ∑ x ∈ S, p x
    linarith only [sum, le]
  have ineq : incoming G (price p c) a + (∑ x ∈ parents D S i, p x) =
      incoming D p i := by
    rw [← C.in_active, incoming, price_sum]
    simp only [parents, S, piece, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases ne : c x = a
    · simp [mem_inN, ne, no_self P.free]
    simp [mem_inN, ne, (conn x hx ne).1]
  have outeq : outgoing G (price p c) a + (∑ x ∈ children D S i, p x) =
      outgoing D p i := by
    rw [← C.out_active, outgoing, price_sum]
    simp only [children, S, piece, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases ne : c x = a
    · simp [mem_outN, ne, no_self P.free]
    simp [mem_outN, ne, (conn x hx ne).2]
  linarith only [inside, ineq, outeq, C.balance i]

theorem prime_tie (prime : Prime G) : PrimeTie G (price p c) :=
  ⟨P.many, P.free, prime, P.strong C, fun _ _ => P.paths C,
    fun _ _ => P.bypass C, P.price_pos C, price_total C c, P.expansion C, P.balance C⟩

end Representation
/-- There is no restriction on the internal sizes before taking the
prime quotient. On the quotient we ask only for a cyclic labelling. -/
def TightInterval (G : U → U → Prop) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ b : U ≃ Label d, ∀ i j, G i j ↔ step (b i) (b j)

omit [DecidableEq V] [DecidableEq U] [DecidableRel D] [DecidableRel G] in
theorem Representation.cyclic {c : V → U} (P : Representation D p G c)
    (cycle : TightInterval G) :
    ∃ d : ℕ, 0 < d ∧ ∃ l : V → Label d, ActiveInterval D p l := by
  obtain ⟨d, hd, b, e⟩ := cycle
  refine ⟨d, hd, b ∘ c, fun a => ?_, fun i hi j hj ne => ?_⟩
  · obtain ⟨x, hx, lab⟩ := P.onto (b.symm a)
    exact ⟨x, hx, by simp [lab]⟩
  exact (P.join i hi j hj (fun h => ne (congrArg b h))).trans (e _ _)

def Exceptional : Prop :=
  ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (G : U → U → Prop)
    (_ : DecidableRel G) (w : U → ℝ), PrimeTie G w ∧ ¬ TightInterval G

private lemma descend (n : ℕ) :
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W] (E : W → W → Prop)
      [DecidableRel E] (s : ℕ), Fintype.card W = n → IsQFree E 3 → 0 < s →
      (∀ i, s ≤ (outN E i).card) → (∀ i, s ≤ (inN E i).card + 1) →
      Fintype.card W ≤ 3 * s → Exceptional.{u} := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ E _ s size free pos ho hi hn
    obtain ⟨w, C⟩ := data_exists free pos ho hi hn
    obtain ⟨I, _, _, Q, _, c, P, prime⟩ := C.prime_quotient
    by_cases cyc : TightInterval Q
    swap
    · exact ⟨I, inferInstance, inferInstance, Q, inferInstance, _, P.prime_tie C prime, cyc⟩
    obtain ⟨d, hd, l, active⟩ := P.cyclic cyc
    obtain ⟨f, onto, _, proj⟩ := ActiveInterval.project C active hd
    obtain ⟨a, t, ne, lt, ht, bound, out, inc, _⟩ := partition_descent free ho hi hn hd f onto proj
    let S := {x : W // f x = a}
    let _ : Nonempty S := ne
    exact ih _ (lt.trans_eq size) S (fun x y : S => E x y) t rfl
      (isQFree_subtype free (fun i => f i = a)) ht out inc bound

/-- A near-regular failure forces a prime equality support which is
not a tight interval. This is an implication, with no prime-case
classification assumed. -/
theorem exceptional_of_near_regular [Nonempty V] (free : IsQFree D 3) (hr : 0 < r)
    (out : ∀ i, r ≤ (outN D i).card) (inc : ∀ i, r ≤ (inN D i).card + 1)
    (bound : Fintype.card V ≤ 3 * r) : Exceptional.{u} :=
  descend _ V D r rfl free hr out inc bound

end
end LeanCH.DirectCapstone.TiedNeighborhoods

namespace LeanCH.DirectCapstone
open TiedNeighborhoods

theorem literal_CH3_near_regular_of_prime_classification
    (none : ¬ Exceptional.{0}) {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hi : ∀ i, r ≤ (inN (chAdj G n) i).card + 1) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  exact none (exceptional_of_near_regular free hr (ch_minOutdeg_to_finset_card hmin)
    hi (by simpa))

end LeanCH.DirectCapstone
