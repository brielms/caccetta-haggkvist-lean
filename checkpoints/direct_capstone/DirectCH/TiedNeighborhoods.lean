import checkpoints.direct_capstone.DirectCH.SeymourClones

/-! # Common predecessors at the near-regular bound

For n ≤ 3r, outdegrees at least r and indegrees at least r - 1, the
expanding law lives on the rows with equality in both degree bounds.
A nonneighbor of any such positive vertex has a two-step path from it
whose intermediate vertex still has positive mass.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset SeymourDeletion UnitLoads.Pressure
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}

def parents (D : V → V → Prop) [DecidableRel D] (S : Finset V) (v : V) : Finset V :=
  S.filter fun u => D u v

def children (D : V → V → Prop) [DecidableRel D] (S : Finset V) (v : V) : Finset V :=
  S.filter fun u => D v u

def missing (D : V → V → Prop) [DecidableRel D] (S : Finset V) (v : V) : Finset V :=
  S.filter fun u => u ≠ v ∧ ¬ D u v ∧ ¬ D v u

def active (p : V → ℝ) : Finset V := univ.filter fun i => 0 < p i

def Clique (D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i ≠ j → D i j ∨ D j i

/-- Each of the two neighborhoods inside the indicated set is a tournament. -/
def LocalTournaments (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Prop :=
  ∀ i ∈ S, Clique D (parents D S i) ∧ Clique D (children D S i)

/-- These are precisely the possible zero rows at order 3r. -/
def tied (D : V → V → Prop) [DecidableRel D] (r : ℕ) : Finset V :=
  univ.filter fun i => (outN D i).card = r ∧ (inN D i).card + 1 = r

omit [DecidableEq V] in
@[simp] lemma mem_active {i : V} : i ∈ active p ↔ 0 < p i := by simp [active]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma mem_parents {S : Finset V} {i j : V} :
    i ∈ parents D S j ↔ i ∈ S ∧ D i j := mem_filter

omit [Fintype V] [DecidableEq V] in
@[simp] lemma mem_children {S : Finset V} {i j : V} :
    i ∈ children D S j ↔ i ∈ S ∧ D j i := mem_filter

omit [Fintype V] in
@[simp] lemma mem_missing {S : Finset V} {i j : V} :
    i ∈ missing D S j ↔ i ∈ S ∧ i ≠ j ∧ ¬ D i j ∧ ¬ D j i := mem_filter

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma Clique.mono {S T : Finset V} (H : Clique D S) (sub : T ⊆ S) : Clique D T :=
  fun _ hi _ hj ne => H (sub hi) (sub hj) ne

omit [Fintype V] [DecidableEq V] in
lemma LocalTournaments.mono {S T : Finset V} (H : LocalTournaments D S)
    (sub : T ⊆ S) : LocalTournaments D T := by
  intro i hi
  exact ⟨(H i (sub hi)).1.mono (filter_subset_filter _ sub),
    (H i (sub hi)).2.mono (filter_subset_filter _ sub)⟩

omit [Fintype V] [DecidableEq V] in
lemma Clique.source {S : Finset V} (H : Clique D S) (free : IsQFree D 3) (ne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, i ≠ j → D i j := by
  obtain ⟨i, hi, m⟩ := exists_min_image S (fun i => (parents D S i).card) ne
  refine ⟨i, hi, fun j hj hne => (H hi hj hne).resolve_right fun ji => ?_⟩
  have sub : parents D S j ⊂ parents D S i := by
    refine ⟨?_, fun rev => ?_⟩
    · intro k kh
      obtain ⟨hk, kj⟩ := mem_parents.mp kh
      have ki : k ≠ i := by rintro rfl; exact isQFree_asym (by decide) free kj ji
      exact mem_parents.mpr ⟨hk, (H hk hi ki).resolve_right
        (fun ik => isQFree_no_tri le_rfl free kj ji ik)⟩
    · exact isQFree_irrefl (by decide) free j (mem_parents.mp (rev
        (mem_parents.mpr ⟨hj, ji⟩))).2
  exact (card_lt_card sub).not_ge (m j hj)

structure Data (D : V → V → Prop) [DecidableRel D] (r : ℕ) (p : V → ℝ) : Prop where
  free : IsQFree D 3
  out : ∀ i, r ≤ (outN D i).card
  inc : ∀ i, r ≤ (inN D i).card + 1
  bound : Fintype.card V ≤ 3 * r
  pos : 0 < r
  dual : Dual D p
  expand : Expanding D p
  exactRows : active p ⊆ tied D r
  balance : ∀ i, p i + outgoing D p i + 2 * incoming D p i = 1

theorem data_exists [Nonempty V] (free : IsQFree D 3) (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hi : ∀ i, r ≤ (inN D i).card + 1)
    (hn : Fintype.card V ≤ 3 * r) : ∃ p, Data D r p := by
  obtain ⟨p, P, E⟩ := exists_expanding_dual free
  have row (i) : 0 ≤ ∑ j, score D i j := by
    rw [score_row_sum, sub_nonneg]
    exact_mod_cast (by have := ho i; have := hi i; omega :
      Fintype.card V ≤ 1 + 2 * (outN D i).card + (inN D i).card)
  have col (j) : (∑ i, p i * score D i j) =
      p j + 2 * incoming D p j + outgoing D p j - 1 := by
    have t := score_load (revAdj D) p j
    rw [P.total] at t
    simp only [score_rev, mul_comm] at t
    exact t
  have neg (j) : ∑ i, p i * score D i j ≤ 0 := by
    rw [col]
    have l := P.slack j
    unfold loss at l
    linarith only [l]
  have nonneg (i) : 0 ≤ p i * ∑ j, score D i j := mul_nonneg (P.nn i) (row i)
  have zero : ∑ i, p i * ∑ j, score D i j = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => nonneg i)
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_nonpos fun j _ => neg j
  refine ⟨p, free, ho, hi, hn, hr, P, E, ?_, ?_⟩
  · intro i h
    have eq := (sum_eq_zero_iff_of_nonneg fun k _ => nonneg k).mp zero i (mem_univ _)
    have h0 := (mul_eq_zero.mp eq).resolve_left (mem_active.mp h).ne'
    rw [score_row_sum, sub_eq_zero] at h0
    have : 1 + 2 * (outN D i).card + (inN D i).card = Fintype.card V := by exact_mod_cast h0
    exact mem_filter.mpr ⟨mem_univ _, by have := ho i; have := hi i; omega⟩
  · intro j
    simp_rw [mul_sum] at zero
    rw [sum_comm] at zero
    have eq := (sum_eq_zero_iff_of_nonpos fun k _ => neg k).mp zero j (mem_univ _)
    rw [col] at eq
    linarith only [eq]

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma no_self (hf : IsQFree D 3) (i) : ¬D i i :=
  isQFree_irrefl (by decide) hf i

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma asym (hf : IsQFree D 3) {i j} (e : D i j) : ¬D j i :=
  isQFree_asym (by decide) hf e

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma distinct (hf : IsQFree D 3) {i j} (e : D i j) : i ≠ j := by
  rintro rfl
  exact no_self hf _ e

omit [Fintype V] in
lemma split {S : Finset V} (hf : IsQFree D 3) (w : V → ℝ) (i : V) :
    (∑ j ∈ parents D S i, w j) + (∑ j ∈ children D S i, w j) +
      (∑ j ∈ missing D S i, w j) + (if i ∈ S then w i else 0) = ∑ j ∈ S, w j := by
  have h : ∑ j ∈ S, (if j = i then w j else 0) = if i ∈ S then w i else 0 := sum_ite_eq' _ i w
  unfold parents children missing
  rw [← h, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : j = i
  · subst j
    simp [no_self hf]
  by_cases ji : D j i
  · simp [eq, ji, asym hf ji]
  by_cases ij : D i j <;> simp [eq, ji, ij]

namespace Data
variable (C : Data D r p)
include C

lemma degree {i} (hi : i ∈ active p) : (outN D i).card = r ∧ (inN D i).card + 1 = r :=
  (mem_filter.mp (C.exactRows hi)).2

lemma nonempty : (active p).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (C.dual.total.trans_ne one_ne_zero)
  exact ⟨i, mem_active.mpr (lt_of_le_of_ne' (C.dual.nn i) hi)⟩

lemma supported (g : V → ℝ) (off : ∀ j, p j = 0 → g j = 0) :
    ∑ j ∈ active p, g j = ∑ j, g j := by
  refine sum_subset (subset_univ _) (fun j _ h => off j ?_)
  exact le_antisymm (le_of_not_gt (mt mem_active.mpr h)) (C.dual.nn j)

lemma in_active (i) : (∑ j ∈ parents D (active p) i, p j) = incoming D p i := by
  unfold parents incoming inN
  rw [sum_filter, sum_filter]
  exact C.supported _ (fun j hj => by simp [hj])

lemma out_active (i) : (∑ j ∈ children D (active p) i, p j) = outgoing D p i := by
  unfold children outgoing outN
  rw [sum_filter, sum_filter]
  exact C.supported _ (fun j hj => by simp [hj])

lemma missing_mass (i) : (∑ j ∈ missing D (active p) i, p j) = incoming D p i := by
  have h := split (S := active p) C.free p i
  rw [C.in_active, C.out_active, C.supported p (fun _ e => e), C.dual.total] at h
  have self : (if i ∈ active p then p i else 0) = p i := by
    split
    · rfl
    exact le_antisymm (C.dual.nn i) (le_of_not_gt (mt mem_active.mpr (by assumption)))
  rw [self] at h
  linarith only [C.balance i, h]

lemma in_nonempty {i} (hi : i ∈ active p) : (parents D (active p) i).Nonempty := by
  have h : 0 < incoming D p i := (mem_active.mp hi).trans_le
    (C.expand.incoming_le C.dual.nn (fun k => by
      obtain ⟨j, hj⟩ := card_pos.mp (C.pos.trans_le (C.out k))
      exact ⟨j, mem_outN.mp hj⟩) i)
  rw [← C.in_active] at h
  exact nonempty_of_sum_ne_zero h.ne'

/-- The expansion of all active parents already uses all available mass
of nonneighbors. Hence every active nonneighbor supplies a two-step path. -/
lemma via_active {s k} (hs : s ∈ active p) (ne : s ≠ k) (sk : ¬D s k) (ks : ¬D k s) :
    ∃ t ∈ active p, D s t ∧ D t k := by
  let T := parents D (active p) k
  have h := C.expand k T (fun _ t => mem_inN.mpr (mem_parents.mp t).2)
  rw [C.in_active] at h
  let F := freshParents D T
  have sub : active p ∩ F ⊆ missing D (active p) k := by
    intro i hi
    obtain ⟨hp, hf⟩ := mem_inter.mp hi
    obtain ⟨miss, t, th, it⟩ := mem_freshParents.mp hf
    have tk := (mem_parents.mp th).2
    exact mem_missing.mpr ⟨hp, fun e => asym C.free tk (e ▸ it),
      fun ik => miss (mem_parents.mpr ⟨hp, ik⟩), isQFree_no_tri le_rfl C.free it tk⟩
  have eq : ∑ j ∈ active p ∩ F, p j = ∑ j ∈ F, p j := by
    refine sum_subset inter_subset_right (fun j hj hmiss => ?_)
    exact le_antisymm (le_of_not_gt fun pos => hmiss (mem_inter.mpr
      ⟨mem_active.mpr pos, hj⟩)) (C.dual.nn j)
  change incoming D p k ≤ ∑ j ∈ F, p j at h
  rw [← eq] at h
  by_contra bad
  have miss : s ∉ active p ∩ F := by
    intro hsf
    obtain ⟨_, t, ht, st⟩ := mem_freshParents.mp (mem_inter.mp hsf).2
    exact bad ⟨t, (mem_parents.mp ht).1, st, (mem_parents.mp ht).2⟩
  have le := sum_le_sum_of_subset_of_nonneg
    (insert_subset (mem_missing.mpr ⟨hs, ne, sk, ks⟩) sub)
    (fun i _ _ => C.dual.nn i)
  rw [sum_insert miss, C.missing_mass] at le
  exact (mem_active.mp hs).not_ge (by linarith only [h, le])

end Data

end
end LeanCH.DirectCapstone.TiedNeighborhoods
