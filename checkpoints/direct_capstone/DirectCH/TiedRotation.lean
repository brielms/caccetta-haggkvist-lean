import checkpoints.direct_capstone.DirectCH.TiedParents

/-! # The permutation on vertices of minimum incoming mass

Each minimum selects a source among its active parents. These sources
are distinct. Restricted to the minima the three neighborhoods rotate
exactly. Three iterations of the permutation replace a single parent.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}

/-- The relations before restricting both endpoints to the minima. -/
structure Rotation (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (f : V → V) : Prop where
  free : IsQFree D 3
  perm : Set.BijOn f (↑(bottom D p)) (↑(bottom D p))
  step : ∀ i ∈ bottom D p, D (f i) i ∧
    parents D (active p) (f i) = missing D (active p) i ∧
    children D (active p) i ⊆ missing D (active p) (f i)

theorem Data.rotation (C : Data D r p)
    (cl : ∀ v ∈ bottom D p, HasSource D (parents D (active p) v)) :
    ∃ f, Rotation D p f := by
  have ex := fun i (hi : i ∈ bottom D p) => C.partner hi (cl i hi)
  let f := fun i => if h : i ∈ bottom D p then (ex i h).choose else i
  have spec (i) (hi : i ∈ bottom D p) : f i ∈ bottom D p ∧ D (f i) i ∧
      parents D (active p) (f i) = missing D (active p) i ∧
      children D (active p) i ⊆ missing D (active p) (f i) := by
    simp only [f, dite_eq_left hi]
    exact (ex i hi).choose_spec
  have maps : Set.MapsTo f (↑(bottom D p)) (↑(bottom D p)) := fun i hi => (spec i hi).1
  have inj : Set.InjOn f (↑(bottom D p)) := by
    intro i hi j hj same
    obtain ⟨_, fi, pi', oi⟩ := spec i hi
    obtain ⟨_, fj, pj, oj⟩ := spec j hj
    rw [← same] at fj pj oj
    have si := (mem_bottom.mp hi).1
    have sj := (mem_bottom.mp hj).1
    have ij : ¬ D i j := fun e => by
      have h : j ∈ missing D (active p) (f i) := oi (mem_children.mpr ⟨sj, e⟩)
      exact (mem_missing.mp h).2.2.2 fj
    have ji : ¬ D j i := fun e => by
      have h : i ∈ missing D (active p) (f i) := oj (mem_children.mpr ⟨si, e⟩)
      exact (mem_missing.mp h).2.2.2 fi
    by_contra ne
    have h : i ∈ missing D (active p) j := mem_missing.mpr ⟨si, ne, ij, ji⟩
    rw [← pj, pi'] at h
    exact (mem_missing.mp h).2.1 rfl
  exact ⟨f, C.free, ⟨maps, inj, surjOn_of_injOn_of_card_le f maps inj le_rfl⟩,
    fun i hi => (spec i hi).2⟩


namespace Rotation
variable {f : V → V} (T : Rotation D p f)
include T

lemma next {i} (hi : i ∈ bottom D p) : f i ∈ bottom D p := T.perm.mapsTo hi

lemma pred {i s} (hi : i ∈ bottom D p) (hs : s ∈ active p) :
    D s (f i) ↔ s ≠ i ∧ ¬D s i ∧ ¬D i s := by
  have eq : s ∈ parents D (active p) (f i) ↔ s ∈ missing D (active p) i := by
    rw [(T.step i hi).2.1]
  simpa only [mem_parents, mem_missing, hs, true_and] using eq

lemma side {i s} (hi : i ∈ bottom D p) (hs : s ∈ active p) (e : D i s) :
    s ≠ f i ∧ ¬D s (f i) ∧ ¬D (f i) s :=
  (mem_missing.mp ((T.step i hi).2.2 (mem_children.mpr ⟨hs, e⟩))).2

private lemma sum_perm (g : V → ℕ) :
    ∑ i ∈ bottom D p, g (f i) = ∑ i ∈ bottom D p, g i := by
  refine sum_bij (fun i _ => f i) (fun _ hi => T.perm.mapsTo hi)
    (fun _ hi _ hj h => T.perm.injOn hi hj h) ?_ (fun _ _ => rfl)
  intro y hy
  obtain ⟨i, hi, rfl⟩ := T.perm.surjOn hy
  exact ⟨i, hi, rfl⟩

/-- Counting each internal arc at both ends saturates every inclusion. -/
lemma saturated {i} (hi : i ∈ bottom D p) :
    children D (bottom D p) i = missing D (bottom D p) (f i) := by
  let M := bottom D p
  have sub (j) (hj : j ∈ M) : children D M j ⊆ missing D M (f j) := by
    intro s h
    obtain ⟨hs, js⟩ := mem_children.mp h
    exact mem_missing.mpr ⟨hs, T.side hj (mem_bottom.mp hs).1 js⟩
  have rev (j) (hj : j ∈ M) : parents D M (f j) = missing D M j := by
    ext s
    rw [mem_parents, mem_missing]
    exact and_congr_right fun hs => T.pred hj (mem_bottom.mp hs).1
  have eq : (∑ j ∈ M, (children D M j).card) = ∑ j ∈ M, (missing D M (f j)).card := by
    have dc : (∑ j ∈ M, (children D M j).card) = ∑ j ∈ M, (parents D M j).card := by
      simp only [parents, children, card_filter]
      rw [sum_comm]
    rw [dc, T.sum_perm (fun j => (missing D M j).card),
      ← T.sum_perm (fun j => (parents D M j).card)]
    exact sum_congr rfl (fun j hj => by rw [rev j hj])
  refine eq_of_subset_of_card_le (sub i hi) (le_of_not_gt fun lt => ?_)
  exact eq.not_lt (sum_lt_sum (fun j hj => card_le_card (sub j hj)) ⟨i, hi, lt⟩)

lemma across {i s} (hi : i ∈ bottom D p) (hs : s ∈ bottom D p) :
    D i s ↔ s ≠ f i ∧ ¬D s (f i) ∧ ¬D (f i) s := by
  have eq : s ∈ children D (bottom D p) i ↔ s ∈ missing D (bottom D p) (f i) := by
    rw [T.saturated hi]
  simpa only [mem_children, mem_missing, hs, true_and] using eq

lemma transfer {i s} (hi : i ∈ bottom D p) (hs : s ∈ bottom D p) :
    D (f i) s ↔ (s = i ∨ D s i) ∧ s ≠ f i := by
  have first := T.pred hi (mem_bottom.mp hs).1
  have second := T.across hi hs
  have a := asym T.free (i := s) (j := f i)
  have b := asym T.free (i := s) (j := i)
  have c := distinct T.free (i := f i) (j := s)
  have d := distinct T.free (i := i) (j := s)
  constructor
  · intro e
    refine ⟨?_, (c e).symm⟩
    by_contra! bad
    exact a (first.mpr ⟨bad.1, bad.2, fun h => (second.mp h).2.2 e⟩) e
  rintro ⟨h, ne⟩
  by_contra bad
  have e := second.mpr ⟨ne, fun g => h.elim (first.mp g).1 (first.mp g).2.1, bad⟩
  exact h.elim (d e).symm (fun si => b si e)

/-- Moving three times replaces f(i) by i in the parent set of i. -/
lemma third {i s} (hi : i ∈ bottom D p) (hs : s ∈ bottom D p) :
    D s (f (f (f i))) ↔ (s = i ∨ D s i) ∧ s ≠ f i := by
  rw [T.pred (T.next (T.next hi)) (mem_bottom.mp hs).1, ← T.across (T.next hi) hs,
    T.transfer hi hs]

/-- A set preserved by three steps cannot avoid all consecutive pairs. -/
lemma consecutive (B : Finset V) (ne : B.Nonempty) (sub : B ⊆ bottom D p)
    (step : ∀ i ∈ B, f (f (f i)) ∈ B) : ∃ i ∈ B, f i ∈ B := by
  obtain ⟨i, hi, large⟩ := exists_max_image B (fun j => (parents D B j).card) ne
  refine ⟨i, hi, ?_⟩
  by_contra miss
  have gain : insert i (parents D B i) ⊆ parents D B (f (f (f i))) := by
    intro s h
    have g : s ∈ B ∧ (s = i ∨ D s i) := by
      rcases mem_insert.mp h with rfl | hs
      · exact ⟨hi, .inl rfl⟩
      exact ⟨(mem_parents.mp hs).1, .inr (mem_parents.mp hs).2⟩
    exact mem_parents.mpr ⟨g.1, (T.third (sub hi) (sub g.1)).mpr
      ⟨g.2, fun e => miss (e ▸ g.1)⟩⟩
  have le := (card_le_card gain).trans (large _ (step i hi))
  rw [card_insert_of_notMem (by simp [no_self T.free])] at le
  omega

end Rotation
end
end LeanCH.DirectCapstone.TiedNeighborhoods
