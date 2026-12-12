import checkpoints.direct_capstone.DirectCH.ContactOrbit

/-! # A repeated contact with a gap cannot be saturated

Suppose the outgoing row after each vertex on an orbit is exactly
the old missing row. If a target receives from two vertices two steps
apart, the same happens after every even shift. A two-step return
through the intervening gap then forces an arc against its reverse.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact

open Finset Function TiedNeighborhoods SeymourCuts
noncomputable section

variable {V : Type*} {f : V → V} {i j : V}

def Repeats (f : V → V) (i : V) : Prop := ∃ k : ℕ, 0 < k ∧ f^[k] i = i

lemma Repeats.next (h : Repeats f i) : Repeats f (f i) := by
  obtain ⟨k, pos, back⟩ := h
  exact ⟨k, pos, by rw [← iterate_succ_apply, iterate_succ_apply', back]⟩

lemma Repeats.equal (h : Repeats f i) (v : V → ℝ)
    (mono : ∀ j, Repeats f j → v (f j) ≤ v j) : v (f i) = v i := by
  have many (n : ℕ) (j : V) (hj : Repeats f j) : v (f^[n] j) ≤ v j := by
    induction n generalizing j with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply]
      exact (ih (f j) hj.next).trans (mono j hj)
  refine le_antisymm (mono i h) ?_
  have next := h.next
  obtain ⟨k, hk, back⟩ := h
  cases k with
  | zero => omega
  | succ k =>
    rw [iterate_succ_apply] at back
    simpa only [back] using many k (f i) next

variable [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

omit [Fintype V] in
/-- Strict positivity turns a cyclic nesting of equally priced
families into equality of the individual sets. -/
lemma equal_on_orbit (A B : V → Finset V) {v : V → ℝ} (pos : ∀ x, 0 < v x)
    (tie : ∀ i, (∑ j ∈ A i, v j) = ∑ j ∈ B i, v j)
    (sub : ∀ i, Repeats f i → A (f i) ⊆ B i) (i : V) (hi : Repeats f i) :
    A (f i) = B i := by
  have eq := hi.equal (fun i => ∑ j ∈ A i, v j) fun j hj =>
    (sum_le_sum_of_subset_of_nonneg (sub j hj) (fun k _ _ => (pos k).le)).trans_eq (tie j).symm
  have sum := eq.trans (tie i)
  refine Subset.antisymm (sub i hi) fun k hk => ?_
  by_contra no
  have le := sum_le_sum_of_subset_of_nonneg (insert_subset hk (sub i hi)) (f := v)
    fun j _ _ => (pos j).le
  rw [sum_insert no, sum] at le
  linarith only [le, pos k]

variable (hf : IsQFree D 3) (edge : ∀ a, Repeats f a → D a (f a))
    (out : ∀ a, Repeats f a → outN D (f a) = holes D a)

private lemma across {a x : V} (ha : Repeats f a)
    (out : ∀ a, Repeats f a → outN D (f a) = holes D a) :
    D (f a) x ↔ x ≠ a ∧ ¬D a x ∧ ¬D x a := by
  rw [← mem_outN (adj := D) (u := f a) (v := x), out _ ha]
  simp only [holes, mem_filter, mem_univ, true_and]

include hf edge out

private lemma every_other {a z : V} (ha : Repeats f a) (az : D a z) (cz : D (f (f a)) z) :
    D (f (f (f (f a)))) z := by
  have ac := (across ha out).mp (edge (f a) ha.next)
  have da : D (f (f (f a))) a := (across ha.next.next out).mpr ⟨ac.1.symm, ac.2.2, ac.2.1⟩
  refine (across ha.next.next.next out).mpr ⟨?_, ?_, isQFree_no_tri le_rfl hf da az⟩
  · intro e
    exact asym hf da (e ▸ az)
  exact fun g => ((across ha.next.next out).mp g).2.1 cz

private lemma no_return {a z y : V} (ha : Repeats f a) (az : D a z)
    (cz : D (f (f a)) z) (zy : D z y) (yb : D y (f a)) : False := by
  let g := f^[2]
  have propagate (n : ℕ) : Repeats f (g^[n] a) ∧ D (g^[n] a) z ∧
      D (f (f (g^[n] a))) z ∧ ¬D (f (f (g^[n] a))) y := by
    induction n with
    | zero => exact ⟨ha, az, cz, isQFree_no_tri le_rfl hf yb (edge (f a) ha.next)⟩
    | succ n ih =>
      obtain ⟨hx, xz, hz, no⟩ := ih
      have dy := (across hx.next.next out).mpr
        ⟨fun e => asym hf hz (e ▸ zy), no, isQFree_no_tri le_rfl hf hz zy⟩
      rw [iterate_succ_apply']
      exact ⟨hx.next.next, hz, every_other hf edge out hx xz hz,
        fun h => ((across hx.next.next.next out).mp h).2.1 dy⟩
  obtain ⟨k, pos, eq⟩ := ha
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨hx, _, hz, no⟩ := propagate k
    have dy := (across hx.next.next out).mpr
      ⟨fun e => asym hf hz (e ▸ zy), no, isQFree_no_tri le_rfl hf hz zy⟩
    have finish : f (f (g^[k] a)) = a := by
      change g (g^[k] a) = a
      rw [← iterate_succ_apply' g k a, show g = f^[2] from rfl, ← iterate_mul,
        two_mul, iterate_add_apply, eq, eq]
    rw [finish] at dy
    exact asym hf dy yb

theorem next_holes_subset
    (paths : ∀ i j, i ≠ j → ¬D i j → ¬D j i → ∃ k, D i k ∧ D k j)
    (i : V) (hi : Repeats f i) : holes D (f i) ⊆ inN D i := by
  intro z hz
  obtain ⟨_, ne, no, back⟩ := mem_filter.mp hz
  apply mem_inN.mpr
  by_contra zi
  have iz : D i z := by
    by_contra h
    exact no ((across hi out).mpr ⟨fun e => back (e.symm ▸ edge i hi), h, zi⟩)
  have cz : D (f (f i)) z := mem_outN.mp (by rw [out _ hi.next]; exact hz)
  obtain ⟨y, zy, yb⟩ := paths z _ ne back no
  exact no_return hf edge out hi iz cz zy yb

end
end LeanCH.DirectCapstone.Contact
