import checkpoints.direct_capstone.DirectCH.GroupTurns

/-! # When to stop sharing a price label -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace GroupExits
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {c p : V → I} {e : V → Finset V}
    {w : V → ℝ}

def gain (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c p : V → I)
    (e : V → Finset V) (i : V) :=
  5 * (∑ j ∈ spare D c e i, w j) - 2 * mass w c (p i)

/-- All released vertices get distinct labels of mass zero. -/
def label (p : V → I) (S : Finset V) (i : V) : Sum I V :=
  if i ∈ S then .inr i else .inl (p i)

def extend (D : V → V → Prop) [DecidableRel D] (c : V → I)
    (e : V → Finset V) (S : Finset V) (i : V) :=
  if i ∈ S then e i ∪ spare D c e i else e i

theorem Plan.release (h : Plan D c p e) (S : Finset V) :
    Plan D (Sum.inl ∘ c : V → Sum I V) (label p S) (extend D c e S) := by
  constructor
  · intro i k hk
    by_cases r : i ∈ S
    · have a : c k ≠ c i ∧ ¬ D i k ∧ ¬ D k i := by
        rw [extend,ite_eq_left r] at hk
        rcases mem_union.mp hk with u | v
        · obtain ⟨x,y,z,_⟩ := h.away i k u
          exact ⟨x,y,z⟩
        obtain ⟨x,y,z,_⟩ := (mem_filter.mp v).2
        exact ⟨x,y,z⟩
      have ki : k ≠ i := fun eq => a.1 (congrArg c eq)
      refine ⟨fun eq => a.1 (Sum.inl.inj eq),a.2.1,a.2.2,?_⟩
      by_cases s : k ∈ S <;> simp [label,s,r,ki]
    rw [extend,ite_eq_right r] at hk
    obtain ⟨x,y,z,t⟩ := h.away i k hk
    refine ⟨fun eq => x (Sum.inl.inj eq),y,z,?_⟩
    by_cases s : k ∈ S <;> simp [label,s,r,t]
  · intro i j hj k g no
    obtain ⟨aj,b⟩ := mem_filter.mp hj
    obtain ⟨ij,d⟩ := mem_filter.mp aj
    have dif : c j ≠ c i := fun eq => d (congrArg Sum.inl eq)
    have ji : j ≠ i := fun eq => dif (congrArg c eq)
    have both : i ∉ S ∧ p j = p i := by
      by_cases r : i ∈ S <;> by_cases s : j ∈ S <;> simp [label,r,s,ji] at b ⊢
      exact b
    have old : j ∈ tails D c p i := mem_filter.mpr ⟨mem_filter.mpr ⟨ij,dif⟩,both.2⟩
    obtain ⟨x,y⟩ := h.step i j old k g no
    refine ⟨fun eq => x (Sum.inl.inj eq),?_⟩
    rwa [extend,ite_eq_right both.1]

theorem release_bill (w : V → ℝ) (S : Finset V)
    (f : V → V) (i : V) :
    bill D w (Sum.inl ∘ c) (label p S) (extend D c e S) f i =
      bill D w c p e f i - if i ∈ S then gain D w c p e i else 0 := by
  let d : V → Sum I V := Sum.inl ∘ c
  have eq : inner D d w i = inner D c w i := by simp [inner,d]
  have push (a) : mass w d (.inl a) = mass w c a := by simp [mass,d]
  have own : mass w d (d i) = mass w c (c i) := push _
  have base : mass w d (.inr i) = 0 := by simp [mass,d]
  unfold bill
  rw [eq,own]
  by_cases r : i ∈ S
  · have empty : spare D d (extend D c e S) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨dif,a,b,n⟩ := (mem_filter.mp hk).2
      rw [extend,ite_eq_left r] at n
      have u : c k ≠ c i := fun z => dif (congrArg Sum.inl z)
      exact n (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,a,b,fun g =>
        n (mem_union_left _ g)⟩))
    have dis : Disjoint (e i) (spare D c e i) :=
      disjoint_left.mpr fun _ a b => (mem_filter.mp b).2.2.2.2 a
    rw [empty,sum_empty,label,ite_eq_left r,base,extend,ite_eq_left r,sum_union dis,ite_eq_left r]
    unfold gain
    ring
  have same : spare D d (extend D c e S) i = spare D c e i := by
    ext k
    simp [spare,d,extend,r]
  rw [same,label,ite_eq_right r,push,extend,ite_eq_right r,ite_eq_right r,sub_zero]


def adjusted (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c p : V → I)
    (e : V → Finset V) (f : V → V) (i : V) :=
  bill D w c p e f i - max 0 (gain D w c p e i)

/-- Simultaneous minimization over every subset of releases. -/
theorem optimal (w : V → ℝ) (c p : V → I) (e : V → Finset V) (f : V → V) :
    ∃ S : Finset V, ∀ i,
      bill D w (Sum.inl ∘ c) (label p S) (extend D c e S) f i = adjusted D w c p e f i ∧
      ∀ T : Finset V, adjusted D w c p e f i ≤
        bill D w (Sum.inl ∘ c) (label p T) (extend D c e T) f i := by
  refine ⟨univ.filter (fun i => 0 < gain D w c p e i), fun i => ⟨?_,?_⟩⟩
  · rw [release_bill, adjusted]
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with pos
    · rw [max_eq_right pos.le]
    rw [max_eq_left (le_of_not_gt pos)]
  intro T
  rw [release_bill, adjusted]
  refine sub_le_sub_left ?_ _
  split <;> first | exact le_max_right _ _ | exact le_max_left _ _

variable [Fintype I]

theorem Plan.adaptive [Nonempty V] (h : Plan D c p e) (hf : IsQFree D 3)
    (nw : ∀ i, 0 ≤ w i) (f : V → V) (ok : (∑ i, w i * adjusted D w c p e f i) ≤ 0) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  obtain ⟨S,mn⟩ := optimal (D := D) w c p e f
  apply (h.release S).weighted hf nw f
  simpa only [fun i => (mn i).1] using ok

end GroupExits

end
end LeanCH.DirectCapstone.SquareLift
