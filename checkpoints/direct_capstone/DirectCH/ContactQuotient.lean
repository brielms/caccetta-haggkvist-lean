import checkpoints.direct_capstone.DirectCH.ContactLaw

/-! # Quotienting an expanding law without degree assumptions

The costs are measured before normalization. The reverse Seymour
inequality inside a single fiber bounds the corresponding quotient
row from below, while expansion on the quotient bounds it from above.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

structure Division (D : V → V → Prop) (S : Finset V) (G : U → U → Prop)
    (g : V → U) : Prop where
  many : 2 ≤ Fintype.card U
  free : IsQFree G 3
  onto : ∀ a, ∃ i ∈ S, g i = a
  join : ∀ i ∈ S, ∀ j ∈ S, g i ≠ g j → (D i j ↔ G (g i) (g j))

theorem Law.divide (A : Law D p S) (many : 2 ≤ S.card) :
    ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (G : U → U → Prop)
      (_ : DecidableRel G) (g : V → U), Division D S G g ∧ Prime G := by
  let z (i) := if i ∈ S then p i else 0
  have supp : active z = S := by
    ext i
    rw [mem_active]
    by_cases hi : i ∈ S
    · simp [z, hi, A.pos i hi]
    simp [z, hi]
  obtain ⟨W, fW, de, K, dk, c, Q, prime⟩ := prime_representation (p := z) A.free
    (by rwa [supp])
  exact ⟨W, fW, de, K, dk, c, ⟨Q.many, Q.free, by simpa only [supp] using Q.onto,
    by simpa only [supp] using Q.join⟩, prime⟩

namespace Division

def massAt (S : Finset V) (p : V → ℝ) (g : V → U) (a : U) :=
  ∑ i ∈ S.filter (fun i => g i = a), p i

omit [Fintype V] [DecidableEq V] [Fintype U] in
lemma sum_massAt (S : Finset V) (p : V → ℝ) (g : V → U) (B : Finset U) :
    ∑ a ∈ B, massAt S p g a = ∑ i ∈ S.filter (fun i => g i ∈ B), p i := by
  simp only [massAt, sum_filter]
  rw [sum_comm]
  simp

variable (Q : Division D S G g) (A : Law D p S)
include Q

omit [Fintype V] [DecidableEq V] [DecidableEq U] [DecidableRel D] [DecidableRel G] in
lemma card_le : Fintype.card U ≤ S.card := by
  classical
  have eq : S.image g = univ := by
    ext a
    exact iff_of_true (mem_image.mpr (Q.onto a)) (mem_univ _)
  rw [← card_univ, ← eq]
  exact card_image_le

include A

omit [DecidableRel G] in
lemma positive (a : U) : 0 < massAt S p g a := by
  obtain ⟨i, hi, e⟩ := Q.onto a
  exact sum_pos (fun j hj => A.pos _ (mem_filter.mp hj).1)
    ⟨i, mem_filter.mpr ⟨hi, e⟩⟩

theorem expansion : Expanding G (massAt S p g) := by
  intro b B sub
  let T := S.filter fun i => g i ∈ B
  obtain ⟨i, hi, eq⟩ := Q.onto b
  have ok : T ⊆ parents D S i := by
    intro j hj
    obtain ⟨js, jb⟩ := mem_filter.mp hj
    have arc : G (g j) (g i) := by rw [eq]; exact mem_inN.mp (sub jb)
    exact mem_parents.mpr ⟨js, (Q.join j js i hi (distinct Q.free arc)).mpr arc⟩
  have lift : S ∩ freshParents D T ⊆ S.filter (fun k => g k ∈ freshParents G B) := by
    intro k hk
    obtain ⟨ak, f⟩ := mem_inter.mp hk
    obtain ⟨miss, j, hj, e⟩ := mem_freshParents.mp f
    obtain ⟨aj, sj⟩ := mem_filter.mp hj
    have n : g k ∉ B := fun h => miss (mem_filter.mpr ⟨ak, h⟩)
    exact mem_filter.mpr ⟨ak, mem_freshParents.mpr ⟨n, g j, sj,
      (Q.join k ak j aj (fun he => n (he.symm ▸ sj))).mp e⟩⟩
  rw [sum_massAt, sum_massAt]
  exact (A.expand _ hi _ ok).trans (sum_le_sum_of_subset_of_nonneg lift
    (fun _ h _ => (A.pos _ (mem_filter.mp h).1).le))

theorem lower (a : U) : (∑ i ∈ S, p i) ≤
    massAt S p g a + outgoing G (massAt S p g) a + 2 * incoming G (massAt S p g) a := by
  let T := S.filter fun i => g i = a
  obtain ⟨b, hb, ab⟩ := Q.onto a
  obtain ⟨i, hi, le⟩ := ActiveInterval.reverse_witness (p := p) A.free T
    ⟨b, mem_filter.mpr ⟨hb, ab⟩⟩ (fun _ h => A.pos _ (mem_filter.mp h).1)
  obtain ⟨act, eq⟩ := mem_filter.mp hi
  change g i = a at eq
  have conn (x) (ax : x ∈ S) (ne : g x ≠ a) :
      (D x i ↔ G (g x) a) ∧ (D i x ↔ G a (g x)) := by
    rw [← eq] at ne ⊢
    exact ⟨Q.join x ax i act ne, Q.join i act x ax ne.symm⟩
  have inside : p i + (∑ x ∈ children D T i, p x) +
      2 * (∑ x ∈ parents D T i, p x) ≤ massAt S p g a := by
    have h := split (S := T) A.free p i
    rw [ite_eq_left hi] at h
    change _ ≤ ∑ x ∈ T, p x
    linarith only [h, le]
  have ineq : incoming G (massAt S p g) a + (∑ x ∈ parents D T i, p x) =
      ∑ x ∈ parents D S i, p x := by
    rw [incoming, sum_massAt]
    simp only [parents, T, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases ne : g x = a
    · simp [mem_inN, ne, no_self Q.free]
    simp [mem_inN, ne, (conn x hx ne).1]
  have outeq : outgoing G (massAt S p g) a + (∑ x ∈ children D T i, p x) =
      ∑ x ∈ children D S i, p x := by
    rw [outgoing, sum_massAt]
    simp only [children, T, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases ne : g x = a
    · simp [mem_outN, ne, no_self Q.free]
    simp [mem_outN, ne, (conn x hx ne).2]
  have h := split (S := S) A.free p i
  rw [ite_eq_left act, ← A.balance i act] at h
  linarith only [inside, ineq, outeq, h]

/-- Normalize only on passing to the prime graph. -/
theorem prime_tie (prime : Prime G) : ∃ z, PrimeTie G z := by
  let M := ∑ i ∈ S, p i
  have total : ∑ a, massAt S p g a = M := by rw [sum_massAt]; simp [M]
  have positiveM : 0 < M := by
    rw [← total]
    exact sum_pos (fun a _ => Q.positive A a)
      (card_pos.mp (by rw [card_univ]; exact lt_of_lt_of_le (by decide) Q.many))
  let z (a : U) := massAt S p g a / M
  have pos (a) : 0 < z a := div_pos (Q.positive A a) positiveM
  have unit : ∑ a, z a = 1 := by simp [z, ← sum_div, total, positiveM.ne']
  have exp : Expanding G z := by
    intro a B sub
    simp only [z, ← sum_div]
    exact div_le_div_of_nonneg_right (Q.expansion A a B sub) positiveM.le
  refine ⟨z, prime_tie_of_positive Q.many Q.free prime pos unit exp fun a =>
    le_antisymm (sub_nonneg.mp ((exp.dual Q.free (fun j => (pos j).le) unit).slack a)) ?_⟩
  simp only [z, incoming, outgoing, ← sum_div, ← mul_div_assoc, ← add_div]
  exact (one_le_div positiveM).mpr (Q.lower A a)

end Division
end
end LeanCH.DirectCapstone.Contact
