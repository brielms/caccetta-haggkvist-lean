import checkpoints.r10_20261128.claude_Pair1
import checkpoints.laws_external_20261130.results.ext_p2_donor_completion

namespace LeanCH.BR.ExtP2Weighted
open Finset ClaudePair BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow
variable {α : Type*} [DecidableEq α] {U : Finset α} {R : α → α → Prop} [DecidableRel R]

/-- Each centre can have its own incoming cap. -/
theorem cap_count (irrefl : ∀ x ∈ U, ¬ R x x) (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x)
    (ℓ Δ : α → ℤ) (low : ∀ x ∈ U, ℓ x ≤ (outR U R x).card)
    (cap : ∀ x ∈ U, ((inR U R x).card : ℤ) + Δ x ≤ (U.card : ℤ)-1) :
    ∑ x ∈ U, max 0 (Δ x-ℓ x) ≤ (U.card : ℤ)*((U.card : ℤ)-1)-2*∑ x ∈ U, ℓ x := by
  rw [←pair_budget_delta irrefl asymm ℓ,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have split : ((outR U R x).card : ℤ) + (inR U R x).card + (incR U R x).card+1 = U.card := by
    exact_mod_cast split_card irrefl asymm hx
  have l := low x hx
  have c := cap x hx
  apply max_le <;> linarith

/-- Every baseline-active centre outside B contributes the whole extra p. -/
theorem discounted_cap_count (irrefl : ∀ x ∈ U, ¬ R x x)
    (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x)
    (ℓ : α → ℤ) (Δ : ℤ) (low : ∀ x ∈ U, ℓ x ≤ (outR U R x).card)
    (base : ∀ x ∈ U, ((inR U R x).card : ℤ)+Δ ≤ (U.card : ℤ)-1)
    (B : Finset α) (p m b : ℕ) (few : B.card ≤ b)
    (many : m ≤ (U.filter (fun x => ℓ x ≤ Δ)).card)
    (improved : ∀ x ∈ U, x ∉ B → ((inR U R x).card : ℤ)+Δ+p ≤ (U.card : ℤ)-1) :
    (∑ x ∈ U, max 0 (Δ-ℓ x))+(p:ℤ)*((m-b:ℕ):ℤ) ≤
      (U.card : ℤ)*((U.card : ℤ)-1)-2*∑ x ∈ U, ℓ x := by
  classical
  let A := U.filter (fun x => ℓ x ≤ Δ)
  let S := A \ B
  let c := fun x => if x ∈ B then Δ else Δ+p
  have su : S ⊆ U := sdiff_subset.trans (filter_subset _ _)
  have cnt : m-b ≤ S.card := by
    have n := card_le_card_sdiff_add_card (s := A) (t := B)
    change m ≤ A.card at many
    change m-b ≤ (A \ B).card
    omega
  have caps := cap_count irrefl asymm ℓ c low (by
    intro x xu
    by_cases xb : x ∈ B
    · simpa [c,xb] using base x xu
    · simpa [c,xb,add_assoc] using improved x xu xb)
  have pt (x : α) (_ : x ∈ U) :
      max 0 (Δ-ℓ x)+(if x ∈ S then (p:ℤ) else 0) ≤ max 0 (c x-ℓ x) := by
    by_cases xs : x ∈ S
    · obtain ⟨xa,xb⟩ := mem_sdiff.mp xs
      have act := (mem_filter.mp xa).2
      simp [c,xs,xb]
      omega
    by_cases xb : x ∈ B
    · simp [c,xs,xb]
    simp [c,xs,xb]
    omega
  have total := sum_le_sum pt
  rw [sum_add_distrib,←sum_filter] at total
  have filt : U.filter (fun x => x ∈ S)=S := by ext x; simp only [mem_filter]; exact ⟨And.right,fun xs => ⟨su xs,xs⟩⟩
  rw [filt,sum_const,nsmul_eq_mul] at total
  have cp : (p:ℤ)*((m-b:ℕ):ℤ) ≤ (S.card:ℤ)*p := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  linarith only [caps,total,cp]

/-- Exactly the deleted centres and their heads within U need to be
excluded from a column cap that requires every H vertex to miss its centre. -/
def bad (D : CH.Digraph) (U H : Finset ℕ) : Finset ℕ :=
  H ∪ H.biUnion (outN D U)

theorem good_centre {D : CH.Digraph} {U H : Finset ℕ} {x : ℕ}
    (xu : x ∈ U) (good : x ∉ bad D U H) : x ∉ H ∧ ∀ y ∈ H, D y x ≠ true := by
  refine ⟨fun xh => good (mem_union_left _ xh),?_⟩
  intro y yh edge
  exact good (mem_union_right _ (mem_biUnion.mpr ⟨y,yh,mem_outN.mpr ⟨xu,edge⟩⟩))

/-- A donor in H spends every N edge outside the old puncture U.
The overlap with G is forced by the width of A. -/
theorem bad_bound {D : CH.Digraph} {U H N A G V : Finset ℕ} {r : ℕ}
    (uv : U ⊆ V) (nv : N ⊆ V) (dis : Disjoint U N)
    (ha : H ⊆ A) (ga : G ⊆ A) (reg : ∀ y ∈ H, (outN D V y).card ≤ r)
    (fan : ∀ y ∈ G, ∀ z ∈ N, D y z=true) :
    (bad D U H).card + (H.card+G.card-A.card)*N.card ≤ H.card+H.card*r := by
  classical
  have row (y : ℕ) (yh : y ∈ H) :
      (outN D U y).card+(if y ∈ G then N.card else 0) ≤ r := by
    have ou : outN D U y ⊆ U := fun _ z => (mem_outN.mp z).1
    have ov : outN D U y ⊆ outN D V y := fun z zm => mem_outN.mpr ⟨uv (ou zm),(mem_outN.mp zm).2⟩
    by_cases yg : y ∈ G
    · have fn : N ⊆ outN D V y := fun z zn => mem_outN.mpr ⟨nv zn,fan y yg z zn⟩
      have size := card_le_card (union_subset ov fn)
      rw [card_union_of_disjoint (dis.mono_left ou)] at size
      simpa [yg] using size.trans (reg y yh)
    simpa [yg] using (card_le_card ov).trans (reg y yh)
  have total := sum_le_sum row
  rw [sum_add_distrib,←sum_filter,sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl)] at total
  have fi : H.filter (fun y => y ∈ G)=H∩G := by ext x; simp
  rw [fi] at total
  have force : H.card+G.card-A.card ≤ (H∩G).card := by
    have cup := card_le_card (union_subset ha ga)
    have ci := card_inter_add_card_union H G
    omega
  have pay := Nat.mul_le_mul_right N.card force
  have count : (H.biUnion (outN D U)).card ≤ ∑ y ∈ H, (outN D U y).card := card_biUnion_le
  have cover := card_union_le H (H.biUnion (outN D U))
  change (H ∪ H.biUnion (outN D U)).card + _ ≤ _
  omega

#print axioms cap_count
#print axioms discounted_cap_count
#print axioms good_centre
#print axioms bad_bound
end LeanCH.BR.ExtP2Weighted
