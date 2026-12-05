import checkpoints.shen_extension.SeymourTransition

namespace LeanCH.BR.ShenSeymour
open Finset BRq2 BRq3

/-- Replace each label by independent copies of its prescribed positive
multiplicity. Projecting a two-step walk preserves both of its arcs. -/
theorem weighted_witness {D U q} (free : QFree D U q) (cut : 2 ≤ q) (live : U.Nonempty)
    (w : ℕ → ℕ) (pos : ∀ v ∈ U, 0 < w v) :
    ∃ v ∈ U, ∑ y ∈ outN D U v, w y ≤ ∑ y ∈ second D U v, w y := by
  classical
  let W := U.sigma (fun y => range (w y))
  let R (a b : ↥W) := D a.val.1 b.val.1 = true
  have base (a : ↥W) : a.val.1 ∈ U := (mem_sigma.mp a.property).1
  obtain ⟨z, hz⟩ := live
  let _ : Nonempty ↥W := ⟨⟨⟨z, 0⟩, mem_sigma.mpr ⟨hz, mem_range.mpr (pos z hz)⟩⟩⟩
  have oriented : OAI.SeymourSecondNeighborhood.IsOriented R :=
    ⟨fun a => loopfree free (by omega) (base a),
      fun {a b} => digonfree free cut (base a) (base b)⟩
  obtain ⟨a, good⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex R oriented
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors R a
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors R a
  have first_eq : F.image Subtype.val = (outN D U a.val.1).sigma (fun y => range (w y)) := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      exact mem_sigma.mpr ⟨mem_outN.mpr ⟨base j,
        (OAI.SeymourSecondNeighborhood.mem_firstNeighbors (r := R)).mp hj⟩, (mem_sigma.mp j.property).2⟩
    · intro hb
      obtain ⟨arc, num⟩ := mem_sigma.mp hb
      let j : ↥W := ⟨b, mem_sigma.mpr ⟨outN_subset arc, num⟩⟩
      exact mem_image.mpr ⟨j, OAI.SeymourSecondNeighborhood.mem_firstNeighbors.mpr
        (mem_outN.mp arc).2, rfl⟩
  have second_sub : S.image Subtype.val ⊆ (second D U a.val.1).sigma (fun y => range (w y)) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨_, missing, k, ak, kj⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hj
    have ne : j.val.1 ≠ a.val.1 := by
      intro eq
      exact digonfree free cut (base a) (base k) ak (eq ▸ kj : D k.val.1 a.val.1 = true)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨base j, ne, missing, k.val.1, base k, ak, kj⟩,
      (mem_sigma.mp j.property).2⟩
  have f := congrArg Finset.card first_eq
  have s := card_le_card second_sub
  simp only [card_image_of_injective _ Subtype.val_injective, card_sigma, card_range] at f s
  exact ⟨a.val.1, base a, f ▸ good.trans s⟩

#print axioms weighted_witness

/-- When every row is nonexpanding, an arbitrary secondary weight test
still has a witness among the rows with equal first and second sizes. -/
theorem weighted_tie {D U q} (free : QFree D U q) (cut : 2 ≤ q) (live : U.Nonempty)
    (bounded : ∀ v ∈ U, (second D U v).card ≤ (outN D U v).card) (g : ℕ → ℕ) :
    ∃ v ∈ U, (second D U v).card = (outN D U v).card ∧
      ∑ i ∈ outN D U v, g i ≤ ∑ i ∈ second D U v, g i := by
  let M := (∑ i ∈ U, g i) + 1
  have mass (A : Finset ℕ) : ∑ i ∈ A, (M + g i) = M * A.card + ∑ i ∈ A, g i := by
    simp [sum_add_distrib, Nat.mul_comm]
  obtain ⟨v, hv, good⟩ := weighted_witness free cut live (fun i => M + g i)
    (fun _ _ => by dsimp [M]; omega)
  rw [mass, mass] at good
  have bound := bounded v hv
  have small : ∑ i ∈ second D U v, g i < M :=
    Nat.lt_succ_of_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  have tie : (second D U v).card = (outN D U v).card := by
    by_contra diff
    have le := Nat.mul_le_mul_left M (show (second D U v).card + 1 ≤ (outN D U v).card by omega)
    rw [Nat.mul_add, Nat.mul_one] at le
    omega
  rw [tie] at good
  exact ⟨v, hv, tie, by omega⟩

/-- If every tied row sees a fixed label at distance one or two, both
distances occur on tied rows. The two witnesses are necessarily distinct. -/
theorem tie_column {D U q h} (free : QFree D U q) (cut : 2 ≤ q) (live : U.Nonempty)
    (bounded : ∀ v ∈ U, (second D U v).card ≤ (outN D U v).card)
    (covered : ∀ v ∈ U, (second D U v).card = (outN D U v).card →
      h ∈ outN D U v ∨ h ∈ second D U v) :
    (∃ v ∈ U, (second D U v).card = (outN D U v).card ∧ h ∈ outN D U v) ∧
    (∃ v ∈ U, (second D U v).card = (outN D U v).card ∧ h ∈ second D U v) := by
  classical
  have comp (A : Finset ℕ) :
      (∑ i ∈ A, (if i = h then 0 else 1 : ℕ)) + (if h ∈ A then 1 else 0) = A.card := by
    have point : (∑ i ∈ A, (if i = h then 1 else 0 : ℕ)) = (if h ∈ A then 1 else 0) := by simp
    rw [← point, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ A, (1 : ℕ) := sum_congr rfl (fun i _ => by by_cases z : i = h <;> simp [z])
      _ = A.card := by simp
  constructor
  · obtain ⟨v, hv, tie, test⟩ := weighted_tie free cut live bounded (fun i => if i = h then 0 else 1)
    refine ⟨v, hv, tie, ?_⟩
    by_contra off
    have hit := (covered v hv tie).resolve_left off
    have a := comp (outN D U v)
    have b := comp (second D U v)
    rw [ite_eq_right off] at a
    rw [ite_eq_left hit] at b
    omega
  · obtain ⟨v, hv, tie, test⟩ := weighted_tie free cut live bounded (fun i => if i = h then 1 else 0)
    refine ⟨v, hv, tie, ?_⟩
    by_contra off
    have hit := (covered v hv tie).resolve_right off
    simp [hit, off] at test

#print axioms weighted_tie
#print axioms tie_column
end LeanCH.BR.ShenSeymour
