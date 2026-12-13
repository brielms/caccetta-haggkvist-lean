import checkpoints.direct_capstone.DirectCH.WheelPair

/-! # A coloring argument for disjoint cycles inside one outgoing neighborhood -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {k d : ℕ}

/-- A family of at least k pairwise disjoint sets supporting rims. -/
def Packed (D : V → V → Prop) [DecidableRel D] (k : ℕ) : Prop :=
  ∃ F : Finset (Finset V), k ≤ F.card ∧ (∀ S ∈ F, HasRim D S) ∧
    (F : Set (Finset V)).PairwiseDisjoint id

private lemma coloring (hk : 0 < k) (test : Fintype.card V * k * (k - 1) ^ d < k ^ d)
    {T : Finset V} (ne : T.Nonempty) (deg : ∀ x ∈ T, d ≤ (outN D x ∩ T).card) :
    ∃ f : V → Fin k, ∀ x ∈ T, ∀ c, ∃ y ∈ T, D x y ∧ f y = c := by
  choose S sub sz using fun x : T => exists_subset_card_eq (deg x x.property)
  let bad (p : T × Fin k) : Finset (V → Fin k) := Fintype.piFinset
    (fun y => if y ∈ S p.1 then univ.erase p.2 else univ)
  have count (p : T × Fin k) :
      (bad p).card = (k - 1) ^ d * k ^ (Fintype.card V - d) := by
    have e : univ.filter (fun y => y ∉ S p.1) = (S p.1)ᶜ := by ext; simp
    unfold bad
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, prod_ite, filter_mem_eq_inter, univ_inter, e, prod_const, sz, card_compl]
  have bound : (univ.biUnion bad).card < (univ : Finset (V → Fin k)).card := by
    have le : d ≤ Fintype.card V := by
      obtain ⟨x,hx⟩ := ne
      exact (deg x hx).trans (card_le_univ _)
    refine card_biUnion_le.trans_lt ?_
    simp only [count, sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fun]
    calc
      _ ≤ Fintype.card V * k * (k - 1) ^ d * k ^ (Fintype.card V - d) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_univ T)))
      _ < k ^ d * k ^ (Fintype.card V - d) := Nat.mul_lt_mul_of_pos_right test (Nat.pow_pos hk)
      _ = k  ^  Fintype.card V := by rw [← pow_add, Nat.add_sub_of_le le]
  obtain ⟨f, _, good⟩ := exists_mem_notMem_of_card_lt_card bound
  refine ⟨f, fun x hx c => ?_⟩
  by_contra! h
  apply good
  refine mem_biUnion.mpr ⟨(⟨x,hx⟩, c), mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro y
  dsimp only
  split
  · next hy =>
      obtain ⟨arc, mem⟩ := mem_inter.mp (sub ⟨x,hx⟩ hy)
      exact mem_erase.mpr ⟨h y mem (mem_outN.mp arc), mem_univ _⟩
  exact mem_univ _

theorem rim_of_sinkless {i : V} {S : Finset V} (sub : S ⊆ outN D i) (ne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ y ∈ S, D x y) : HasRim D S := by
  let _ : Nonempty S := ne.to_subtype
  let E (x y : S) := D x y
  have deg (x : S) : 1 ≤ (outN E x).card := by
    obtain ⟨y, hy, arc⟩ := step x x.property
    exact card_pos.mpr ⟨⟨y,hy⟩, mem_outN.mpr arc⟩
  refine ⟨i, sub, ?_⟩
  by_contra! nope
  have hf : IsQFree E (Fintype.card S + 10) := fun l hl _ x => nope l hl x
  have bad := ShortCycle.order_add_ten hf (by decide : 0 < 1) deg
  omega

/-- If all vertices in a nonempty subset of one row had many successors
in it, some coloring would give every vertex a successor of every color.
The nonempty color classes would support disjoint rims. -/
theorem sparse (hk : 0 < k) (test : Fintype.card V * k * (k - 1) ^ d < k ^ d)
    (no : ¬ Packed D k) (i : V) (T : Finset V) (sub : T ⊆ outN D i) (ne : T.Nonempty) :
    ∃ x ∈ T, (outN D x ∩ T).card ≤ d := by
  by_contra! all
  obtain ⟨f, good⟩ := coloring hk test ne fun x hx => (all x hx).le
  let S (c : Fin k) := T.filter (fun x => f x = c)
  have nonempty (c) : (S c).Nonempty := by
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, hy, _, eq⟩ := good x hx c
    exact ⟨y, mem_filter.mpr ⟨hy, eq⟩⟩
  have inj : Function.Injective S := by
    intro a b eq
    obtain ⟨x, hx⟩ := nonempty a
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp (eq ▸ hx : x ∈ S b)).2
  apply no
  refine ⟨univ.image S, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro R hR
    obtain ⟨c, _, rfl⟩ := mem_image.mp hR
    apply rim_of_sinkless ((filter_subset _ T).trans sub) (nonempty c)
    intro x hx
    obtain ⟨y, hy, arc, eq⟩ := good x (mem_filter.mp hx).1 c
    exact ⟨y, mem_filter.mpr ⟨hy, eq⟩, arc⟩
  intro A hA B hB diff
  obtain ⟨a, _, rfl⟩ := mem_image.mp hA
  obtain ⟨b, _, rfl⟩ := mem_image.mp hB
  exact disjoint_left.mpr fun x ha hb => diff
    (congrArg S ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))

/-- A logarithmic number of blocks of k successors suffices in the coloring test. -/
theorem color_test {n k b : ℕ} (hk : 0 < k) (h : n * k < 2 ^ b) :
    n * k * (k - 1) ^ (k * b) < k ^ (k * b) := by
  have grow (a j : ℕ) : (a + 1 + j) * a ^ j ≤ (a + 1) ^ (j + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ a, pow_succ (a + 1) (j + 1)]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le ((j + 1) * a ^ j)]
  have block : 2 * (k - 1) ^ k ≤ k ^ k := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.succ_sub_one]
    rw [pow_succ a]
    refine le_trans ?_ (grow a a)
    nlinarith [Nat.zero_le (a ^ a)]
  by_cases z : (k - 1) ^ (k * b) = 0
  · rw [z, mul_zero]
    exact Nat.pow_pos hk
  refine (Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero z)).trans_le ?_
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left block b

end
end LeanCH.DirectCapstone.Wheel
