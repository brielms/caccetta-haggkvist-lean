import checkpoints.direct_capstone.DirectCH.WheelColor
import checkpoints.direct_capstone.DirectCH.WheelLoss

/-! # Covering short deficient sets using a maximal family of disjoint rims -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

variable {k L d : ℕ} {T : Finset V}

/-- Only sets with a positive shortfall at the original minimum degree
need a price reduction. -/
def Shortfall (D : V → V → Prop) [DecidableRel D] (r : ℕ) (T : Finset V) : Prop :=
  ∃ i, T ⊆ outN D i ∧ (outN D i).card + (reached D i T).card < r + T.card

theorem Shortfall.rim (h : Shortfall D r T) (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) : HasRim D T := by
  obtain ⟨i, sub, bad⟩ := h
  have di := deg i
  apply rim_of_sinkless sub (card_pos.mp (by omega))
  intro x hx
  have m := leave_mass hf (fun _ => zero_le_one) sub hx
  simp only [sum_const, nsmul_eq_mul, mul_one] at m
  have e : (outN D x).card + T.card ≤ (outN D x ∩ T).card + (outN D i).card +
      (reached D i T).card := by exact_mod_cast m
  have := deg x
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (outN D x ∩ T).card by omega)
  exact ⟨y, (mem_inter.mp hy).2, mem_outN.mp (mem_inter.mp hy).1⟩

theorem Shortfall.near (h : Shortfall D r T) (hf : IsQFree D 3)
    (deg : ∀ i, r ≤ (outN D i).card) (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) :
    (outN D x \ outN D y).card ≤ T.card := by
  obtain ⟨i, sub, bad⟩ := h
  have inc (z) (hz : z ∈ T) : outN D z ⊆ outN D i ∪ reached D i T := by
    intro w hw
    by_cases t : w ∈ outN D i
    · exact mem_union_left _ t
    have a := mem_outN.mp (sub hz)
    have b := mem_outN.mp hw
    refine mem_union_right _ (reach_mem.mpr
      ⟨mem_gaps.mpr ⟨?_, fun g => t (mem_outN.mpr g), isQFree_no_tri le_rfl hf a b⟩, z, hz, b⟩)
    intro eq
    subst w
    exact isQFree_asym (by decide) hf a b
  have sum := (card_le_card (union_subset (inc x hx) (inc y hy))).trans (card_union_le _ _)
  have c := card_union_add_card_inter (outN D x) (outN D y)
  have m := card_inter_add_card_sdiff (outN D x) (outN D y)
  have := deg y
  omega

theorem cover (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (no : ¬ Packed D k) (L : ℕ) :
    ∃ F : Finset (Finset V), F.card ≤ k ∧
      (∀ S ∈ F, Shortfall D r S ∧ S.card ≤ L) ∧
      ∀ T, Shortfall D r T → T.card ≤ L → ∃ S ∈ F, ∃ x ∈ S, x ∈ T := by
  classical
  let P (F : Finset (Finset V)) :=
    (∀ S ∈ F, Shortfall D r S ∧ S.card ≤ L) ∧ (F : Set (Finset V)).PairwiseDisjoint id
  have ne : (univ.filter P).Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨F, hF, large⟩ := exists_max_image _ Finset.card ne
  obtain ⟨good, dis⟩ := (mem_filter.mp hF).2
  have lt : F.card < k :=
    lt_of_not_ge fun le => no ⟨F, le, fun S h => (good S h).1.rim hf deg, dis⟩
  refine ⟨F, lt.le, good, ?_⟩
  intro T bad small
  by_contra! miss
  have fresh : T ∉ F := by
    intro h
    obtain ⟨i, _, m⟩ := bad
    have := deg i
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    exact miss T h x hx hx
  have ok : P (insert T F) := by
    constructor
    · intro S h
      rcases mem_insert.mp h with rfl | old
      · exact ⟨bad, small⟩
      exact good S old
    intro A ha B hb diff
    rcases mem_insert.mp ha with rfl | u <;> rcases mem_insert.mp hb with eq | v
    · exact False.elim (diff eq.symm)
    · exact (disjoint_left.mpr fun x hx => miss B v x hx).symm
    · subst B
      exact disjoint_left.mpr fun x hx => miss A u x hx
    exact dis u v diff
  have := large _ (mem_filter.mpr ⟨mem_univ _, ok⟩)
  rw [card_insert_of_notMem fresh] at this
  omega

theorem small_cover (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (no : ¬ Packed D k) (L : ℕ) :
    ∃ H : Finset V, H.card ≤ k * L ∧ ∀ T, Shortfall D r T → Disjoint T H → L < T.card := by
  obtain ⟨F, size, good, hit⟩ := cover hf deg no L
  refine ⟨F.biUnion id, ?_, ?_⟩
  · apply card_biUnion_le.trans
    have h := sum_le_sum (s := F) fun S hs => (good S hs).2
    rw [sum_const, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right L size)
  intro T bad dis
  by_contra! short
  obtain ⟨S, hs, x, hx, tx⟩ := hit T bad short
  exact disjoint_left.mp dis tx (mem_biUnion.mpr ⟨S, hs, hx⟩)

omit [Fintype V] in
lemma chain (A B C : Finset V) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨a, c⟩ := mem_sdiff.mp hx
  by_cases b : x ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨b,c⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨a,b⟩)

end
end LeanCH.DirectCapstone.Wheel
