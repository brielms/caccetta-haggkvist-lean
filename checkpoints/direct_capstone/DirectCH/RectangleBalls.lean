import checkpoints.direct_capstone.DirectCH.RectangleThrough
import checkpoints.direct_capstone.DirectCH.TangentThree

/-! # Simultaneous expansion of all parts of each outgoing row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} {q : ℕ}

/-- Include the starting set. At cutoff three this is the union of
the closed two-step balls of the selected heads. -/
def reach (D : V → V → Prop) (q : ℕ) (T : Finset V) : Finset V := by
  classical
  exact univ.filter fun j => ∃ i ∈ T, ∃ k < q, hasWalk D k i j

omit [DecidableEq V] in
lemma mem_reach {T : Finset V} {j : V} :
    j ∈ reach D q T ↔ ∃ i ∈ T, ∃ k < q, hasWalk D k i j := by
  classical
  simp [reach]

/-- Every subset of every row has a full factor q of simultaneous
expansion in the same price. -/
def Expansion (D : V → V → Prop) [DecidableRel D] (q : ℕ) (p : V → ℝ) : Prop :=
  ∀ v (T : Finset V), T ⊆ outN D v →
    (q : ℝ) * (∑ i ∈ T, p i) ≤ ∑ i ∈ reach D q T, p i

variable [DecidableRel D]

omit [DecidableEq V] in
lemma reach_row (v : V) : reach D q (outN D v) = outBall D q v := by
  classical
  ext j
  simp only [mem_reach, outBall, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, k, lt, path⟩
    exact ⟨k+1, by omega, by omega, u, mem_outN.mp hu, path⟩
  rintro ⟨k, lo, hi, path⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨u, hu, walk⟩ := path
    exact ⟨u, mem_outN.mpr hu, k, by omega, walk⟩

omit [DecidableEq V] in
lemma avoided (hf : IsQFree D q) {i : V} {T : Finset V} (sub : T ⊆ outN D i) :
    i ∉ reach D q T := by
  intro h
  obtain ⟨j, hj, k, lt, path⟩ := mem_reach.mp h
  exact hf (k+1) (by omega) (by omega) i ⟨j, mem_outN.mp (sub hj), path⟩

theorem Pack.expand (P : Pack D q) (hf : IsQFree D q) (sat : ShortReturnComplete D q) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ Expansion D q p := by
  obtain ⟨p, nn, one, cap⟩ := P
  refine ⟨p, nn, one, fun i T sub => ?_⟩
  have edge (a) (ha : a ∈ (reach D q T)ᶜ) (b) (hb : b ∈ T) : D a b := by
    rcases sat b a with e | ⟨k, lt, path⟩
    · exact e
    exact (mem_compl.mp ha (mem_reach.mpr ⟨b, hb, k, lt, path⟩)).elim
  have h := cap _ _ ⟨i, mem_compl.mpr (avoided hf sub)⟩ edge
  rw [← sum_add_sum_compl (reach D q T) p] at h
  linarith only [h]

theorem of_expansion {p : V → ℝ} (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (hf : IsQFree D q) (grow : Expansion D q p) : Pack D q := by
  refine ⟨p, nn, one, fun S T ne edge => ?_⟩
  have sub (i) (hi : i ∈ S) : T ⊆ outN D i := fun j hj => mem_outN.mpr (edge i hi j hj)
  have dis : S ⊆ (reach D q T)ᶜ := fun i hi => mem_compl.mpr (avoided hf (sub i hi))
  obtain ⟨i, hi⟩ := ne
  have h := sum_le_sum_of_subset_of_nonneg dis (fun j _ _ => nn j)
  exact (add_le_add h (grow i T (sub i hi))).trans_eq
    (by rw [add_comm, sum_add_sum_compl])

omit [DecidableEq V] in
lemma Expansion.row {p : V → ℝ} (grow : Expansion D q p) (i : V) :
    (q : ℝ) * (∑ j ∈ outN D i, p j) ≤ ∑ j ∈ outBall D q i, p j :=
  by rw [← reach_row]; exact grow i _ (Subset.rfl)

omit [DecidableEq V] in
theorem shifted_children (F : ShiftFirst D q) : Below q (Fintype.card V) :=
  (below_iff _ _).mpr F.least

omit [DecidableEq V] in
theorem skew_children (F : Skew.First D) : Below 3 (Fintype.card V) := by
  apply (below_iff _ _).mpr
  intro m lt bad
  obtain ⟨hm, G, _, free, w, pos, rows⟩ := bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact F.least m lt ⟨Fin m, inferInstance, inferInstance, inferInstance, Fintype.card_fin m, G,
    inferInstance, free, 0, ⟨le_rfl, zero_le_one⟩, w, pos, fun i => by
      simpa [Skew.game, shiftMat_load] using sub_pos.mpr (rows i)⟩

end
end LeanCH.DirectCapstone.Rectify
