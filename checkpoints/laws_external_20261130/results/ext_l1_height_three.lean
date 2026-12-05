import checkpoints.laws_external_20261130.results.ext_l1_window_raised

namespace LeanCH.BR.ExtL1HeightThree
open Finset BRq2 BRq3 ExtUniformFar ClaudeLawS6 ExtL1Cases ExtL1Geometry

/-- The first three rows of any closed window of height at least three. -/
theorem base_rows {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : ExtL1Cycle.Window D V L q r B P) (length : B + 2 ≤ P) :
    Rows D V (L B) (L (B+1)) (L (B+2)) (L (B+3)) r := by
    refine ⟨H.sub _,H.sub _,H.sub _,H.lo _ (by omega) (by omega),H.lo _ (by omega) (by omega),
      H.lo _ (by omega) (by omega),?_,?_,?_⟩
    · intro x xm
      refine ⟨H.quota _ (by omega) (by omega) _ xm,?_⟩
      intro z zo
      obtain ⟨j,lo,hi,zj⟩ := H.step B le_rfl (by omega) x xm z zo
      rcases (show j=B ∨ j=B+1 by omega) with eq | eq
      · exact mem_union_left _ (eq ▸ zj)
      exact mem_union_right _ (eq ▸ zj)
    · intro x xm
      refine ⟨H.quota _ (by omega) (by omega) _ xm,?_⟩
      intro z zo
      obtain ⟨j,lo,hi,zj⟩ := H.step (B+1) (by omega) (by omega) x xm z zo
      rcases (show j=B ∨ j=B+1 ∨ j=B+2 by omega) with eq | eq | eq
      · exact mem_union_left _ (mem_union_left _ (eq ▸ zj))
      · exact mem_union_left _ (mem_union_right _ (eq ▸ zj))
      exact mem_union_right _ (eq ▸ zj)
    · intro x xm
      refine ⟨H.quota _ (by omega) (by omega) _ xm,?_⟩
      intro z zo
      obtain ⟨j,lo,hi,zj⟩ := H.step (B+2) (by omega) (by omega) x xm z zo
      rcases (show j=B ∨ j=B+1 ∨ j=B+2 ∨ j=B+3 by omega) with eq | eq | eq | eq
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (eq ▸ zj)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (eq ▸ zj)))
      · exact mem_union_left _ (mem_union_right _ (eq ▸ zj))
      exact mem_union_right _ (eq ▸ zj)

/-- The four-layer window at height three uses only one unit in addition to
its positive excess. Every row stays above its starting level B. -/
theorem window_three_local {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : ExtL1Cycle.Window D V L q r B P) (r5 : 5 ≤ r) (b1 : 1 ≤ B) (height : P = B + 3)
    (price : (∑ j ∈ Icc B P, (((L j).card : ℤ) - r)) + r + 1 ≤ q) :
    ∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P := by
  classical
  have slack : r+1 ≤ q := by
    have nonneg : 0 ≤ ∑ j ∈ Icc B P, (((L j).card:ℤ)-r) := by
      apply sum_nonneg
      intro j jm
      have size := H.lo j (mem_Icc.mp jm).1 (mem_Icc.mp jm).2
      omega
    omega
  have rows := base_rows H (by omega)
  by_contra fail
  obtain ⟨g,b,F,C,gq,per,arc,pts,_,_,lo,hi,below,cross,bill⟩ :=
    ExtL1Cycle.window_cycle_local H (by omega) (by omega) b1 height price fail
  let circ : Circuit D V C q g F := ⟨H.free,gq,per,arc,pts⟩
  by_cases same : b=B
  · subst b
    exact cycle_starts_first circ rows r5 slack (cross (B+1) (by omega) (by omega))
      (cross (B+2) (by omega) (by omega)) (cross (B+3) (by omega) (by omega)) bill
  have lower (j : ℕ) (jb : j < b) : L j \ C=L j := by
    exact sdiff_eq_left.mpr (below j jb).symm
  have base := lower B (by omega)
  have next : b=B+1 := by
    by_contra! no
    have second := lower (B+1) (by omega)
    have third : r ≤ (L (B+2)\C).card+1 ∨ b=B+2 := by
      by_cases middle : b=B+3
      · rw [lower (B+2) (by omega)]
        left; have := rows.el; omega
      right; omega
    have fourth : r ≤ (L (B+3)\C).card+1 ∨ b=B+3 := by
      by_cases last : b=B+3
      · exact Or.inr last
      exact Or.inl (cross _ (by omega) (by omega))
    rw [base,second] at bill
    have a := rows.al
    have v := rows.bl
    rcases third with enough | middle
    · omega
    rw [middle] at fourth
    rcases fourth with enough | absurd
    · omega
    omega
  subst b
  have third := cross (B+2) (by omega) (by omega)
  have fourth := cross (B+3) (by omega) (by omega)
  rw [base] at bill
  have minA := rows.al
  have zero : L (B+1)\C=∅ := card_eq_zero.mp (by omega)
  have onB : L (B+1) ⊆ C := by
    intro x xm
    by_contra no
    have z := mem_sdiff.mpr ⟨xm,no⟩
    rw [zero] at z
    exact notMem_empty _ z
  exact cycle_starts_second circ rows r5 slack (by omega) (by omega) onB (by omega) (by omega)

theorem window_three {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u B P : ℕ}
    (H : GP D V L q r k u) (r5 : 5 ≤ r) (b1 : 1 ≤ B) (height : P = B + 3) (pk : P ≤ k - 1)
    (closed : ∀ i, B ≤ i → i ≤ P → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∀ j, j < B → x ∉ L j)
    (price : (∑ j ∈ Icc B P, (((L j).card : ℤ) - r)) + r + 1 ≤ q) :
    ∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P :=
  window_three_local (ExtL1Cycle.Window.of_gp H b1 pk closed) r5 b1 height price

theorem local_tail_floor {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P : ℕ}
    (H : ExtL1Cycle.Window D V L q r B P) (r5 : 5 ≤ r) (b1 : 1 ≤ B) (height : P = B + 3)
    (price : (∑ j ∈ Icc B P, (((L j).card : ℤ) - r)) + r + 1 ≤ q) :
    r+(Tl D V L P).card ≤ (L P).card := by
  obtain ⟨s,sm,only⟩ := window_three_local H r5 b1 height price
  have enough := (H.quota (P-1) (by omega) (by omega) s (mem_sdiff.mp sm).1).trans (card_le_card only)
  have eq := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := P))
  omega

#print axioms window_three_local
#print axioms local_tail_floor
#print axioms window_three
end LeanCH.BR.ExtL1HeightThree
